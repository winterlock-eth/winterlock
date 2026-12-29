// New recovery words (src/lib/flat-words.ts) on local chains: both keys of the old ones are replaced
// on every network, a network that fails is finished later, and the wallet stays usable meanwhile.
import { existsSync, readFileSync } from 'node:fs'
import { type Address, type Hex, encodeFunctionData, getAddress, hexToBytes, parseEther, toHex, zeroAddress } from 'viem'
import { afterEach, beforeAll, describe, expect, it, onTestFinished, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all, get } from '../src/lib/db'
import { SAFE } from '../src/lib/derivation'
import type { Key } from '../src/lib/flat-bootstrap'
import { enrollFlatTree } from '../src/lib/flat-d6'
import { flatDeadline } from '../src/lib/flat-deadline'
import { addDevice, checkJoin, inviteDevice, joinWallet, readAnswer } from '../src/lib/flat-device-join'
import { removeDevice, walletDevices } from '../src/lib/flat-devices'
import { findWallets } from '../src/lib/flat-find'
import { LEAN160_ID } from '../src/lib/flat-lean160'
import {
  type Local, OWNER_ABI, WORDS_ROW, confirmEnrollment, connectFlat, context, editBody, flatPayment, markWordsChecked, openManager, prepareEnrollment, preparePhoneEnrollment,
  readFlat, replaceFlatDevice, setupFlat, stored,
} from '../src/lib/flat-owner'
import { noManager, voteEnvelope } from '../src/lib/flat-phone'
import {
  type Connected, type WordsNetwork, WORDS_CHANGE_REFUSED, WORDS_SETTING, askPhoneWords, compareKeys, keyShort, makeWords, needsOld, readWords, sendWords, signWords, takeNewWords, takeOldWords, unfinishedWords,
} from '../src/lib/flat-words'
import type { Core } from '../src/lib/keylog'
import { MULTISEND, SAFE_ABI, batchCalls, contractSignature, encodeForCore, execCalldata, safeTx } from '../src/lib/safe'
import { exchanges } from '../src/lib/signer-exchange'
import { GUARDIAN_ROW, checkReply } from '../src/lib/signer-request'
import { WORDS_CLOSED, WORDS_REFUSED, wordPrompts } from '../src/lib/words-ask'
import * as admin from '../src/wasm/admin.js'
import { directCore, freshDb, wasm } from './flat-helpers'
import { another } from './second-chain'
import { type TestKey, key160, paymentKey160, phoneReply, readRequest, testKey } from './signer-phone'

await vi.hoisted(async () => {
  const { existsSync } = await import('node:fs')
  const { walletPins } = await import('../scripts/wallet-local')
  const built = existsSync(new URL('../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeProxy.sol/SafeProxy.json', import.meta.url))
  vi.stubGlobal('__LOCAL_SAFE_PINS__', built ? walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development') : null)
})
const built = existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') || process.env.FLAT_OWNER_TESTS === '1'
const F = manifest.profiles.leanSphincsF.id as Hex
const to = getAddress('0x00000000000000000000000000000000000000ab')
const quiet = () => {}
beforeAll(() => { admin.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) }) })
afterEach(() => { vi.restoreAllMocks() })

async function browser() {
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? quiet) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  onTestFinished(async () => {
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
  })
  const signed = async () => (await all<StatelessRecord>(db, 'stateless')).filter(r => r.signer === 'member').length
  return { env, manager, signed }
}
async function chain(): Promise<Local> {
  const { proc, url } = await startFlatLocal()
  onTestFinished(() => { proc.kill(); vi.unstubAllEnvs() })
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  vi.stubEnv('VITE_FLAT_RPC', url)
  return connectFlat(url)
}
/** The networks without what is said of their keys. */
const bare = (networks: WordsNetwork[]) => networks.map(({ key: _, others: _others, ...n }) => n)
const on = (...locals: Local[]): Connected[] => locals.map(local => ({ chain: local.chain, local }))
/** `local`, whose next sends go through `send` first; `left` of them. */
const via = (local: Local, send: (go: Local['send'], ...args: Parameters<Local['send']>) => ReturnType<Local['send']>): Local =>
  ({ ...local, send: (...args: Parameters<Local['send']>) => send(local.send, ...args) })

/** The manager key of some words, as a program that has nothing but them would use it. */
const rootOf = (seed: Uint8Array): TestKey => {
  const k = wasm.FlatManagerKey.from_seed_versioned(seed, SAFE)
  return { public: toHex(k.public_key()), sign: (_, a, digest) => k.flat_sign_operation(a.ctx, a.op, a.body, digest) }
}
/** Both keys of 24 words: their own payment key is the one that their bytes give a device too. */
const keysOf = (seed: Uint8Array) => ({ root: rootOf(seed), own: key160(wasm, seed) })
const rows = async ({ client }: Local, owner: Address) => {
  const [root, words] = await Promise.all([0n, WORDS_ROW].map(row => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row] })))
  return { root, words, materials: [root.key.material, words.key.material] }
}
/** An edit of `row` by `by`, on the wallet as it is. */
async function put(local: Local, owner: Address, by: TestKey, row: bigint, key: Key, own: TestKey) {
  const { client, chain } = local
  const at = { address: owner, abi: OWNER_ABI } as const
  const [plan, { root }, head, deadline] = await Promise.all([
    client.readContract({ ...at, functionName: 'planHash' }), rows(local, owner), client.readContract({ ...at, functionName: 'head', args: [row >> 64n] }), flatDeadline(client),
  ])
  const intent = { ctx: context(chain, owner, plan, 0n, root.stamp), body: editBody(row, head, key, deadline) }
  const sign = (one: TestKey, op: number) => toHex(one.sign('flatOperationDigest', { ...intent, op }, wasm.flat_operation_digest(intent.ctx, op, intent.body)))
  return local.send(owner, encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [0n, row, key, { deadline, proof: sign(by, 1) }, sign(own, 2), 0n] }))
}
/** A guardian, put there by the words `by`. */
async function guard(local: Local, owner: Address, by: TestKey, fill: number) {
  const guardian = testKey(wasm, 'leanSphincsF', fill)
  await put(local, owner, by, GUARDIAN_ROW, { profile: F, material: guardian.public, scope: zeroAddress, start: 0n, height: 0, rights: 32 }, guardian)
  return guardian.public
}
/** One wei from the Safe, signed by some words' own key. */
async function payWith(local: Local, owner: Address, safe: Address, own: TestKey, stamp?: Hex) {
  const { client, chain } = local
  const [nonce, plan, { words }] = await Promise.all([
    client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce' }), client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'planHash' }), rows(local, owner),
  ])
  const tx = safeTx({ to, value: 1n, data: '0x', nonce })
  const vote = { ctx: context(chain, owner, plan, WORDS_ROW, stamp ?? words.stamp), safe: hexToBytes(safe), message: false, payload: encodeForCore(tx) }
  const proof = toHex(own.sign('flatVoteDigest', vote, wasm.flat_vote_digest(vote.ctx, vote.safe, vote.message, vote.payload)))
  return local.send(safe, execCalldata(tx, contractSignature(owner, voteEnvelope(WORDS_ROW, safe, tx, proof))))
}
const textOf = (manager: Core, seed: Uint8Array) => manager.call<string[]>('managerWords', { seed }).then(w => w.join(' '))
/** What Security's screen does: both sets typed or made, signed, sent. */
async function change(b: Awaited<ReturnType<typeof browser>>, networks: Connected[], old: string) {
  const read = await readWords(b.env, networks)
  const seed = await takeOldWords(b.manager, read, old)
  const next = await makeWords(b.manager)
  await signWords(b.env, b.manager, read, { old: seed, next: next.seed }, quiet)
  return { ...next, text: next.words.join(' '), sent: await sendWords(b.env, networks, quiet) }
}
const types = (db: IDBDatabase, ...answers: string[]) => {
  const said: string[] = []
  wordPrompts.set(db, async ask => {
    said.push(ask.replaced ? 'replaced' : 'forgotten')
    for (const text of answers) {
      try { return await ask.take(text) } catch (e) { said.push((e as Error).message) }
    }
  })
  return said
}

describe.skipIf(!built)('a new wallet’s recovery words', () => {
  it('are forgotten once it is made, if they were checked, and typed for each change of its keys', async () => {
    const local = await chain()
    const a = await browser()
    const { env, manager } = a
    const seedOf = async () => (await stored(env.db) as { managerSeed?: Hex }).managerSeed
    const review = await prepareEnrollment(env, manager, local)
    await markWordsChecked(env.db)
    const text = await textOf(manager, hexToBytes((await seedOf())!))
    // A setup that stopped midway goes on with the same words, so it still has them.
    const down = via(local, async () => { throw new Error('No connection.') })
    await expect(confirmEnrollment(env, manager, down, review)).rejects.toThrow('No connection.')
    expect(await seedOf()).toBeDefined()
    const { safe, nonce } = await confirmEnrollment(env, manager, local, review)
    expect(await stored(env.db)).toMatchObject({ forgot: true, wordsChecked: true })
    expect(await stored(env.db)).not.toHaveProperty('managerSeed')

    // Payments never need them: nobody could be asked here.
    await local.send(safe, '0x', parseEther('1'))
    await flatPayment(env, local, { kind: 'eth', nonce, to, value: 5n })
    expect(await local.client.getBalance({ address: to })).toBe(5n)

    // Stopped at the question, one-time keys and a new device key leave nothing behind.
    const before = await stored(env.db)
    types(env.db)
    await expect(enrollFlatTree(env, manager, local, await readFlat(env, local))).rejects.toThrow(WORDS_CLOSED)
    await expect(replaceFlatDevice(env, manager, local, await readFlat(env, local))).rejects.toThrow(WORDS_CLOSED)
    expect(await stored(env.db)).toEqual(before)
    // Typed, each asks once.
    const said = types(env.db, text)
    const { tree, nonce: next } = await enrollFlatTree(env, manager, local, await readFlat(env, local))
    await flatPayment(env, local, safeTx({ to, value: 7n, data: '0x', nonce: next }), undefined, undefined, tree)
    expect(await local.client.getBalance({ address: to })).toBe(12n)
    // a one-time key is one of its device's
    expect((await walletDevices(env, local)).others).toEqual({ guardian: false, unknown: 0 })
    await replaceFlatDevice(env, manager, local, await readFlat(env, local))
    expect(said).toEqual(['forgotten', 'forgotten'])

    // and once the words were changed, the new ones
    const { text: newer } = await change(a, on(local), text)
    const later = types(env.db, text, newer)
    const again = await replaceFlatDevice(env, manager, local, await readFlat(env, local))
    expect(later).toEqual(['forgotten', WORDS_REFUSED.other])
    expect(again.tree).toBeUndefined()
    types(env.db, newer)
    const last = await enrollFlatTree(env, manager, local, again)
    await flatPayment(env, local, safeTx({ to, value: 9n, data: '0x', nonce: last.nonce }), undefined, undefined, last.tree)
    expect(await local.client.getBalance({ address: to })).toBe(21n)
    expect(await stored(env.db)).not.toHaveProperty('managerSeed')
  }, 240_000)

  it('aren’t the only key in their places: another payment key, a manager with other rights, or other words are said', async () => {
    const local = await chain()
    const { env, manager } = await browser()
    const { owner, safe } = await setupFlat(env, manager, local)
    const seed = hexToBytes((await stored(env.db) as { managerSeed: Hex }).managerSeed)
    const others = async () => (await walletDevices(env, local)).others
    expect(await others()).toEqual({ guardian: false, unknown: 0 })
    const count = () => local.client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowCount' })
    const were = await count()

    // Someone with the words puts a key of their own in the place of the words'. The count stays.
    const theirs = key160(wasm, new Uint8Array(32).fill(51))
    const payment = { profile: LEAN160_ID, material: theirs.public, scope: safe, start: 0n, height: 0, rights: 8 }
    await put(local, owner, rootOf(seed), WORDS_ROW, payment, theirs)
    expect([await others(), await count()]).toEqual([{ guardian: false, unknown: 1 }, were])
    // One for any Safe isn't the kind of key that goes there. It is counted once.
    await put(local, owner, rootOf(seed), WORDS_ROW, { ...payment, scope: zeroAddress }, theirs)
    expect([await others(), await count()]).toEqual([{ guardian: false, unknown: 1 }, were])

    // They take the manager's place too.
    const root = rootOf(new Uint8Array(32).fill(52))
    await put(local, owner, rootOf(seed), 0n, { profile: F, material: root.public, scope: zeroAddress, start: 0n, height: 0, rights: 3 }, root)
    expect([await others(), await count()]).toEqual([{ guardian: false, unknown: 1, changed: true }, were])
  }, 200_000)

  it('stay in this browser until they are checked, which has the only copy', async () => {
    const local = await chain()
    const { env, manager } = await browser()
    await confirmEnrollment(env, manager, local, await prepareEnrollment(env, manager, local))
    expect(await stored(env.db)).toHaveProperty('managerSeed')
    expect(await stored(env.db)).not.toHaveProperty('forgot')
    await markWordsChecked(env.db)
    expect(await stored(env.db)).toMatchObject({ forgot: true, wordsChecked: true })
    expect(await stored(env.db)).not.toHaveProperty('managerSeed')
    await markWordsChecked(env.db)
    expect((await readFlat(env, local)).verifiedQuorum).toBe(true)
  }, 120_000)
})

describe.skipIf(!built)('new recovery words', () => {
  it('replace both keys of the old ones on every network, and nothing else', async () => {
    const [here, there] = [await chain(), await another()]
    const b = await browser()
    const { env, manager } = b
    const { owner, safe, registration } = await setupFlat(env, manager, here)
    const first = await stored(env.db) as { managerSeed: Hex; manager: Hex }
    const oldSeed = hexToBytes(first.managerSeed)
    const guardian = await guard(here, owner, rootOf(oldSeed), 41)
    await here.send(safe, '0x', parseEther('1'))
    const networks = on(here, there)
    expect(bare((await readWords(env, networks)).networks)).toEqual([{ chain: 31337, state: 'old', first: true }, { chain: 31338, state: 'absent', first: true }])

    // Not other words, nor what isn't words. Nothing repeats one.
    const read = await readWords(env, networks)
    expect(needsOld(read)).toBe(true)
    await expect(takeOldWords(manager, read, await textOf(manager, new Uint8Array(16).fill(3)))).rejects.toThrow(WORDS_CHANGE_REFUSED.old)
    await expect(takeOldWords(manager, read, 'one two three')).rejects.toThrow(WORDS_REFUSED.count(3))
    expect(await b.signed()).toBe(3)

    const one = await change(b, networks, await textOf(manager, oldSeed))
    expect(one.words).toHaveLength(24)
    expect(bare(one.sent)).toEqual([{ chain: 31337, state: 'new' }, { chain: 31338, state: 'new' }])
    const mine = keysOf(one.seed)
    for (const local of [here, there]) expect((await rows(local, owner)).materials).toEqual([mine.root.public, mine.own.public])
    expect((await rows(here, owner)).words.key).toEqual({ profile: LEAN160_ID, material: mine.own.public, scope: safe, start: 0n, height: 0, rights: 8 })
    // the change is over, and this browser has neither set any more
    expect([await get(env.db, 'settings', WORDS_SETTING), await unfinishedWords(env.db)]).toEqual([undefined, undefined])
    const record = await stored(env.db)
    expect(record).toMatchObject({ manager: first.manager, forgot: true })
    expect(record).not.toHaveProperty('managerSeed')

    // Again, so that the old words are 24 and their own key can be used here. Only then are they out.
    const before = (await rows(here, owner)).words.stamp
    await payWith(here, owner, safe, mine.own)
    const two = await change(b, networks, one.text)
    expect(two.sent.map(n => n.state)).toEqual(['new', 'new'])
    const next = keysOf(two.seed)
    const paid = await here.client.getBalance({ address: to })
    // the old words neither pay, under the old registration or the new one, nor manage
    for (const stamp of [before, undefined]) await expect(payWith(here, owner, safe, mine.own, stamp)).rejects.toThrow()
    const managerRow: Key = { profile: F, material: mine.root.public, scope: zeroAddress, start: 0n, height: 0, rights: 3 }
    for (const local of [here, there]) await expect(put(local, owner, mine.root, 0n, managerRow, mine.root)).rejects.toThrow()
    expect(await here.client.getBalance({ address: to })).toBe(paid)
    // the new ones do both
    await payWith(here, owner, safe, next.own)
    expect(await here.client.getBalance({ address: to })).toBe(paid + 1n)
    await guard(here, owner, next.root, 42)

    // The guardian was still there until now, and the device pays as before.
    expect(guardian).toMatch(/^0x/)
    const wallet = await readFlat(env, here)
    expect(wallet).toMatchObject({ owner, safe, registration, verifiedQuorum: true })
    await flatPayment(env, here, { kind: 'eth', nonce: wallet.nonce, to, value: 5n })
    expect(await here.client.getBalance({ address: to })).toBe(paid + 6n)
  }, 240_000)

  it('leaves the guardian and the devices, opens again, and asks for the new words where they are needed', async () => {
    const local = await chain()
    const [a, b] = [await browser(), await browser()]
    const { owner, safe } = await setupFlat(a.env, a.manager, local)
    await local.send(safe, '0x', parseEther('1'))
    const oldSeed = hexToBytes((await stored(a.env.db) as { managerSeed: Hex }).managerSeed)
    const old = await textOf(a.manager, oldSeed)
    const guardian = await guard(local, owner, rootOf(oldSeed), 41)
    const join = async (by: typeof a) => {
      const code = await inviteDevice(a.env, local)
      const { answer } = await joinWallet(by.env, local, code)
      await addDevice(a.env, a.manager, local, code, await readAnswer(a.env, local, code, answer))
      expect(await checkJoin(by.env, local)).toBe('joined')
    }
    await join(b)
    const devices = async () => (await walletDevices(a.env, local)).devices
    const were = await devices()
    // Someone with the old words also put a key where no list looks. It outlives them, and is said.
    const hidden = key160(wasm, new Uint8Array(32).fill(43))
    await put(local, owner, rootOf(oldSeed), 9n << 64n, { profile: LEAN160_ID, material: hidden.public, scope: safe, start: 0n, height: 0, rights: 8 }, hidden)
    const others = async () => (await readWords(a.env, on(local))).networks.map(n => n.others)
    expect(await others()).toEqual([{ guardian: true, unknown: 1 }])
    const next = await change(a, on(local), old)
    expect(await others()).toEqual([{ guardian: true, unknown: 1 }])
    expect(await devices()).toEqual(were)
    // This browser knows the new words' own keys. A joined one never knew any, and can't say.
    const seen = async (who: typeof a) => (await walletDevices(who.env, local)).others
    expect([await seen(a), await seen(b)]).toEqual([{ guardian: true, unknown: 1 }, { guardian: true, unknown: 1 }])
    expect((await local.client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [GUARDIAN_ROW] })).key.material).toBe(guardian)
    for (const who of [a, b]) {
      const { nonce } = await readFlat(who.env, local)
      await flatPayment(who.env, local, { kind: 'eth', nonce, to, value: 1n })
    }
    // the words find it, and it opens
    const keys = keysOf(next.seed)
    expect((await findWallets(local, { manager: keys.root.public, payment: keys.own.public }, safe)).wallets).toMatchObject([{ owner, state: 'live', made: false, opens: true, pays: true }])

    // Its removal needs the manager, whose words nobody typed yet: nothing is signed without them.
    const second = were[1]
    const signed = await a.signed()
    await expect(removeDevice(a.env, a.manager, local, second)).rejects.toThrow('Open and unlock the wallet')
    types(a.env.db)
    await expect(removeDevice(a.env, a.manager, local, second)).rejects.toThrow(WORDS_CLOSED)
    expect(await a.signed()).toBe(signed)
    const said = types(a.env.db, old, 'one two', next.text)
    await removeDevice(a.env, a.manager, local, second)
    expect(said).toEqual(['forgotten', WORDS_REFUSED.other, WORDS_REFUSED.count(2)])
    expect(await devices()).toEqual([were[0]])
    // and adding one again
    const c = await browser()
    expect(types(a.env.db, next.text)).toEqual([])
    await join(c)
    expect((await devices()).map(d => d.block)).toEqual([0, 1])
    // what was typed isn't kept
    expect(await stored(a.env.db)).not.toHaveProperty('managerSeed')
  }, 240_000)

  it('go on where a stranger sent the first half alone', async () => {
    const local = await chain()
    const { env, manager, signed } = await browser()
    const { owner } = await setupFlat(env, manager, local)
    const old = await textOf(manager, hexToBytes((await stored(env.db) as { managerSeed: Hex }).managerSeed))
    const sent: Address[] = []
    const raced = via(local, async (go, address, data, value) => {
      sent.push(address)
      if (sent.length === 1) {
        const [half] = batchCalls(safeTx({ to: address, data, operation: 1, nonce: 0n }))!
        await go(half.to, half.data)
      }
      return go(address, data, value)
    })
    const next = await change({ env, manager, signed }, on(raced), old)
    expect(bare(next.sent)).toEqual([{ chain: 31337, state: 'new' }])
    expect(sent).toEqual([MULTISEND.address, MULTISEND.address])
    const keys = keysOf(next.seed)
    expect((await rows(local, owner)).materials).toEqual([keys.root.public, keys.own.public])
  }, 180_000)

  it('stay half done on a network that fails, go on after the browser was closed, and need both sets once too late', async () => {
    const [here, there] = [await chain(), await another()]
    const b = await browser()
    const { env, manager } = b
    const { owner } = await setupFlat(env, manager, here)
    const old = await textOf(manager, hexToBytes((await stored(env.db) as { managerSeed: Hex }).managerSeed))
    const down = via(there, async () => { throw new Error('No connection.') })
    const next = await change(b, on(here, down), old)
    expect(bare(next.sent)).toEqual([{ chain: 31337, state: 'new' }, { chain: 31338, error: 'No connection.' }])
    // It shows, without any network being asked, and which one is left; no words are kept for it.
    expect(await unfinishedWords(env.db)).toEqual([31338])
    expect(await get(env.db, 'settings', WORDS_SETTING)).not.toHaveProperty('value')
    expect((await stored(env.db))).toMatchObject({ forgot: true })
    const halfway = await readWords(env, on(here, there))
    expect(bare(halfway.networks)).toEqual([{ chain: 31337, state: 'new', first: false }, { chain: 31338, state: 'absent', first: true, ready: true }])

    // Later, from what was signed, without a word typed or anything signed.
    const signed = await b.signed()
    const snapshot = await there.client.request({ method: 'evm_snapshot' as any, params: [] as any })
    expect(bare(await sendWords(env, on(here, there), quiet))).toEqual([{ chain: 31337, state: 'new' }, { chain: 31338, state: 'new' }])
    const keys = keysOf(next.seed)
    expect((await rows(there, owner)).materials).toEqual([keys.root.public, keys.own.public])
    expect([await b.signed(), await unfinishedWords(env.db)]).toEqual([signed, undefined])

    // The same, but after the requests ran out, and in a browser that knows nothing of the change.
    await there.client.request({ method: 'evm_revert' as any, params: [snapshot] as any })
    await there.client.request({ method: 'evm_increaseTime' as any, params: [7200] as any })
    await there.client.request({ method: 'evm_mine' as any, params: [] as any })
    const again = await readWords(env, on(here, there))
    expect(bare(again.networks)).toEqual([{ chain: 31337, state: 'new', first: false }, { chain: 31338, state: 'absent', first: true }])
    expect(again).toMatchObject({ to: keys.root.public, payment: undefined })
    await expect(takeNewWords(manager, again, old)).rejects.toThrow(WORDS_CHANGE_REFUSED.other)
    await expect(takeOldWords(manager, again, next.text)).rejects.toThrow(WORDS_CHANGE_REFUSED.old)
    await signWords(env, manager, again, { old: await takeOldWords(manager, again, old), next: await takeNewWords(manager, again, next.text) }, quiet)
    expect(await unfinishedWords(env.db)).toEqual([31338])
    expect(bare(await sendWords(env, on(here, there), quiet))).toEqual([{ chain: 31337, state: 'new' }, { chain: 31338, state: 'new' }])
    expect((await rows(there, owner)).materials).toEqual([keys.root.public, keys.own.public])
  }, 240_000)

  it('that ran out are signed again, a half one with the new words alone', async () => {
    const local = await chain()
    const b = await browser()
    const { env, manager } = b
    const { owner } = await setupFlat(env, manager, local)
    const old = await textOf(manager, hexToBytes((await stored(env.db) as { managerSeed: Hex }).managerSeed))
    let first = true
    const half = via(local, async (go, address, data, value) => {
      if (!first) throw new Error('No connection.')
      first = false
      const [edit] = batchCalls(safeTx({ to: address, data, operation: 1, nonce: 0n }))!
      await go(edit.to, edit.data)
      return go(address, data, value)
    })
    const next = await change(b, on(half), old)
    expect(next.sent).toEqual([{ chain: 31337, error: 'No connection.' }])
    const ready = await readWords(env, on(local))
    expect(bare(ready.networks)).toEqual([{ chain: 31337, state: 'half', first: false, ready: true }])
    // the browser still has the old words, and asks for the new ones, as those don't manage it now
    const said = types(env.db, next.text)
    await openManager(env.db, manager, await stored(env.db) as any, (await readWords(env, on(local))).places[0].root)
    expect(said).toEqual(['replaced'])

    await local.client.request({ method: 'evm_increaseTime' as any, params: [7200] as any })
    await local.client.request({ method: 'evm_mine' as any, params: [] as any })
    const late = await readWords(env, on(local))
    expect(bare(late.networks)).toEqual([{ chain: 31337, state: 'half', first: false }])
    expect(needsOld(late)).toBe(false)
    // nothing usable is left to send
    expect(await sendWords(env, on(local), quiet)).toEqual([{ chain: 31337, state: 'half' }])
    await signWords(env, manager, late, { next: await takeNewWords(manager, late, next.text) }, quiet)
    expect(bare(await sendWords(env, on(local), quiet))).toEqual([{ chain: 31337, state: 'new' }])
    const keys = keysOf(next.seed)
    expect((await rows(local, owner)).materials).toEqual([keys.root.public, keys.own.public])
    expect((await stored(env.db))).toMatchObject({ forgot: true })
    // Replaced since, say from another browser, they no longer finish a change that waits here.
    await change(b, on(local), next.text)
    const stale = { ...await readWords(env, on(local)), to: keys.root.public }
    await expect(takeNewWords(manager, stale, next.text)).rejects.toThrow('already replaced on Local Anvil · chain 31337')
  }, 180_000)

  it('from a phone may be others than another network has, but never ones that were replaced', async () => {
    const [here, there] = [await chain(), await another()]
    const { env } = await browser()
    // each set of words: its manager key and its own payment key; none of it is in this browser
    const papers = [51, 52, 53, 54].map(fill => ({ root: testKey(wasm, 'leanSphincsF', fill), own: paymentKey160(wasm, fill) }))
    const device = paymentKey160(wasm, 60)
    let next = 1
    const notes: (string | undefined)[] = []
    exchanges.set(env.db, async ({ request, note }) => {
      notes.push(note)
      const ask = readRequest(request.bytes, '0x') as { kind: string; signer: { material: Hex } }
      const by = papers.find(p => p.root.public === ask.signer.material)!
      const to = papers[next]
      return checkReply(env.core, request, await (ask.kind === 'rotate'
        ? phoneReply(env.core, request, [by.root, to.root, to.root, to.own], to.root.public, to.root.public, to.own.public)
        : phoneReply(env.core, request, [by.root, device, by.root, by.own], device.public, device.public, by.own.public)))
    })
    const { owner } = await confirmEnrollment(env, noManager, here, await preparePhoneEnrollment(env, here, papers[0].root.public), undefined, 'leanSphincs160')
    const materials = async (local: Local) => (await rows(local, owner)).materials
    const keys = (n: number) => [papers[n].root.public, papers[n].own.public]
    // twice on one network, while the other one can't be reached
    for (next of [1, 2]) {
      const read = await askPhoneWords(env, await readWords(env, on(here)), 31337)
      expect(read.to).toBe(keys(next)[0])
      expect(bare(await sendWords(env, on(here), quiet))).toEqual([{ chain: 31337, state: 'new' }])
      expect(await materials(here)).toEqual(keys(next))
    }
    // With the wallet's first words the phone needs nothing to compare. After that both keys are said.
    const line = 'Local Anvil · chain 31337'
    expect(notes.splice(0)).toEqual([undefined, undefined, compareKeys(line, keys(1)[0], keys(1)[0])])
    const read = await readWords(env, on(here, there))
    expect(read.newest).toBe(keys(2)[0])
    expect(read.networks.map(n => n.key)).toEqual([keys(2)[0], undefined])
    expect(read).toMatchObject({ holder: 'phone', to: keys(2)[0], networks: [{ chain: 31337, state: 'new' }, { chain: 31338, state: 'absent' }] })

    // A phone set up again that knows only the first change offers its words: they are older.
    next = 1
    await expect(askPhoneWords(env, read, 31338)).rejects.toThrow('already replaced on Local Anvil · chain 31337')
    // through a relayer, its list says so
    vi.stubEnv('VITE_FLAT_RELAYER', 'http://127.0.0.1:9')
    const { fetch } = globalThis
    const listed = vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
      const [, chainId, id] = /\/signers\/(\d+)\/(0x[0-9a-f]{64})$/.exec(String(input)) ?? []
      if (!id) return fetch(input, init)
      return Response.json({ chainId: Number(chainId), id, members: id === keys(1)[0] ? [owner] : [], scannedTo: 1, complete: true })
    })
    await expect(askPhoneWords(env, read, 31338)).rejects.toThrow('already replaced on Local Anvil · chain 31337')
    listed.mockRestore()
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    expect(await unfinishedWords(env.db)).toBeUndefined()
    // One that lost the newest makes others. They are the newest then, and the first network is behind.
    next = 3
    await askPhoneWords(env, read, 31338)
    expect(bare(await sendWords(env, on(here, there), quiet))).toEqual([{ chain: 31337, state: 'old' }, { chain: 31338, state: 'new' }])
    expect([await materials(here), await materials(there)]).toEqual([keys(2), keys(3)])
    expect(await unfinishedWords(env.db)).toEqual([31337])
    expect(bare((await readWords(env, on(here, there))).networks)).toEqual([{ chain: 31337, state: 'old', first: false }, { chain: 31338, state: 'new', first: false }])
    // Found after all, the lost words end it.
    const behind = await readWords(env, on(here, there))
    expect([behind.newest, ...behind.networks.map(n => n.key)]).toEqual([3, 2, 3].map(n => keys(n)[0]))
    notes.length = 0
    await askPhoneWords(env, behind, 31337)
    expect(notes).toEqual([compareKeys(line, keys(2)[0], keys(3)[0])])
    expect(notes[0]).toContain(`${keyShort(keys(3)[0])} is your newest words’ key. ${line} still uses ${keyShort(keys(2)[0])}.`)
    expect(keyShort(`0x1a2b3c4d${'0'.repeat(48)}5e6f7a8b`)).toBe('0x1a2b3c4d...5e6f7a8b')
    expect((await sendWords(env, on(here, there), quiet)).map(n => n.state)).toEqual(['new', 'new'])
    expect([await materials(here), await unfinishedWords(env.db)]).toEqual([keys(3), undefined])
  }, 240_000)

  it('aren’t the old ones, and wait for a wallet that is set up', async () => {
    const local = await chain()
    const { env, manager } = await browser()
    const review = await prepareEnrollment(env, manager, local)
    await expect(readWords(env, on(local))).rejects.toThrow(WORDS_CHANGE_REFUSED.setup)
    await confirmEnrollment(env, manager, local, review)
    const read = await readWords(env, on(local))
    const old = hexToBytes((await stored(env.db) as { managerSeed: Hex }).managerSeed)
    await expect(signWords(env, manager, read, { old, next: old }, quiet)).rejects.toThrow(WORDS_CHANGE_REFUSED.same)
    expect(await get(env.db, 'settings', WORDS_SETTING)).toBeUndefined()
  }, 120_000)
})
