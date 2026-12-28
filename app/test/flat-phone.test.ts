// A wallet whose keys the offline phone holds: its record, its setup with every crash point, its
// payments and messages, on Anvil with the stand-in phone (signer-phone.ts).
import { readFileSync, existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Hex, encodeFunctionData, formatUnits, getAddress, hashMessage, hashTypedData, hexToBytes, keccak256, parseAbi, size, toHex, zeroHash } from 'viem'
import { afterEach, beforeAll, expect, it, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { flatMember } from '../src/lib/flat-address'
import { initializer, soloCreation } from '../src/lib/solo'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { EVM } from '../src/lib/derivation'
import { flatManagerOps } from '../src/core/ops'
import { all, get, putSetting } from '../src/lib/db'
import { D6_ABI } from '../src/lib/flat-d6'
import { LEAN160_ID, LEAN160_PINS, LEAN160_PROFILE } from '../src/lib/flat-lean160'
import { flatBootstrap } from '../src/lib/flat-bootstrap'
import { flatDeadline } from '../src/lib/flat-deadline'
import { REMOVE_REFUSED, removeDevice, walletDevices } from '../src/lib/flat-devices'
import { type FlatAsk, flatDapps } from '../src/lib/flat-dapps'
import {
  DEVICE, type Local, OWNER_ABI, blockRow, context, cancelPendingFlat, confirmEnrollment, connectFlat, dropPhoneEnrollment, flatMessage, flatPayment,
  grantTeamKey, prepareEnrollment, preparePhoneEnrollment, readFlat, readPendingFlat, replaceFlatDevice, resumeFlatPayment, setupFlat, stored,
} from '../src/lib/flat-owner'
import { type PhoneKeys, noManager, voteEnvelope } from '../src/lib/flat-phone'
import { LOCAL_TEST_TOKEN as TST } from '../src/lib/flat-tokens'
import { reviewCall, reviewTransfer } from '../src/lib/flat-transfer'
import { ERC20_ABI, MULTISEND, SAFE_ABI, contractSignature, encodeForCore, execCalldata, safeTx } from '../src/lib/safe'
import { type PhoneAsk, PhoneCancelled, exchanges } from '../src/lib/signer-exchange'
import type { Core } from '../src/lib/keylog'
import { checkReply, signerRequest } from '../src/lib/signer-request'
import { lock, unlock } from '../src/lib/vault'
import { JOINED_ALONE, PHONE_ALONE, walletJoin } from '../src/screens/wallet-team'
import * as admin from '../src/wasm/admin.js'
import { TEST_PASSWORD, directCore, freshDb, randAddress, wasm } from './flat-helpers'
import { type TestKey, paymentKey, paymentKey160, phoneReply, readRequest, testKey } from './signer-phone'

const core = directCore()
const relay = 'http://127.0.0.1:8547'
const manager = testKey(wasm, 'leanSphincsF', 11)
// The phone's payment key: leanSPHINCS-f, or in a scenario's second run leanSPHINCS:160-v1 (`of`).
const TYPES = ['leanSphincsF', 'leanSphincs160'] as const
type KeyType = typeof TYPES[number]
// Each is made once: that takes a second or more, and longer on a busy host than a hook may take.
const made = new Map<string, TestKey>()
function keyOf(type: KeyType, fill: number): TestKey {
  const name = `${type} ${fill}`
  const key = made.get(name) ?? (type === 'leanSphincs160' ? paymentKey160(wasm, fill) : paymentKey(wasm, fill))
  made.set(name, key)
  return key
}
let pays = keyOf('leanSphincsF', 12)
let type: KeyType = 'leanSphincsF'
const of = (t: KeyType) => { type = t; pays = keyOf(t, 12) }
/** The other type: what a browser is told that then finds the wallet's key on chain. */
const otherType = (): KeyType => type === 'leanSphincs160' ? 'leanSphincsF' : 'leanSphincs160'
const to = getAddress('0x00000000000000000000000000000000000000ab')
const abi = parseAbi([
  'function createProxyWithNonce(address,bytes,uint256) returns (address)',
  'function edit(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),(uint64,bytes),bytes,uint128)',
])
const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
const anvil = it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')

beforeAll(() => {
  admin.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) })
})
afterEach(() => {
  vi.unstubAllEnvs()
  vi.unstubAllGlobals()
  vi.useRealTimers()
  of('leanSphincsF')
})

type Env = Awaited<ReturnType<typeof browser>>
async function browser() {
  const { db } = await freshDb()
  return { db, core }
}
/** The phone beside `env`'s browser. It keeps every request it saw; `instead` replaces one answer.
 * With `byType` it answers a grant with its key of the type that the request names, as a phone does. */
function phone(env: Env, one = pays, byType = false) {
  const at = { seen: [] as Hex[], ask: undefined as PhoneAsk | undefined, instead: undefined as undefined | (() => unknown) }
  exchanges.set(env.db, async ask => {
    const { request } = at.ask = ask
    at.seen.push(request.bytes)
    const { instead } = at
    at.instead = undefined
    await instead?.()
    const named = byType && request.kind === 1 ? readRequest(request.bytes, '0x') as { profile: KeyType } : undefined
    const key = named ? keyOf(named.profile, 12) : one
    // a grant's statements: the manager's grant, the key's possession, and where the request
    // asks for it the manager's permission for the key's type
    const bytes = await (request.kind === 1
      ? phoneReply(core, request, [manager, key, manager], key.public, key.public)
      // a removal's: the manager's alone
      : phoneReply(core, request, request.kind === 10 ? Array(4).fill(manager) : [key]))
    return checkReply(core, request, bytes)
  })
  return at
}
const cancel = () => { throw new PhoneCancelled() }
const saved = async (env: Env) => await stored(env.db) as PhoneKeys
const enroll = async (env: Env, local: Local, told = type) => {
  const review = await preparePhoneEnrollment(env, local, manager.public, told)
  return { review, confirm: (via = local) => confirmEnrollment(env, noManager, via, review, undefined, told) }
}
/** The wallet's record once it is set up. */
const walletRecord = () => ({ holder: 'phone', chain: 31337, manager: manager.public, publicKey: pays.public, ...(type === 'leanSphincs160' ? { type } : {}) })
/** What this browser keeps about its own signatures. */
const signed = async (env: Env) => (await all<{ signer?: string }>(env.db, 'stateless'))

it('lays the raw proof out as the core does for a browser’s key', () => {
  const owner = randAddress()
  const safe = randAddress()
  const ctx = context(31337, owner, zeroHash, DEVICE, keccak256('0x02'))
  const build = wasm.KeyBuilder.device_versioned(new Uint8Array(32).fill(12), EVM)
  while (build.done() < build.total()) build.step(64)
  const key = build.finish()
  const tx = { ...safeTx({ to, value: 5n, data: '0x1234', nonce: 3n }), baseGas: 7n, gasPrice: 1n, refundReceiver: randAddress() }
  const hash = keccak256('0x03')
  for (const [content, message, payload] of [[tx, false, encodeForCore(tx)], [hash, true, hexToBytes(hash)]] as const) {
    const digest = wasm.flat_vote_digest(ctx, hexToBytes(safe), message, payload)
    const whole = key.flat_sign_vote(ctx, hexToBytes(safe), message, payload, digest)
    expect(toHex(voteEnvelope(DEVICE, content, toHex(whole.slice(-4_660))))).toBe(toHex(whole))
  }
})

it('never takes a record with a missing seed for a phone’s wallet, nor one with both', async () => {
  const phoneKeys = { holder: 'phone', chain: 31337, manager: manager.public, publicKey: pays.public }
  const seeds = { managerSeed: zeroHash, seed: zeroHash, keptLeaves: '0x00' }
  const open = async (value: object) => {
    const env = await browser()
    await putSetting(env.db, 'flat-owner.v1', value)
    return stored(env.db)
  }
  expect(await open(phoneKeys)).toMatchObject(phoneKeys)
  const { holder: _, ...bare } = phoneKeys
  expect(await open({ ...bare, ...seeds })).toMatchObject(seeds)
  for (const value of [bare, { ...bare, ...seeds, seed: undefined }, { ...bare, ...seeds, managerSeed: undefined }, { ...bare, ...seeds, keptLeaves: undefined },
    { ...phoneKeys, seed: zeroHash }, { ...phoneKeys, managerSeed: zeroHash }, { ...phoneKeys, keptLeaves: '0x00' }, { ...phoneKeys, holder: 'board' }, { ...bare, ...seeds, holder: 'browser' }])
    await expect(open(value)).rejects.toThrow('incomplete')
})

it('refuses to add a shared Safe, before it asks anyone', async () => {
  vi.stubGlobal('fetch', async () => { throw new Error('asked') })
  const env = {} as never
  for (const [how, why] of [[{ holder: 'phone' }, PHONE_ALONE], [{ joined: true }, JOINED_ALONE]] as const) {
    const port = walletJoin({ owner: randAddress(), safe: randAddress(), ...how }, 31337)
    for (const asked of [() => port.find!(env, () => {}), () => port.read!(env, 31337, to), () => port.grant!(env, 31337, to, () => {})])
      await expect((async () => asked())()).rejects.toThrow(why)
  }
})

anvil('removes another device by one request to the phone, which it isn’t asked for twice', async () => {
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { proc, url, client } = await startFlatLocal()
  try {
    vi.stubEnv('VITE_FLAT_RPC', url)
    const local = await connectFlat(url)
    const env = await browser()
    const at = phone(env)
    const { owner, safe } = await (await enroll(env, local)).confirm()

    // another device, with its key for the wallet's own Safe and one for a shared Safe
    const other = keyOf('leanSphincsF', 13)
    const profile = manifest.profiles.leanSphincsF.id as Hex
    const { plan, stamp } = flatBootstrap(31337, owner, profile, manager.public)
    for (const [row, scope, rights] of [[blockRow(1), safe, 24], [blockRow(1) + 2n, randAddress(), 8]] as const) {
      const head = await client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'head', args: [1n] })
      const place = {
        chain: 31337, genesis: manager.public, plan, stamp, signer: { profile: 'leanSphincsF', material: manager.public },
        profile: 'leanSphincsF', row, head, scope, rights, deadline: await flatDeadline(client),
      } as const
      const enrol = signerRequest({ ...place, kind: 'enrol' })
      const { proofs: [possession] } = await checkReply(core, enrol, await phoneReply(core, enrol, [other], other.public, other.public))
      const grant = signerRequest({ ...place, kind: 'grant', holder: 'device', material: other.public, retire: false })
      const { proofs: [granted] } = await checkReply(core, grant, await phoneReply(core, grant, [manager], other.public))
      await local.send(owner, encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [
        0n, row, { profile, material: other.public, scope, start: 0n, height: 0, rights }, { deadline: place.deadline, proof: granted.proof }, possession.proof, 0n,
      ] }))
    }
    const { holder, devices: [mine, second] } = await walletDevices(env, local)
    expect([holder, mine.mine, second.mine, second.keys.length]).toEqual(['phone', true, false, 2])
    const before = at.seen.length

    // the phone's own key isn't removed this way, and a closed dialog changes nothing
    await expect(removeDevice(env, noManager, local, mine)).rejects.toThrow(REMOVE_REFUSED.mine)
    expect(at.seen).toHaveLength(before)
    at.instead = cancel
    await expect(removeDevice(env, noManager, local, second)).rejects.toThrow(PhoneCancelled)
    expect((await walletDevices(env, local)).devices).toHaveLength(2)

    // One request names both keys. Lost on its way, the phone's answer is sent again without it.
    await expect(removeDevice(env, noManager, { ...local, send: async () => { throw new Error('lost') } }, second)).rejects.toThrow('lost')
    expect(at.seen).toHaveLength(before + 2)
    await removeDevice(env, noManager, local, second)
    expect(at.seen).toHaveLength(before + 2)
    expect(at.ask!.request.kind).toBe(10)
    expect((await walletDevices(env, local)).devices.map(d => d.block)).toEqual([0])
    expect(await signed(env)).toEqual([])
  } finally {
    proc.kill()
  }
}, 120_000)

anvil.each(TYPES)('sets up, pays, cancels and signs messages with the phone, on the direct path (%s)', async (t) => {
  of(t)
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { proc, url, client, account } = await startFlatLocal()
  try {
    vi.stubEnv('VITE_FLAT_RPC', url)
    const local = await connectFlat(url)
    const env = await browser()
    const at = phone(env)
    const { review, confirm } = await enroll(env, local)
    expect(review).toEqual({ chain: 31337, owner: expect.any(String), safe: expect.any(String), phone: manager.public })
    // Reviewed only: nothing is kept.
    expect(await get(env.db, 'settings', 'flat-owner.v1')).toBeUndefined()

    // The dialog is closed: the request is on record, no key, no grant.
    at.instead = cancel
    await expect(confirm()).rejects.toThrow(PhoneCancelled)
    const asked = await saved(env)
    expect(asked).toMatchObject({ holder: 'phone', enrolling: true, asked: { request: at.seen[0] } })
    expect(asked.publicKey).toBeUndefined()
    const record = await get<Record<string, unknown>>(env.db, 'settings', 'flat-owner.v1')
    expect(record?.sealed).toBeDefined()
    expect(record?.value).toBeUndefined()
    // A reload shows the same wallet and asks for nothing by itself.
    expect(await prepareEnrollment(env, noManager, local)).toEqual(review)
    expect(at.seen).toHaveLength(1)
    // It can be left for another phone's code while nothing came back.
    await dropPhoneEnrollment(env, review)
    expect(await get(env.db, 'settings', 'flat-owner.v1')).toBeUndefined()

    // Lost before delivery: the reply is on record, and the next try needs no phone.
    // The grant goes to the owner alone, or after the permission for its type in one batch.
    const registers = type === 'leanSphincs160' ? MULTISEND.address : review.owner
    const wallet = await confirm({ ...local, send: async (address, data, value) => {
      if (address === registers) throw new Error('lost before delivery')
      return local.send(address, data, value)
    } } as Local).then(() => { throw new Error('delivered') }, async e => {
      expect(e.message).toBe('lost before delivery')
      expect((await saved(env)).granted).toMatchObject({ registration: expect.any(String) })
      // one reply holds the permission for the key's type too, where the member needs it
      expect(size((await saved(env)).granted!.allow ?? '0x')).toBe(type === 'leanSphincs160' ? 4_660 : 0)
      await expect(dropPhoneEnrollment(env, review)).rejects.toThrow('approved')
      return confirm()
    })
    expect(at.seen).toHaveLength(2)
    expect(wallet).toMatchObject({ holder: 'phone', owner: review.owner, safe: review.safe, nonce: 0n })
    const keys = await saved(env)
    expect(keys).toEqual(walletRecord())
    expect((await client.readContract({ address: wallet.owner, abi: OWNER_ABI, functionName: 'rowAt', args: [DEVICE] })).key).toMatchObject({
      material: pays.public, profile: type === 'leanSphincs160' ? LEAN160_ID : manifest.profiles.leanSphincsF.id,
    })
    expect(await signed(env)).toEqual([])
    // Nothing here signs as the manager, replaces the key or joins a shared Safe.
    await expect(setupFlat(env, noManager, local)).rejects.toThrow('on the phone')
    await expect(replaceFlatDevice(env, noManager, local, wallet)).rejects.toThrow('on the phone')
    await expect(grantTeamKey(env, noManager, local, randAddress())).rejects.toThrow('on the phone')

    await local.send(wallet.safe, '0x', 10n ** 18n)
    await local.send(TST.address, encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [wallet.safe, 1000n] }))
    const funded = await readFlat(env, local)

    // ETH: while the code shows, no second signature starts, and nothing is on record.
    const eth = { kind: 'eth', nonce: 0n, to, value: 5n } as const
    at.instead = async () => {
      expect(await readPendingFlat(env, local)).toBeUndefined()
      await expect(flatPayment(env, local, eth)).rejects.toThrow('Finish the open phone request first.')
      await expect(confirm()).rejects.toThrow('Finish the open phone request first.')
      cancel()
    }
    await expect(flatPayment(env, local, eth, undefined, undefined, undefined, funded)).rejects.toThrow(PhoneCancelled)
    expect(await readPendingFlat(env, local)).toBeUndefined()
    // The same payment asks for the same bytes.
    await flatPayment(env, local, eth, undefined, undefined, undefined, funded)
    expect(at.seen.at(-1)).toBe(at.seen.at(-2))
    expect(await client.getBalance({ address: to })).toBe(5n)

    // Closed after the phone may have signed, then another amount at the same nonce.
    const chainNonce = () => client.readContract({ address: wallet.safe, abi: SAFE_ABI, functionName: 'nonce' })
    const unread = { kind: 'eth', nonce: 1n, to, value: 3n } as const
    const changed = { ...unread, value: 4n }
    let old!: { bytes: Uint8Array; proof: Hex; tx: ReturnType<typeof safeTx> }
    at.instead = async () => {
      const { request, another } = at.ask!
      expect(another).toBe(false)
      const bytes = await phoneReply(core, request, [pays])
      old = { bytes, proof: (await checkReply(core, request, bytes)).proofs[0].proof, tx: safeTx({ to, value: 3n, data: '0x', nonce: 1n }) }
      cancel()
    }
    await expect(flatPayment(env, local, unread)).rejects.toThrow(PhoneCancelled)
    // Nothing keeps the signature the phone may have given, though the Safe would take it now.
    expect(await readPendingFlat(env, local)).toBeUndefined()
    const replay = { to: wallet.safe, data: execCalldata(old.tx, contractSignature(wallet.owner, voteEnvelope(DEVICE, old.tx, old.proof))), account }
    expect((await client.call(replay)).data).toBe(toHex(1n, { size: 32 }))
    // The same review again is the same request, which the phone signs without a warning.
    at.instead = () => { expect(at.ask!.another).toBe(false); cancel() }
    await expect(flatPayment(env, local, unread)).rejects.toThrow(PhoneCancelled)
    expect(at.seen.at(-1)).toBe(at.seen.at(-2))
    at.instead = async () => {
      const ask = at.ask!
      expect(ask.another).toBe(true)
      const codes = new admin.RequestCode(old.bytes)
      expect(() => { while (!ask.take(codes.next()).done) { /* the next code */ } }).toThrow('different request')
      // Nor does the old proof hold under the new request's name.
      const forged = old.bytes.slice()
      forged.set(hexToBytes(ask.request.hash), 5)
      await expect(checkReply(core, ask.request, forged)).rejects.toThrow('doesn’t hold')
    }
    await flatPayment(env, local, changed)
    expect(await client.getBalance({ address: to })).toBe(9n)
    expect(await chainNonce()).toBe(2n)
    // The nonce is used: the older signature can't execute any more.
    await expect(client.call(replay)).rejects.toThrow()

    // A listed token.
    const token = await reviewTransfer(env.db, local, await readFlat(env, local), to, formatUnits(7n, TST.decimals), TST)
    expect(token.wallet.holder).toBe('phone')
    await flatPayment(env, local, { kind: 'erc20', nonce: 2n, token: TST, to, amount: 7n })
    // What the phone refuses is refused by the review, before any code.
    const before = at.seen.length
    await expect(reviewCall(env.db, local, await readFlat(env, local), { to, value: 0n, data: `0x12345678${'00'.repeat(24_600)}` })).rejects.toThrow('too large')
    expect(at.seen).toHaveLength(before)
    expect(await client.readContract({ address: TST.address, abi: ERC20_ABI, functionName: 'balanceOf', args: [to] })).toBe(7n)

    // The Safe's nonce moved while the phone signed: signed and on record, but not submitted. It
    // goes out, without the phone, only once every check holds again.
    const nonce = (n: bigint) => client.request({ method: 'anvil_setStorageAt' as any, params: [wallet.safe, toHex(5n, { size: 32 }), toHex(n, { size: 32 })] as any })
    at.instead = () => nonce(4n)
    await expect(flatPayment(env, local, { kind: 'eth', nonce: 3n, to, value: 1n })).rejects.toThrow()
    expect(await client.getBalance({ address: to })).toBe(9n)
    await nonce(3n)
    const stale = (await readPendingFlat(env, local))!
    expect(stale).toMatchObject({ nonce: 3n })
    const asks = at.seen.length
    await resumeFlatPayment(env, local, undefined, stale.hash)
    expect(await client.getBalance({ address: to })).toBe(10n)
    expect(at.seen).toHaveLength(asks)

    // Locked while the phone signed: nothing is kept or submitted.
    const three = { kind: 'eth', nonce: 4n, to, value: 1n } as const
    at.instead = () => lock(env.db)
    await expect(flatPayment(env, local, three)).rejects.toThrow()
    await unlock(env.db, TEST_PASSWORD)
    expect(await readPendingFlat(env, local)).toBeUndefined()

    // Lost on its way: pending as any payment, then cancelled by a second signature of the phone.
    const lost = { ...local, send: async () => { throw new Error('lost before delivery') } } as Local
    await expect(flatPayment(env, lost, three)).rejects.toThrow('lost before delivery')
    const pending = (await readPendingFlat(env, local))!
    expect(pending).toMatchObject({ nonce: 4n })
    const count = at.seen.length
    // The phone signed the payment, so its warning is expected.
    at.instead = () => { expect(at.ask!.another).toBe(true) }
    await cancelPendingFlat(env, local, pending.hash)
    expect(at.seen).toHaveLength(count + 1)
    expect(await client.readContract({ address: wallet.safe, abi: SAFE_ABI, functionName: 'nonce' })).toBe(5n)
    expect(await client.getBalance({ address: to })).toBe(10n)

    // Sites: messages with the site's name, a rejection in the dialog, a refusal on the review.
    let ask: FlatAsk | undefined
    const site = flatDapps(env, local, await readFlat(env, local), a => { ask = a }, () => {})
    const origin = 'https://local.example'
    const send = (method: string, params: unknown[] = []) => site.answer(origin, 7, method, params)
    const until = async () => {
      for (let i = 0; i < 400 && !ask; i++) await new Promise(r => setTimeout(r, 25))
      return ask!
    }
    const join = send('eth_requestAccounts')
    await (await until()).approve()
    await join
    const text = toHex('hello phone')
    const first = send('personal_sign', [text, wallet.safe])
    at.instead = cancel
    const closed = expect(first).rejects.toMatchObject({ code: 4001 })
    await expect((await until()).approve()).rejects.toThrow(PhoneCancelled)
    await closed
    expect(await send('eth_accounts')).toEqual([wallet.safe])
    const valid = async (hash: Hex, signature: Hex) => client.readContract({
      address: wallet.safe, abi: parseAbi(['function isValidSignature(bytes32,bytes) view returns (bytes4)']), functionName: 'isValidSignature', args: [hash, signature],
    })
    const second = send('personal_sign', [text, wallet.safe])
    await (await until()).approve()
    expect(await valid(hashMessage({ raw: hexToBytes(text) }), await second as Hex)).toBe('0x1626ba7e')
    expect(at.seen.at(-1)).toContain(toHex(origin).slice(2))
    const typed = (change = {}) => ({
      types: { EIP712Domain: [{ name: 'name', type: 'string' }, { name: 'chainId', type: 'uint256' }], Note: [{ name: 'text', type: 'string' }] },
      primaryType: 'Note', domain: { name: 'Shop', chainId: 31337 }, message: { text: 'hi' }, ...change,
    })
    const third = send('eth_signTypedData_v4', [wallet.safe, JSON.stringify(typed())])
    await (await until()).approve()
    expect(await valid(hashTypedData(typed() as any), await third as Hex)).toBe('0x1626ba7e')
    const seen = at.seen.length
    const long = send('eth_signTypedData_v4', [wallet.safe, JSON.stringify(typed({ domain: { name: 'Shop', version: '1', chainId: 31337 } }))])
    const answered = expect(long).rejects.toMatchObject({ code: -32602, message: expect.stringContaining('without signing it') })
    const refused = await until()
    expect(refused.message!.check!.refused).toContain('without signing it')
    await refused.approve()
    refused.reject()
    await answered
    expect(at.seen).toHaveLength(seen)
    site.close()
    // A bare hash has nothing the phone could show.
    await expect(flatMessage(env, local, keccak256('0x01'))).rejects.toThrow('only a message it can show')
    expect(await signed(env)).toEqual([])
  } finally {
    proc.kill()
  }
}, 240_000)

// The first browser starts with one type and stops: its code was closed (`asked`), or the phone's
// reply is sealed and nothing was sent (`granted`). Another browser with the same phone finishes the
// setup with the other type. The phone keeps a key for each type.
anvil.each(TYPES.flatMap(t => ['asked', 'granted'].map(at => [t, at] as const)))('takes the type the wallet’s key has by now (started as %s, %s)', async (t, stopped) => {
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { proc, url } = await startFlatLocal()
  try {
    vi.stubEnv('VITE_FLAT_RPC', url)
    const local = await connectFlat(url)
    const [first, second] = [await browser(), await browser()]
    const [one, two] = [phone(first, pays, true), phone(second, pays, true)]
    of(t)
    const other = otherType()
    const started = await enroll(first, local)
    if (stopped === 'asked') one.instead = cancel
    const registers = [started.review.owner, MULTISEND.address] as string[]
    await expect(started.confirm({ ...local, send: async (address, data, value) => {
      if (registers.includes(address)) throw new Error('lost before delivery')
      return local.send(address, data, value)
    } } as Local)).rejects.toThrow(stopped === 'asked' ? PhoneCancelled : 'lost before delivery')
    expect((await saved(first)).publicKey).toBe(stopped === 'asked' ? undefined : keyOf(t, 12).public)

    const wallet = await (await enroll(second, local, other)).confirm()
    expect(two.seen).toHaveLength(1)

    // Going on asks the phone once more, for the key the wallet has, and sends nothing.
    const readonly = { ...local, send: async () => { throw new Error('nothing to send') } } as Local
    expect(await started.confirm(readonly)).toEqual(wallet)
    expect(one.seen).toHaveLength(2)
    of(other)
    expect(await saved(first)).toMatchObject(walletRecord())
    expect((await saved(first)).type).toBe(other === 'leanSphincs160' ? other : undefined)
    expect(await saved(first)).not.toHaveProperty('granted')
  } finally {
    proc.kill()
  }
}, 120_000)

anvil('keeps nothing of a setup on a network without the key type’s contracts', async () => {
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { proc, url, client } = await startFlatLocal()
  try {
    vi.stubEnv('VITE_FLAT_RPC', url)
    const local = await connectFlat(url)
    const session = flatManagerOps(wasm)
    const member: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
    for (const { address } of LEAN160_PINS) {
      const code = await client.getCode({ address })
      await client.request({ method: 'anvil_setCode' as any, params: [address, '0x'] as any })
      // The keys in this browser: refused before a key is made, so before the manager is opened.
      const env = await browser()
      await expect(prepareEnrollment(env, noManager, local, undefined, 'leanSphincs160')).rejects.toThrow(/code|contract/i)
      await expect(setupFlat(env, noManager, local, undefined, 'leanSphincs160')).rejects.toThrow(/code|contract/i)
      // The keys on the phone: at the review, and if the contracts are gone by the confirmation.
      const at = phone(env)
      await expect(enroll(env, local, 'leanSphincs160')).rejects.toThrow(/code|contract/i)
      const review = await preparePhoneEnrollment(env, local, manager.public, 'leanSphincsF')
      await expect(confirmEnrollment(env, noManager, local, review, undefined, 'leanSphincs160')).rejects.toThrow(/code|contract/i)
      expect(at.seen).toEqual([])
      expect(await get(env.db, 'settings', 'flat-owner.v1')).toBeUndefined()
      // Nothing is in the way of a type whose contracts are there.
      expect(await prepareEnrollment(env, member, local, undefined, 'leanSphincsF')).toMatchObject({ chain: 31337 })
      await client.request({ method: 'anvil_setCode' as any, params: [address, code] as any })
    }
  } finally {
    proc.kill()
  }
}, 120_000)

anvil('shows the same code again when the member allows the key’s type meanwhile', async () => {
  of('leanSphincs160')
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { proc, url, client, account } = await startFlatLocal()
  try {
    vi.stubEnv('VITE_FLAT_RPC', url)
    const local = await connectFlat(url)
    const env = await browser()
    const at = phone(env)
    const { review, confirm } = await enroll(env, local)
    // The request asks for the permission too, and is closed unanswered.
    at.instead = cancel
    await expect(confirm()).rejects.toThrow(PhoneCancelled)
    // On this path the member is there before the phone is asked. The words then allow the type
    // from somewhere else.
    const submit = async (to: Hex, data: Hex) => {
      const hash = await client.sendTransaction({ chain: null, account, to, data })
      expect((await client.waitForTransactionReceipt({ hash })).status).toBe('success')
    }
    const { plan, stamp } = flatBootstrap(31337, review.owner, manifest.profiles.leanSphincsF.id as Hex, manager.public)
    const deadline = (await client.getBlock()).timestamp + 600n
    const allow = signerRequest({
      kind: 'configure', chain: 31337, genesis: manager.public, plan, stamp, signer: { profile: 'leanSphincsF', material: manager.public },
      profile: 'leanSphincs160', enable: true, deadline,
    })
    const { proofs: [{ proof }] } = await checkReply(core, allow, await phoneReply(core, allow, [manager]))
    await submit(review.owner, encodeFunctionData({ abi: D6_ABI, functionName: 'configure', args: [0n, LEAN160_PROFILE, true, { deadline, proof }, 0n] }))
    // The same code as before, though this setup wouldn't ask for the permission any more. What
    // the reply holds of it stays unused: the grant goes to the owner alone.
    const sent: string[] = []
    const wallet = await confirm({ ...local, send: async (address, data, value) => { sent.push(address); return local.send(address, data, value) } } as Local)
    expect(at.seen).toHaveLength(2)
    expect(at.seen[1]).toBe(at.seen[0])
    expect(sent).toContain(review.owner)
    expect(sent).not.toContain(MULTISEND.address)
    expect(wallet).toMatchObject({ holder: 'phone', owner: review.owner, safe: review.safe })
    // `since`: this record was there before the wallet's contracts
    expect(await saved(env)).toEqual({ ...walletRecord(), since: expect.any(String) })
  } finally {
    proc.kill()
  }
}, 120_000)

anvil.each(TYPES)('recovers a sponsored setup at each crash point (%s)', async (t) => {
  of(t)
  const lean = t === 'leanSphincs160'
  const { proc, url, client, account, deployer, factory } = await startFlatLocal()
  try {
    vi.stubEnv('VITE_FLAT_RELAYER', relay)
    const fetch = globalThis.fetch
    const setups: Record<string, string>[] = []
    let lose: undefined | (() => Promise<void>)
    vi.stubGlobal('fetch', async (input: string, init: RequestInit) => {
      if (String(input) !== relay + '/flat/setup') return fetch(input, init)
      setups.push(JSON.parse(String(init.body)))
      await lose?.()
      const { chainId, owner, safe, device } = setups.at(-1)!
      return Response.json({ chainId, owner, safe, device, txHash: null })
    })
    vi.stubEnv('VITE_FLAT_RPC', url)
    const local = await connectFlat(url)
    const env = await browser()
    const at = phone(env)
    const { confirm } = await enroll(env, local)
    at.instead = cancel
    await expect(confirm()).rejects.toThrow(PhoneCancelled)
    // The reply was lost: the same bytes again. Then the request is accepted but its receipt isn't there.
    await expect(confirm()).rejects.toThrow()
    expect(at.seen[1]).toBe(at.seen[0])
    expect(setups).toHaveLength(1)
    // Again: the same proofs, without the phone.
    await expect(confirm()).rejects.toThrow()
    expect(at.seen).toHaveLength(2)
    expect(setups[1]).toEqual(setups[0])
    // The deadline passes: a new request, answered with the same key.
    await client.request({ method: 'evm_increaseTime' as any, params: ['0xf00'] as any })
    await client.request({ method: 'evm_mine' as any, params: [] as any })
    vi.useFakeTimers({ toFake: ['Date'], now: Date.now() + 3_840_000 })
    await expect(confirm()).rejects.toThrow()
    expect(at.seen).toHaveLength(3)
    expect(at.seen[2]).not.toBe(at.seen[0])
    expect(setups[2]).toMatchObject({ device: pays.public, manager: manager.public })
    expect(BigInt(setups[2].deadline)).toBeGreaterThan(BigInt(setups[0].deadline))
    // A key of the 160 type is named as such, with the manager's permission for the type from the same reply.
    expect([setups[2].keyType, size((setups[2].allow ?? '0x') as Hex)]).toEqual(lean ? [4, 4_660] : [undefined, 0])

    // Someone submits only the owner and the grant: the Safe is missing. The same proofs repair it.
    const { owner, safe, grant, possession } = setups[2] as Record<string, Hex>
    const submit = async (to: Hex, data: Hex) => {
      const hash = await client.sendTransaction({ chain: null, account, to, data })
      expect((await client.waitForTransactionReceipt({ hash })).status).toBe('success')
    }
    await submit(deployer, flatMember(manager.public).data)
    if (lean) await submit(owner, encodeFunctionData({
      abi: D6_ABI, functionName: 'configure', args: [0n, LEAN160_PROFILE, true, { deadline: BigInt(setups[2].deadline), proof: setups[2].allow as Hex }, 0n],
    }))
    await submit(owner, encodeFunctionData({ abi, functionName: 'edit', args: [
      0n, DEVICE, [lean ? LEAN160_ID : manifest.profiles.leanSphincsF.id as Hex, pays.public, safe, 0n, 0, 24], [BigInt(setups[2].deadline), grant], possession, 0n,
    ] }))
    await expect(confirm()).rejects.toThrow()
    expect(at.seen).toHaveLength(3)
    // The same proofs, without the phone. The member allows the type by now, so that proof stays here.
    const { allow: _allow, ...repair } = setups[2]
    expect(setups[3]).toEqual(repair)
    // Another browser at this point needs the phone's approval once, and the phone names the same key.
    // Whatever type a new wallet's key would get there: this wallet has its key, and keeps its type.
    const repairing = await browser()
    const beside = phone(repairing)
    await expect((await enroll(repairing, local, otherType())).confirm()).rejects.toThrow()
    expect(beside.seen).toHaveLength(1)
    expect(setups[4]).toEqual({ ...repair, deadline: setups[4].deadline, grant: setups[4].grant, possession: setups[4].possession })
    expect(setups[4]).toMatchObject({ owner, safe, device: pays.public })
    // The relayer creates the Safe, and its answer is lost: the next try finds the finished wallet.
    lose = async () => {
      const creation = soloCreation(owner)
      await submit(factory, encodeFunctionData({ abi, functionName: 'createProxyWithNonce', args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)] }))
      throw new Error('lost response')
    }
    await expect(confirm()).rejects.toThrow('lost response')
    expect(await confirm()).toMatchObject({ holder: 'phone', owner, safe })
    expect(setups).toHaveLength(6)
    expect(at.seen).toHaveLength(3)
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    const direct = await connectFlat(url)

    // Another browser with the same phone: one approval, which tells it the key, and no transaction.
    const again = await browser()
    const other = phone(again)
    const readonly = { ...direct, send: async () => { throw new Error('nothing to send') } } as Local
    const second = await enroll(again, readonly, otherType())
    expect(await second.confirm()).toMatchObject({ holder: 'phone' })
    expect(other.seen).toHaveLength(1)
    expect(await saved(again)).toEqual(walletRecord())
    // A phone that answers with a key of another setup is refused.
    const wrong = await browser()
    phone(wrong, keyOf(t, 13))
    await expect((await enroll(wrong, readonly)).confirm()).rejects.toThrow('another key')
  } finally {
    proc.kill()
  }
}, 240_000)
