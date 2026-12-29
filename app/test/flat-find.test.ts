// Finding the wallets of recovery words (src/lib/flat-find.ts), against the real contracts on Anvil:
// one made with them, one whose words were changed to them or away from them, wholly or in part, and
// what the relayer's list can get wrong. With RELAYER_DIR, a relayer with GET /signers keeps the list.
import { existsSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { type Address, type Hex, encodeFunctionData, getAddress, hexToBytes, toHex, zeroAddress, zeroHash } from 'viem'
import { afterEach, describe, expect, it, onTestFinished, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { FLAT_DEPLOYER, flatMember, flatMemberRuntime } from '../src/lib/flat-address'
import { type Key, NO_KEY } from '../src/lib/flat-bootstrap'
import { flatDeadline } from '../src/lib/flat-deadline'
import { type WordsKeys, findWallets, wordsKeys } from '../src/lib/flat-find'
import { LEAN160_ID } from '../src/lib/flat-lean160'
import {
  DEVICE, FACTORY_ABI, type Local, OWNER_ABI, WORDS_ROW, addresses, connectFlat, context, editBody, sendFlatBatch, setupFlat, stored,
} from '../src/lib/flat-owner'
import { forgetHeldRefusals } from '../src/lib/flat-relay'
import type { Core } from '../src/lib/keylog'
import { GUARDIAN_ROW } from '../src/lib/signer-request'
import { SAFE_141, initializer } from '../src/lib/solo'
import { directCore, freshDb, randAddress, wasm } from './flat-helpers'
import { type TestKey, paymentKey160, testKey } from './signer-phone'

await vi.hoisted(async () => {
  const { existsSync } = await import('node:fs')
  const { walletPins } = await import('../scripts/wallet-local')
  const built = existsSync(new URL('../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeProxy.sol/SafeProxy.json', import.meta.url))
  vi.stubGlobal('__LOCAL_SAFE_PINS__', built ? walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development') : null)
})
const built = existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') || process.env.FLAT_OWNER_TESTS === '1'
const F = manifest.profiles.leanSphincsF.id as Hex
const RELAY = 'http://127.0.0.1:9'

afterEach(() => {
  vi.restoreAllMocks()
  vi.unstubAllEnvs()
  forgetHeldRefusals()
})

/** The two keys that some words give; no words are behind these. */
interface Words extends WordsKeys { root: TestKey; own: TestKey }
const words = (fill: number): Words => {
  const [root, own] = [testKey(wasm, 'leanSphincsF', fill), paymentKey160(wasm, fill)]
  return { root, own, manager: root.public, payment: own.public }
}
const managerKey = (w: Words): Key => ({ profile: F, material: w.manager, scope: zeroAddress, start: 0n, height: 0, rights: 3 })
const wordsKey = (w: Words, safe: Address): Key => ({ profile: LEAN160_ID, material: w.payment, scope: safe, start: 0n, height: 0, rights: 8 })

async function chain() {
  const { proc, url } = await startFlatLocal()
  onTestFinished(() => { proc.kill() })
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  vi.stubEnv('VITE_FLAT_RPC', url)
  return connectFlat(url)
}

/** A wallet made with `first`, whose rows a test then writes. */
async function wallet(local: Local, first: Words, withSafe = true) {
  const { client } = local
  const { owner, safe, data, creation } = await addresses(local, first.manager)
  await local.send(FLAT_DEPLOYER, data)
  if (withSafe) await local.send(SAFE_141.factory, encodeFunctionData({
    abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
  }))
  /** `key` in `row`, granted by the manager `by` and proved by itself. */
  const put = async (by: Words, row: bigint, key: Key, own?: TestKey) => {
    const at = { address: owner, abi: OWNER_ABI } as const
    const [plan, { stamp }, head, deadline] = await Promise.all([
      client.readContract({ ...at, functionName: 'planHash' }), client.readContract({ ...at, functionName: 'rowAt', args: [0n] }),
      client.readContract({ ...at, functionName: 'head', args: [row >> 64n] }), flatDeadline(client),
    ])
    const intent = { ctx: context(local.chain, owner, plan, 0n, stamp), body: editBody(row, head, key, deadline) }
    const sign = (one: TestKey, op: number) => toHex(one.sign('flatOperationDigest', { ...intent, op }, wasm.flat_operation_digest(intent.ctx, op, intent.body)))
    await sendFlatBatch(local, [{ to: owner, value: 0n, data: encodeFunctionData({
      abi: OWNER_ABI, functionName: 'edit', args: [0n, row, key, { deadline, proof: sign(by.root, 1) }, own ? sign(own, 2) : '0x', 0n],
    }) }])
  }
  return { keys: first, owner, safe, put }
}

/** The relayer's list, answered here: the members of each id, or what `answer` makes of it. */
function list(members: Record<Hex, Address[]>, over: Record<string, unknown> = {}, status = 200) {
  vi.stubEnv('VITE_FLAT_RELAYER', RELAY)
  const asked: string[] = []
  const fetch = globalThis.fetch
  const spy = vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
    const url = String(input)
    if (!url.startsWith(RELAY)) return fetch(input, init)
    asked.push(url.slice(RELAY.length))
    const [, chainId, id] = /^\/signers\/(\d+)\/(0x[0-9a-f]{64})$/.exec(asked.at(-1)!)!
    return Response.json({ chainId: Number(chainId), id, members: members[id as Hex] ?? [], scannedTo: 0, complete: true, ...over }, { status })
  })
  return { asked, end: () => { spy.mockRestore(); vi.stubEnv('VITE_FLAT_RELAYER', '') } }
}

describe.skipIf(!built)('the wallets of recovery words', () => {
  it('finds one made with them by its address, whatever the list says', async () => {
    const local = await chain()
    const session = flatManagerOps(wasm)
    const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as never }
    const { db } = await freshDb()
    const made = await setupFlat({ db, core: directCore() }, manager, local)
    const saved = await stored(db) as { managerSeed: Hex; manager: Hex; publicKey: Hex }
    const keys = await wordsKeys(manager, hexToBytes(saved.managerSeed))
    expect(keys.manager).toBe(saved.manager)
    const wanted = {
      owner: made.owner, safe: made.safe, state: 'live', made: true, opens: true, pays: true, others: [],
      mine: [
        { row: 0n, type: 'leanSphincsF', material: keys.manager, safe: zeroAddress, rights: 3 },
        { row: WORDS_ROW, type: 'leanSphincs160', material: keys.payment, safe: made.safe, rights: 8 },
      ],
      devices: [{ block: 0, keys: [{ row: DEVICE, material: saved.publicKey, safe: made.safe, rights: 24 }] }],
    }
    const first = { owner: made.owner, safe: made.safe }
    const found = await findWallets(local, keys)
    expect(found).toMatchObject({ chain: local.chain, first, list: 'none', wallets: [wanted] })
    expect(found).not.toHaveProperty('typed')

    // Another network's words, or none yet: only a complete list says that there is no wallet.
    const nobody = words(41)
    const { owner, safe } = await addresses(local, nobody.manager)
    const cases = [
      ['complete', list({})], ['behind', { complete: false }], ['none', {}, 404], ['unreachable', { error: 'busy' }, 500],
      ['unreachable', { chainId: 1 }], ['unreachable', { id: zeroHash }], ['unreachable', { members: 'none' }], ['unreachable', { members: ['0x12'] }],
    ] as const
    for (const [state, over, status] of cases) {
      if (!('asked' in over)) list({}, over, status)
      const [none, still] = [await findWallets(local, nobody), await findWallets(local, keys)]
      expect(none).toMatchObject({ first: { owner, safe }, list: state, wallets: [] })
      expect(still).toMatchObject({ list: state, wallets: [wanted] })
      expect('scannedTo' in none).toBe(state === 'complete' || state === 'behind')
      vi.restoreAllMocks()
    }
  }, 120_000)

  it('finds one whose words were changed to them by the list, and says what each words’ keys still do', async () => {
    const local = await chain()
    const [old, next] = [words(21), words(22)]
    const { owner, safe, put } = await wallet(local, old)
    await put(old, WORDS_ROW, wordsKey(old, safe), old.own)
    const guardian = testKey(wasm, 'leanSphincsF', 23)
    await put(old, GUARDIAN_ROW, { ...managerKey(old), material: guardian.public, rights: 32 }, guardian)
    const members = { [old.manager]: [owner], [old.payment]: [owner], [next.manager]: [owner] }
    const at = (row: bigint, material: Hex) => expect.objectContaining({ row, material })

    // Half a change: the new words manage it, and the old ones still pay.
    await put(old, 0n, managerKey(next), next.root)
    let { asked, end } = list(members)
    expect((await findWallets(local, next)).wallets).toEqual([{
      owner, safe, state: 'live', made: false, opens: true, pays: false, mine: [at(0n, next.manager)], devices: [], others: [at(GUARDIAN_ROW, guardian.public), at(WORDS_ROW, old.payment)], unknown: 0,
    }])
    expect(asked).toEqual([next.manager, next.payment].map(id => `/signers/${local.chain}/${id}`))
    expect((await findWallets(local, old)).wallets).toEqual([{
      owner, safe, state: 'manager', made: true, opens: false, pays: true, mine: [at(WORDS_ROW, old.payment)], devices: [], others: [at(0n, next.manager), at(GUARDIAN_ROW, guardian.public)], unknown: 0,
    }])
    end()

    // The other half: the old words have nothing left in it.
    await put(next, WORDS_ROW, wordsKey(next, safe), next.own)
    ;({ end } = list({ ...members, [next.payment]: [owner] }))
    expect((await findWallets(local, next)).wallets).toMatchObject([{ state: 'live', opens: true, pays: true, others: [at(GUARDIAN_ROW, guardian.public)], unknown: 0 }])
    expect((await findWallets(local, old)).wallets).toMatchObject([{ state: 'manager', made: true, pays: false, mine: [] }])
    end()

    // The new words changed in turn: only the list still names them.
    const last = words(24)
    await put(next, 0n, managerKey(last), last.root)
    await put(last, WORDS_ROW, NO_KEY)
    ;({ end } = list({ ...members, [next.payment]: [owner] }))
    expect((await findWallets(local, next)).wallets).toMatchObject([{ state: 'manager', made: false, pays: false, mine: [] }])
    end()
    expect((await findWallets(local, next)).wallets).toEqual([])

    // Changed back to the first words. A key that another program put elsewhere is only counted.
    await put(last, 0n, managerKey(old), old.root)
    await put(old, 9n << 64n, wordsKey(next, safe), next.own)
    expect((await findWallets(local, old)).wallets).toMatchObject([{ state: 'live', made: true, opens: true, others: [at(GUARDIAN_ROW, guardian.public)], unknown: 1 }])
    await put(old, 0n, managerKey(last), last.root)

    // Without a list: by hand, at its Safe, its signer, or a Safe that it is one signer of.
    const team = { ...(await addresses(local, old.manager)).creation, owners: [randAddress(), owner], threshold: 2 }
    const { client } = local
    const shared = await client.simulateContract({
      address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [team.singleton, initializer(team), 5n],
    })
    await local.send(SAFE_141.factory, encodeFunctionData({ abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [team.singleton, initializer(team), 5n] }))
    for (const [typed, what] of [[safe, 'own'], [owner, 'own'], [shared.result, 'shared']] as const)
      expect(await findWallets(local, last, typed)).toMatchObject({ list: 'none', typed: what, wallets: [{ owner, safe, state: 'live', made: false }] })
    // Nothing of these words there: another's wallet, another contract, no contract.
    for (const typed of [safe, SAFE_141.factory, randAddress()])
      expect(await findWallets(local, words(25), typed)).toMatchObject({ typed: 'none', wallets: [] })
  }, 180_000)

  it('takes nothing from the list that the network doesn’t show', async () => {
    const local = await chain()
    const { client } = local
    const mine = words(31)
    const other = await wallet(local, words(32))
    // The same code with these words' key, put where they don't lead: whoever put it there could have
    // written its rows as they liked.
    const forged = randAddress()
    await client.request({ method: 'anvil_setCode' as never, params: [forged, flatMemberRuntime(mine.manager)] as never })
    // A wallet that names their payment key's hash as its first manager's key: anyone can make it.
    const { owner: named, data } = flatMember(mine.payment)
    await local.send(FLAT_DEPLOYER, data)
    const { end } = list({ [mine.manager]: [forged, SAFE_141.factory, randAddress()], [mine.payment]: [named] })
    expect(await findWallets(local, mine)).toMatchObject({ list: 'complete', wallets: [] })
    end()
    // The list is ahead of the endpoint: more may follow, rather than none, and the rest is found.
    const ahead = list({ [mine.manager]: [randAddress(), other.owner], [other.keys.manager]: [randAddress()] }, { scannedTo: 1_000_000 })
    expect(await findWallets(local, mine)).toMatchObject({ list: 'behind', wallets: [{ owner: other.owner, state: 'manager' }] })
    expect(await findWallets(local, other.keys)).toMatchObject({ list: 'behind', wallets: [{ owner: other.owner, state: 'live' }] })
    ahead.end()
    // A wallet it names wrongly comes as one these words may have had, never as theirs.
    list({ [mine.manager]: [other.owner] })
    expect((await findWallets(local, mine)).wallets).toMatchObject([{ owner: other.owner, state: 'manager', made: false, pays: false, mine: [] }])
  }, 120_000)

  it('tells a wallet without its Safe, and one whose Safe was changed', async () => {
    const local = await chain()
    const { client } = local
    const [half, moved] = [words(51), words(52)]
    await wallet(local, half, false)
    expect((await findWallets(local, half)).wallets).toMatchObject([{ state: 'unfinished', made: true, pays: false }])
    // The Safe moved to another wallet's signer, as another wallet with these words would do.
    const { safe } = await wallet(local, moved)
    expect((await findWallets(local, moved)).wallets).toMatchObject([{ state: 'live' }])
    await client.request({ method: 'anvil_setBalance' as never, params: [safe, toHex(10n ** 18n)] as never })
    await client.request({ method: 'anvil_impersonateAccount' as never, params: [safe] as never })
    const hash = await client.sendTransaction({
      chain: null, account: safe, to: safe,
      data: encodeFunctionData({ abi: [{ type: 'function', name: 'addOwnerWithThreshold', stateMutability: 'nonpayable', inputs: [{ type: 'address' }, { type: 'uint256' }], outputs: [] }], functionName: 'addOwnerWithThreshold', args: [getAddress(toHex(7, { size: 20 })), 1n] }),
    })
    expect((await client.waitForTransactionReceipt({ hash })).status).toBe('success')
    expect((await findWallets(local, moved)).wallets).toMatchObject([{ state: 'safe', refused: 'signers' }])
  }, 120_000)
})

describe.skipIf(!built || !process.env.RELAYER_DIR)('with a relayer’s own list', () => {
  it('finds a wallet by the words it was changed to', async () => {
    // As scripts/flat-testnet-relayer.mjs loads it: the relayer's imports of this repository are this checkout's.
    const { createServer } = await import('vite')
    const loader = await createServer({
      root: process.env.RELAYER_DIR, configFile: false, appType: 'custom', logLevel: 'error', server: { middlewareMode: true, hmr: false, ws: false, watch: null },
      optimizeDeps: { noDiscovery: true }, resolve: { dedupe: ['viem'], alias: [{ find: /^\.\.\/winterlock\//, replacement: fileURLToPath(new URL('../../', import.meta.url)) }] },
    })
    onTestFinished(() => loader.close())
    const { startFlatRelay } = await loader.ssrLoadModule('/test/flat-relay.ts')
    const relay = await startFlatRelay()
    onTestFinished(() => relay.close())
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    vi.stubEnv('VITE_FLAT_RPC', relay.rpc)
    const local = await connectFlat(relay.rpc)
    const [old, next] = [words(61), words(62)]
    const { owner, safe, put } = await wallet(local, old)
    vi.stubEnv('VITE_FLAT_RELAYER', relay.relay)
    expect(await findWallets(local, next)).toMatchObject({ list: 'behind', wallets: [] })
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    await put(old, 0n, managerKey(next), next.root)
    await put(next, WORDS_ROW, wordsKey(next, safe), next.own)
    vi.stubEnv('VITE_FLAT_RELAYER', relay.relay)
    await relay.readSigners()
    const { scannedTo, ...found } = await findWallets(local, next)
    expect(found).toMatchObject({ list: 'complete', wallets: [{ owner, safe, state: 'live', made: false, pays: true, others: [] }] })
    expect(BigInt(scannedTo!)).toBe(await local.client.getBlockNumber())
    expect(await findWallets(local, old)).toMatchObject({ list: 'complete', wallets: [{ owner, state: 'manager', made: true, pays: false }] })
    expect(await findWallets(local, words(63))).toMatchObject({ list: 'complete', wallets: [] })
  }, 180_000)
})
