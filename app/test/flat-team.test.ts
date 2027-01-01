import { existsSync, readFileSync } from 'node:fs'
import { type Address, type Hex, bytesToHex, encodeAbiParameters, encodeFunctionData, getAddress, hexToBytes, keccak256, padHex, parseAbi, parseAbiParameters, toHex, zeroHash } from 'viem'
import { afterAll, beforeAll, describe, expect, it, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type Ctx, safeState } from '../src/lib/chain'
import type { ChainConfig } from '../src/lib/chains'
import { type Listed, checkConfirmations, safeTxData } from '../src/lib/confirmations'
import manifest from '../../contracts/flat-owner.json'
import { type StatelessRecord, all, get } from '../src/lib/db'
import { D6_ABI } from '../src/lib/flat-d6'
import { flatDeadline } from '../src/lib/flat-deadline'
import { paysFrom, readDevices } from '../src/lib/flat-devices'
import { LEAN160_ID } from '../src/lib/flat-lean160'
import {
  DEVICE, FACTORY_ABI, type Local, OWNER_ABI, RemovedKeyError, TEAM_ROW, connectFlat, context, grantTeamKey, readFlat, readJoin, replaceFlatDevice, setupFlat, stored,
  teamState, teamVote,
} from '../src/lib/flat-owner'
import { type Core, Refused, recordStatelessThen } from '../src/lib/keylog'
import type { PaymentType } from '../src/lib/signer-request'
import { type SafeTx, batchTx, cancelTx, execCalldata, pack, parseSignature, safeTx } from '../src/lib/safe'
import { TEAM_TEXTS } from '../src/lib/team-send'
import { DEFAULT_HANDLER, SENTINEL, SLOTS } from '../src/lib/safe-settings'
import { SAFE_141, creationAddress, initializer } from '../src/lib/solo'
import { directCore, freshDb, randAddress, wasm } from './flat-helpers'

// The local browser wallet's build: Safe's code pinned from the local artifacts (scripts/wallet-local.ts).
await vi.hoisted(async () => {
  const { existsSync } = await import('node:fs')
  const { walletPins } = await import('../scripts/wallet-local')
  const built = existsSync(new URL('../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeProxy.sol/SafeProxy.json', import.meta.url))
  vi.stubGlobal('__LOCAL_SAFE_PINS__', built ? walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development') : null)
})

const CHECK_ABI = parseAbi(['function checkNSignatures(bytes32 dataHash, bytes data, bytes signatures, uint256 requiredSignatures) view'])

async function wallet(local: Local, type: PaymentType) {
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  return { env, manager, ...await setupFlat(env, manager, local, undefined, type) }
}

type Wallet = Awaited<ReturnType<typeof wallet>>
type Chain = Awaited<ReturnType<typeof startFlatLocal>>

const artifacts = existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json')
// One Anvil for every scenario, run in order: each starts from the chain the one before left.
// Run with two wallets of leanSPHINCS-f payment keys, with two of leanSPHINCS:160-v1 ones, whose
// keys for the team Safe are of that type too, and with one of each.
describe.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1').each([
  ['leanSphincsF', 'leanSphincsF'], ['leanSphincs160', 'leanSphincs160'], ['leanSphincs160', 'leanSphincsF'],
] as const)('a 2-of-3 team Safe on Anvil, its Winterlock signers’ keys of %s and %s', (typeA, typeB) => {
  let chain: Chain
  let client: Chain['client']
  let local: Local
  let a: Wallet
  let b: Wallet
  let key: Address
  let team: Address
  let granted: Awaited<ReturnType<typeof grantTeamKey>>
  const wallets: Wallet[] = []
  const to = getAddress(toHex(0x5678, { size: 20 }))
  const next = safeTx({ to, value: 1n, nonce: 1n })

  const kinds = async (db: IDBDatabase) => (await all<StatelessRecord>(db, 'stateless')).map(r => r.kind)
  const rowOf = (owner: Address, row: bigint) => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row] })
  const create = async (owners: Address[], threshold: number, salt: bigint) => {
    const proxyCode = await client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
    const c = { singleton: SAFE_141.singletonL2, owners, threshold, fallbackHandler: SAFE_141.fallbackHandler, saltNonce: String(salt) }
    await local.send(SAFE_141.factory, encodeFunctionData({ abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [c.singleton, initializer(c), salt] }))
    return creationAddress(c, proxyCode)
  }
  // The Safe's own check, with its nonce slot (5) set to `nonce`.
  const check = (t: SafeTx, signatures: Hex, required: bigint, nonce: bigint) => {
    const data = safeTxData(local.chain, team, t)
    return client.call({
      to: team, data: encodeFunctionData({ abi: CHECK_ABI, functionName: 'checkNSignatures', args: [keccak256(data), data, signatures, required] }),
      stateOverride: [{ address: team, stateDiff: [{ slot: toHex(5n, { size: 32 }), value: toHex(nonce, { size: 32 }) }] }],
    })
  }
  // A storage slot set to a random address while `run` runs, then put back.
  const withSlot = async (address: Address, slot: Hex, run: () => Promise<unknown>, value: Hex = padHex(randAddress(), { size: 32 })) => {
    const kept = await client.getStorageAt({ address, slot })
    const set = (value: Hex) => client.transport.request({ method: 'anvil_setStorageAt', params: [address, slot, value] })
    await set(value)
    try { await run() } finally { await set(kept!) }
  }

  beforeAll(async () => {
    chain = await startFlatLocal()
    client = chain.client
    local = await connectFlat(chain.url)
    a = await wallet(local, typeA)
    wallets.push(a)
    b = await wallet(local, typeB)
    wallets.push(b)
    // Two Winterlock signers and an ordinary key.
    key = randAddress()
    team = await create([a.owner, b.owner, key], 2, 1n)
  }, 120_000)

  afterAll(async () => {
    for (const w of wallets) {
      await w.manager.call('forget')
      await w.env.core.call('forgetKeys')
      w.env.db.close()
    }
    chain?.proc.kill()
  })

  it('reads each wallet’s own Safe as verified: its member allows the two key types it was made with and nothing else', async () => {
    for (const w of [a, b]) expect((await readFlat(w.env, local)).verifiedQuorum).toBe(true)
    const allowed = (owner: Address) => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'active', args: [LEAN160_ID] })
    expect([await allowed(a.owner), await allowed(b.owner)]).toEqual([true, true])
  })

  it('reads the Safe and what each signer is', async () => {
    expect(await teamState(a.env, local, team)).toEqual({
      owner: a.owner, safe: team, threshold: 2n, nonce: 0n, balance: 0n,
      owners: [{ address: a.owner, kind: 'winterlock' }, { address: b.owner, kind: 'winterlock' }, { address: key, kind: 'key' }],
    })
  })

  it('grants a payment key for the Safe, sealed with the wallet’s keys, in row DEVICE + 2, once', async () => {
    const before = await kinds(a.env.db)
    granted = await grantTeamKey(a.env, a.manager, local, team)
    expect(granted.registration).toMatch(/^0x[0-9a-f]{64}$/)
    expect(await rowOf(a.owner, TEAM_ROW)).toMatchObject({
      stamp: granted.registration, key: { scope: team, rights: 8, height: 0, profile: typeA === 'leanSphincs160' ? LEAN160_ID : manifest.profiles.leanSphincsF.id },
    })
    expect(await kinds(a.env.db)).toEqual([...before, 'flat-grant', 'flat-possession'])
    expect(await grantTeamKey(a.env, a.manager, local, team)).toEqual(granted)
    expect(await kinds(a.env.db)).toEqual([...before, 'flat-grant', 'flat-possession'])
    const raw = await get<Record<string, unknown>>(a.env.db, 'settings', 'flat-owner.v1')
    expect(raw?.sealed).toBeDefined()
    expect(raw?.value).toBeUndefined()
    const [entry] = (await stored(a.env.db)).teams!
    expect(entry).toMatchObject({ chain: local.chain, safe: team, row: String(TEAM_ROW), registration: granted.registration })
    expect(entry.key?.publicKey).toBe((await rowOf(a.owner, TEAM_ROW)).key.material)
  })

  it('grants a key whose send never answered on the next attempt, the same key at the same row', async () => {
    const silent = { ...local, send: async (): Promise<never> => { throw new Error('no answer') } }
    await expect(grantTeamKey(b.env, b.manager, silent, team)).rejects.toThrow('no answer')
    const waiting = (await stored(b.env.db)).teams!
    expect(waiting).toHaveLength(1)
    expect((await rowOf(b.owner, TEAM_ROW)).stamp).toBe(zeroHash)
    const grantedB = await grantTeamKey(b.env, b.manager, local, team)
    expect((await stored(b.env.db)).teams).toEqual([{ ...waiting[0], registration: grantedB.registration }])
    expect((await rowOf(b.owner, TEAM_ROW)).key.material).toBe(waiting[0].key!.publicKey)
  })

  it('signs votes the Safe counts once its nonce is the transaction’s + 1, as in execTransaction, and together they execute it', async () => {
    await local.send(team, '0x', 10n)
    const tx = safeTx({ to, value: 3n, nonce: 0n })
    const va = await teamVote(a.env, local, team, tx)
    const vb = await teamVote(b.env, local, team, tx)
    expect(keccak256(safeTxData(local.chain, team, tx))).toBe(va.hash)
    expect(vb.hash).toBe(va.hash)
    await check(tx, va.signature, 1n, 1n)
    await check(tx, vb.signature, 1n, 1n)
    await expect(check(tx, va.signature, 1n, 0n)).rejects.toThrow()
    await expect(check(tx, va.signature, 2n, 1n)).rejects.toThrow()
    const both = pack([va, vb].map(v => ({ ...parseSignature(v.signature) as { owner: Address; data: Uint8Array }, contract: true })))
    await check(tx, both, 2n, 1n)
    const paid = await client.getBalance({ address: to })
    await local.send(team, execCalldata(tx, both))
    expect(await client.getBalance({ address: to })).toBe(paid + 3n)
    expect(await teamState(a.env, local, team)).toMatchObject({ nonce: 1n, balance: 7n, registration: granted.registration })
    await expect(teamVote(a.env, local, team, tx)).rejects.toThrow('nonce changed')
  })

  it('refuses a call to the Safe itself, a delegatecall and a batch directly in teamVote, signing nothing; a cancel passes', async () => {
    const before = await kinds(a.env.db)
    const SELF = parseAbi(['function addOwnerWithThreshold(address owner, uint256 threshold)', 'function setGuard(address guard)'])
    const addOwner = encodeFunctionData({ abi: SELF, functionName: 'addOwnerWithThreshold', args: [randAddress(), 1n] })
    const setGuard = encodeFunctionData({ abi: SELF, functionName: 'setGuard', args: [to] })
    const refusedTxs: [SafeTx, string][] = [
      [safeTx({ to: team, data: addOwner, nonce: 1n }), TEAM_TEXTS.selfCall('addOwnerWithThreshold')],
      [safeTx({ to: team, data: setGuard, nonce: 1n }), TEAM_TEXTS.selfCall('setGuard')],
      [safeTx({ to, value: 0n, data: '0x12345678', operation: 1, nonce: 1n }), TEAM_TEXTS.notCall],
      [batchTx([{ to, value: 1n, data: '0x' }, { to, value: 2n, data: '0x' }], 1n), TEAM_TEXTS.notCall],
    ]
    for (const [bad, expected] of refusedTxs) {
      const err = await teamVote(a.env, local, team, bad).catch((e: unknown) => e)
      expect(err).toBeInstanceOf(Refused)
      expect((err as Error).message).toBe(expected)
    }
    expect(await kinds(a.env.db)).toEqual(before)
    const cancel = cancelTx(team, 1n)
    const vc = await teamVote(a.env, local, team, cancel)
    await check(cancel, vc.signature, 1n, 2n)
  })

  it('refuses a Safe without this signer and the wallet’s own Safe', async () => {
    const other = await create([b.owner, chain.token], 1, 2n)
    expect((await teamState(b.env, local, other)).owners).toEqual([{ address: b.owner, kind: 'winterlock' }, { address: chain.token, kind: 'contract' }])
    await expect(teamState(a.env, local, other)).rejects.toThrow('isn’t an owner')
    await expect(grantTeamKey(a.env, a.manager, local, other)).rejects.toThrow('isn’t an owner')
    await expect(teamState(a.env, local, a.safe)).rejects.toThrow('own Safe')
  })

  it('refuses a team Safe with a module, a guard or its own handler, and signs nothing', async () => {
    const signed = await kinds(a.env.db)
    const moduleSlot = keccak256(encodeAbiParameters(parseAbiParameters('address, uint256'), [SENTINEL, 1n]))
    for (const [slot, reason] of [[moduleSlot, 'module'], [SLOTS.guard as Hex, 'guard'], [SLOTS.fallbackHandler as Hex, 'handler']] as const) {
      await withSlot(team, slot, async () => {
        const words = 'This Safe has a module, a guard or its own handler, which the wallet doesn’t sign for.'
        await expect(teamState(a.env, local, team)).rejects.toThrow(words)
        await expect(teamVote(a.env, local, team, next)).rejects.toThrow(words)
        // which of them, for a screen that says it in its own words
        await expect(teamState(a.env, local, team)).rejects.toMatchObject({ reason })
      })
      // The wallet's own Safe, which the wallet set up, says it changed.
      await withSlot(a.safe, slot, () => expect(readFlat(a.env, local)).rejects.toThrow('The local Safe guard, modules or fallback handler changed.'))
    }
    expect(await kinds(a.env.db)).toEqual(signed)
    expect((await teamState(a.env, local, team)).registration).toBe(granted.registration)
  })

  it('refuses a team Safe of another version, and signs nothing', async () => {
    const signed = await kinds(a.env.db)
    const singleton = toHex(0n, { size: 32 })
    await withSlot(team, singleton, async () => {
      const words = 'The wallet doesn’t sign for this Safe’s version.'
      await expect(teamState(a.env, local, team)).rejects.toThrow(words)
      await expect(teamVote(a.env, local, team, next)).rejects.toThrow(words)
      await expect(teamState(a.env, local, team)).rejects.toMatchObject({ reason: 'version' })
    })
    await withSlot(a.safe, singleton, () => expect(readFlat(a.env, local)).rejects.toThrow('The local Safe proxy or singleton changed.'))
    expect(await kinds(a.env.db)).toEqual(signed)
    expect((await teamState(a.env, local, team)).registration).toBe(granted.registration)
  })

  it('reads a Safe for joining: its signers and their kinds, whether this signer is one, why it can’t be added, and signs nothing', async () => {
    const signed = await kinds(a.env.db)
    const owners = [{ address: a.owner, kind: 'winterlock' }, { address: b.owner, kind: 'winterlock' }, { address: key, kind: 'key' }]
    expect(await readJoin(local, team, a.owner)).toEqual({ owners, threshold: 2, signer: true })
    expect(await readJoin(local, team, randAddress())).toEqual({ owners, threshold: 2, signer: false })
    const moduleSlot = keccak256(encodeAbiParameters(parseAbiParameters('address, uint256'), [SENTINEL, 1n]))
    const slots: [Hex, string, Hex?][] = [
      [moduleSlot, 'module'], [SLOTS.guard as Hex, 'guard'], [SLOTS.fallbackHandler as Hex, 'handler'],
      [SLOTS.fallbackHandler as Hex, 'no-handler', zeroHash],
      [SLOTS.fallbackHandler as Hex, 'handler-version', padHex(DEFAULT_HANDLER['1.3.0'].address, { size: 32 })],
    ]
    for (const [slot, refused, value] of slots)
      await withSlot(team, slot, async () => expect(await readJoin(local, team, a.owner)).toMatchObject({ refused, signer: true }), value)
    // Safe 1.4.1 has no module guard: a word in 1.5.0's slot is never read, and refuses nothing
    await withSlot(team, SLOTS.moduleGuard as Hex, async () => expect(await readJoin(local, team, a.owner)).toEqual({ owners, threshold: 2, signer: true }))
    // a singleton that isn't a Safe, and an address with no code
    await withSlot(team, toHex(0n, { size: 32 }), () => expect(readJoin(local, team, a.owner)).rejects.toThrow('doesn’t answer as a Safe does'))
    await expect(readJoin(local, randAddress(), a.owner)).rejects.toThrow('no Safe at this address')
    expect(await kinds(a.env.db)).toEqual(signed)
  })

  it('reads a Safe of another version as the version refused: Safe 1.4.1 non-L2, 1.5.0, the pinned singleton behind other proxy code; signs nothing', async () => {
    const signed = await kinds(a.env.db)
    const runtime = (path: string) => JSON.parse(readFileSync(new URL(`../../contracts/lib/${path}`, import.meta.url), 'utf8')).deployedBytecode.object as Hex
    const setCode = (address: Address, code: Hex) => client.transport.request({ method: 'anvil_setCode', params: [address, code] })
    // Safe's singletons at their canonical addresses (exposure/src/lib/known.ts); each answers VERSION()
    const singletons: [Address, string][] = [
      ['0x41675C099F32341bf84BFc5382aF534df5C7461a', 'safe-smart-account-v1.4.1/build/forge-out/Safe.sol/Safe.json'],
      ['0xEdd160fEBBD92E350D4D398fb636302fccd67C7e', 'safe-smart-account-v1.5.0/build/forge-out/SafeL2.sol/SafeL2.json'],
    ]
    for (const [singleton, path] of singletons) {
      await setCode(singleton, runtime(path))
      await withSlot(team, zeroHash, async () => expect(await readJoin(local, team, a.owner)).toEqual({ refused: 'version', signer: false }), padHex(singleton, { size: 32 }))
    }
    // the pinned 1.4.1 L2 singleton behind proxy code that isn't the pinned proxy's
    const proxy = (await client.getCode({ address: team }))!
    await setCode(team, `${proxy}00`)
    try {
      expect(await readJoin(local, team, a.owner)).toEqual({ refused: 'version', signer: false })
    } finally {
      await setCode(team, proxy)
    }
    expect(await readJoin(local, team, a.owner)).toMatchObject({ signer: true })
    expect(await kinds(a.env.db)).toEqual(signed)
  })

  it('retires every team key on a device replacement, and a fresh grant takes the next row', async () => {
    await replaceFlatDevice(a.env, a.manager, local, await readFlat(a.env, local))
    expect((await rowOf(a.owner, TEAM_ROW)).stamp).toBe(zeroHash)
    expect((await teamState(a.env, local, team)).registration).toBeUndefined()
    await expect(teamVote(a.env, local, team, next)).rejects.toThrow('no payment key')
    expect((await stored(a.env.db)).teams).toEqual([{ chain: local.chain, safe: team, row: String(TEAM_ROW), registration: granted.registration, retired: true }])
    const regranted = await grantTeamKey(a.env, a.manager, local, team)
    expect((await rowOf(a.owner, TEAM_ROW + 1n)).stamp).toBe(regranted.registration)
    const again = await teamVote(a.env, local, team, next)
    await check(next, again.signature, 1n, 2n)
  })

  it('counts each vote as the Safe counts it in execTransaction; a forged one, one for another nonce or transaction and one at a used nonce count nowhere', async () => {
    const ctx: Ctx = { chain: { id: local.chain } as ChainConfig, rpcUrl: chain.url, client: local.client as unknown as Ctx['client'] }
    const counted = async (t: SafeTx, listed: Listed[]) => {
      const hash = keccak256(safeTxData(local.chain, team, t))
      const block = await client.getBlockNumber({ cacheTime: 0 })
      return checkConfirmations(ctx, team, t, hash, hash, await safeState(ctx, team, block), listed, block)
    }
    const listed = (signature: Hex): Listed => ({ owner: parseSignature(signature).owner, signature })
    const va = (await teamVote(a.env, local, team, next)).signature
    const vb = (await teamVote(b.env, local, team, next)).signature
    const now = await counted(next, [listed(va), listed(vb), listed(va)])
    expect(now.list.map(x => [x.counts, x.why])).toEqual([[true, undefined], [true, undefined], [false, 'duplicate']])
    expect(now.sigs.map(x => x.owner).sort()).toEqual([a.owner, b.owner].sort())
    // a vote at a later nonce counts as the Safe will count it at its turn
    const later = safeTx({ to, value: 2n, nonce: 2n })
    const vl = (await teamVote(b.env, local, team, later)).signature
    expect((await counted(later, [listed(vl)])).sigs).toHaveLength(1)
    // a byte of the proof changed; the same transfer at the next nonce; another transfer
    const forged = hexToBytes(va)
    forged[97 + 448 + 100] ^= 1
    const sameAtNext = (await teamVote(a.env, local, team, safeTx({ to, value: 1n, nonce: 2n }))).signature
    const refused = await counted(next, [listed(bytesToHex(forged)), listed(sameAtNext), listed(vl)])
    expect(refused.list.map(x => [x.counts, x.why])).toEqual([[false, 'invalid'], [false, 'invalid'], [false, 'invalid']])
    expect(refused.sigs).toEqual([])
    // what was counted is what the Safe takes: it executes with the two votes counted
    const paid = await client.getBalance({ address: to })
    await local.send(team, execCalldata(next, pack(now.sigs)))
    expect(await client.getBalance({ address: to })).toBe(paid + 1n)
    // then its nonce is used: its votes count no more
    const used = await counted(next, [listed(va), listed(vb)])
    expect(used.list.map(x => [x.counts, x.why])).toEqual([[false, 'invalid'], [false, 'invalid']])
    // and the later one is next in turn
    expect((await counted(later, [listed(vl)])).sigs).toHaveLength(1)
  })

  it('takes a key whose type its manager ended as no key, though its row is as it was', async () => {
    const { owner, safe, env, manager } = a
    const abi = D6_ABI
    const profileOf = parseAbi([
      'struct Profile { address adapter; bytes32 runtime; address dependency; bytes32 dependencyRuntime; bytes32 parameters; bool oneTime; }',
      'function profileOf(bytes32) view returns (Profile)',
    ])
    const keys = await stored(env.db) as { managerSeed: Hex; managerDerivation: string; manager: Hex }
    const [plan, { stamp }, lean160, deadline] = await Promise.all([
      client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'planHash' }), rowOf(owner, 0n),
      client.readContract({ address: owner, abi: profileOf, functionName: 'profileOf', args: [LEAN160_ID] }), flatDeadline(local.client),
    ])
    const intent = {
      ctx: context(local.chain, owner, plan, 0n, stamp), op: 0,
      body: hexToBytes(encodeAbiParameters(parseAbiParameters('bytes32,bool,uint64'), [LEAN160_ID, false, deadline])),
    }
    const digest = await env.core.call<Uint8Array>('flatOperationDigest', intent)
    expect(toHex(digest)).toBe(await client.readContract({ address: owner, abi, functionName: 'configureDigest', args: [0n, LEAN160_ID, false, deadline] }))
    await manager.call('openFlatManager', { seed: hexToBytes(keys.managerSeed), derivation: keys.managerDerivation, expected: hexToBytes(keys.manager) })
    const proof = toHex(await recordStatelessThen(env.db, env.core, { kind: 'flat', signer: 'member', publicKey: keys.manager }, digest,
      { kind: 'flat-configure', chain: local.chain, detail: LEAN160_ID }, records => manager.call<Uint8Array>('flatSignConfigure', { ...intent, records })))
    const before = [await rowOf(owner, DEVICE), await rowOf(owner, TEAM_ROW + 1n)]
    await local.send(owner, encodeFunctionData({ abi, functionName: 'configure', args: [0n, lean160, false, { deadline, proof }, 0n] }))
    expect([await rowOf(owner, DEVICE), await rowOf(owner, TEAM_ROW + 1n)]).toEqual(before)

    const ended = typeA === 'leanSphincs160'
    const [device] = await readDevices(local, owner)
    expect(device.keys.map(k => k.ended ?? false)).toEqual([ended, ended])
    expect([safe, team].map(s => paysFrom(device, s))).toEqual([!ended, !ended])
    expect((await teamState(env, local, team)).registration === undefined).toBe(ended)
    if (!ended) return void expect((await readFlat(env, local)).verifiedQuorum).toBeUndefined()
    await expect(readFlat(env, local)).rejects.toThrow(RemovedKeyError)
    const signed = (await kinds(env.db)).length
    await expect(teamVote(env, local, team, next)).rejects.toThrow('no payment key')
    await expect(grantTeamKey(env, manager, local, team)).rejects.toThrow()
    expect((await kinds(env.db)).length).toBe(signed)
  })
})
