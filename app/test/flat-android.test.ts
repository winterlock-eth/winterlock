import { existsSync } from 'node:fs'
import {
  type Hex, bytesToHex, concatBytes, encodeAbiParameters, getAddress, hexToBytes, parseAbi, parseAbiParameters, toBytes, zeroHash,
} from 'viem'
import { expect, it, onTestFinished } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { assertWalletProfile } from '../src/lib/browser-profile'
import { all, commitPhoneProfile, get, setting, wipe } from '../src/lib/db'
import { EVM } from '../src/lib/derivation'
import { connectFlat } from '../src/lib/flat-owner'
import { D6_ABI } from '../src/lib/flat-d6'
import { OWNER_ABI } from '../src/lib/flat-owner'
import { PAIR_REPLY, PHONE_ROW, phoneSetup } from '../src/lib/phone-pair'
import { phoneAction } from '../src/lib/phone-wallet'
import { FLAT_TREE_PREFIX, PHONE_PROFILE, type Sealed, dropKey } from '../src/lib/sealed'
import { directCore, freshDb, rand, wasm } from './flat-helpers'

function setup(cold: boolean) {
  return Uint8Array.of(cold ? 0x43 : 0x48, ...rand(32), ...(cold ? rand(32) : new Uint8Array(32)))
}

it('accepts only a tagged public setup with material for the chosen profile', () => {
  const cold = setup(true)
  const hot = setup(false)
  expect(phoneSetup(cold).cold).toBe(true)
  expect(phoneSetup(hot).cold).toBe(false)
  for (const data of [
    new Uint8Array(), cold.slice(0, 64), Uint8Array.of(...cold, 1),
    Uint8Array.of(0x43, ...hot.slice(1)), Uint8Array.of(0x48, ...cold.slice(1)),
    Uint8Array.of(0x44, ...cold.slice(1)), Uint8Array.of(0x48, ...new Uint8Array(64)),
  ]) expect(() => phoneSetup(data)).toThrow('public setup')
})

it('rejects stale phone state and a concurrent wipe, including the tree cache', async () => {
  const { db } = await freshDb()
  onTestFinished(() => db.close())
  await commitPhoneProfile(db, { id: 'first' })
  const raw = await get<{ sealed: Sealed }>(db, 'settings', PHONE_PROFILE)
  expect(raw).not.toHaveProperty('value')
  expect(raw?.sealed).toBeDefined()
  await commitPhoneProfile(db, { id: 'next' }, raw!.sealed)
  await expect(commitPhoneProfile(db, { id: 'old' }, raw!.sealed)).rejects.toThrow()
  expect(await setting(db, PHONE_PROFILE)).toEqual({ id: 'next' })
  const latest = await get<{ sealed: Sealed }>(db, 'settings', PHONE_PROFILE)
  await wipe(db)
  await expect(commitPhoneProfile(db, { id: 'old' }, latest!.sealed)).rejects.toThrow()
  await expect(commitPhoneProfile(db, { id: 'new' }, undefined, [{ key: 'flat-cache.v1:test', value: 'public' }])).rejects.toThrow()
  expect(await all(db, 'settings')).toEqual([])
})

const local = it.skipIf(!existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') && process.env.FLAT_OWNER_TESTS !== '1')
for (const cold of [true, false]) {
  local(`keeps an exclusive sealed ${cold ? 'phone' : 'browser'} payment profile and refuses stale approvals`, async () => {
    const { proc, url } = await startFlatLocal()
    onTestFinished(() => { proc.kill() })
    const { db } = await freshDb()
    onTestFinished(() => db.close())
    const env = { db, core: directCore() }
    const chain = await connectFlat(url)
    const begin = { kind: 'start', setup: setup(cold) } as const
    await expect(phoneAction(env, { ...chain, chain: 31338 }, begin)).rejects.toThrow('31337')
    await expect(phoneAction(env, { ...chain, relayer: 'http://127.0.0.1:8080' }, begin)).rejects.toThrow('direct')
    const view = (await phoneAction(env, chain, begin))!
    expect(view.pair.cold).toBe(cold)
    expect(view.pair.request).toMatch(cold ? /^WLF2:P:C:/ : /^WLF2:P:H:/)
    expect(await get(db, 'settings', 'flat-owner.v1')).toBeUndefined()
    const kept = await setting(db, PHONE_PROFILE)
    expect(kept).not.toHaveProperty('managerSeed')
    expect(Object.hasOwn(kept as object, 'device')).toBe(!cold)
    const records = await all<{ key: string }>(db, 'settings')
    const trees = records.filter(r => r.key.startsWith(FLAT_TREE_PREFIX))
    expect(trees).toHaveLength(cold ? 0 : 1)
    for (const r of records.filter(r => r.key === PHONE_PROFILE || trees.includes(r))) {
      expect(r).toHaveProperty('sealed')
      expect(r).not.toHaveProperty('value')
    }
    for (const role of ['ordinary', 'fixture', 'guardian', 'chains'] as const)
      await expect(assertWalletProfile(db, role)).rejects.toThrow('separate profile')
    await expect(phoneAction(env, chain, begin)).rejects.toThrow('already exists')
    const reply = new Uint8Array(9328)
    await expect(phoneAction(env, chain, { kind: 'pair', id: 'old', reply })).rejects.toThrow('review changed')
    await expect(phoneAction(env, chain, { kind: 'pair', id: view.id, reply })).rejects.toThrow()
    expect(await chain.client.getCode({ address: view.pair.owner })).toBeUndefined()
    expect(await chain.client.getCode({ address: view.pair.safe })).toBeUndefined()
    expect((await phoneAction(env, chain, { kind: 'open' }))?.pair.request).toBe(view.pair.request)
    dropKey(db)
    await expect(phoneAction(env, chain, { kind: 'open' })).rejects.toThrow('Unlock')
  }, 45_000)
}

local('installs a cold phone grant only under a deadline the next block can meet, and a renewed reply after one expired', async () => {
  const { proc, url } = await startFlatLocal()
  onTestFinished(() => { proc.kill() })
  const { db } = await freshDb()
  onTestFinished(() => db.close())
  const env = { db, core: directCore() }
  const chain = await connectFlat(url)
  // The phone's manager, as Winterlock Signer would hold it.
  const ops = flatManagerOps(wasm)
  const phone = (op: keyof typeof ops, args: object) => ops[op](args, () => {}) as Uint8Array
  onTestFinished(() => { phone('forget', {}) })
  const manager = phone('openFlatManager', { seed: rand(16), derivation: EVM })
  const material = rand(32)
  const view = (await phoneAction(env, chain, { kind: 'start', setup: Uint8Array.of(0x43, ...manager, ...material) }))!
  const { issuer, safe, owner } = view.pair
  const d6 = manifest.profiles.d6.id as Hex
  function statements(deadline: bigint) {
    return [
      { op: 0, body: encodeAbiParameters(parseAbiParameters('bytes32,bool,uint64'), [d6, true, deadline]) },
      { op: 1, body: encodeAbiParameters(parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
        [PHONE_ROW, zeroHash, 0n, 0n, d6, view.pair.key.material, safe, 0n, 2, 8, deadline]) },
    ].map(({ op, body }) => ({ ctx: issuer, op, body: hexToBytes(body), digest: wasm.flat_operation_digest(issuer, op, hexToBytes(body)) }))
  }
  function reply(deadline: bigint) {
    const [configure, grant] = statements(deadline)
    const digests = [configure.digest, grant.digest]
    // Each signature is recorded before it is made.
    const proofs = [
      phone('flatSignConfigure', { ...configure, records: digests[0] }),
      phone('flatSignGrant', { ...grant, records: concatBytes(digests) }),
    ]
    return concatBytes([...proofs, toBytes(deadline, { size: 8 })])
  }
  const { timestamp } = await chain.client.getBlock()
  const late = reply(timestamp)
  expect(late).toHaveLength(PAIR_REPLY)
  await expect(phoneAction(env, chain, { kind: 'pair', id: view.id, reply: late }))
    .rejects.toThrow('The pairing reply has expired. Scan the same request with the phone again to renew it.')
  expect(await chain.client.getCode({ address: owner })).toBeUndefined()
  // The computer keeps the pairing and shows the same request. The phone renews it.
  expect((await phoneAction(env, chain, { kind: 'open' }))?.pair.request).toBe(view.pair.request)
  // A phone clock ahead of the chain's can renew a reply that is still valid there.
  const earlier = reply(timestamp + 1800n)
  const paired = (await phoneAction(env, chain, { kind: 'pair', id: view.id, reply: reply(timestamp + 3600n) }))!
  expect(paired.wallet).toMatchObject({ safe, owner, nonce: 0n })
  // The grant is installed once. The other reply's valid statements then revert on their own.
  const proofs = [earlier.slice(0, 4660), earlier.slice(4660, 9320)]
  for (const [i, { digest }] of statements(timestamp + 1800n).entries())
    expect(await env.core.call('flatOriginalVerify', { publicKey: manager, digest, proof: proofs[i] })).toBe(true)
  const { adapter, runtime, dependency, dependencyRuntime, parameters, oneTime } = manifest.profiles.d6
  const profile = {
    adapter: getAddress(adapter), runtime: runtime as Hex, dependency: getAddress(dependency),
    dependencyRuntime: dependencyRuntime as Hex, parameters: parameters as Hex, oneTime,
  }
  const signed = (proof: Uint8Array) => ({ deadline: timestamp + 1800n, proof: bytesToHex(proof) })
  // Configure finds the profile already active. The grant's group head has moved.
  const errors = parseAbi(['error Inactive()', 'error InvalidProof()'])
  const { account, client } = chain
  await expect(client.simulateContract({ account, address: owner, abi: [...D6_ABI, ...errors], functionName: 'configure',
    args: [0n, profile, true, signed(proofs[0]), 0n] })).rejects.toThrow('Inactive()')
  await expect(client.simulateContract({ account, address: owner, abi: [...OWNER_ABI, ...errors], functionName: 'edit',
    args: [0n, PHONE_ROW, view.pair.key, signed(proofs[1]), '0x', 0n] })).rejects.toThrow('InvalidProof()')
  expect((await phoneAction(env, chain, { kind: 'open' }))?.wallet).toMatchObject({ safe, owner, nonce: 0n })
}, 45_000)
