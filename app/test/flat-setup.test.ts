import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Hex, concatHex, encodeFunctionData, keccak256, parseAbi, size, toHex, zeroAddress, zeroHash } from 'viem'
import { afterEach, expect, it, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { flatMember } from '../src/lib/flat-address'
import { EMPTY_HEAD, flatBootstrap } from '../src/lib/flat-bootstrap'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all, putSetting } from '../src/lib/db'
import { LEAN160_ID, LEAN160_PROFILE, LEAN160_PROOF_BYTES } from '../src/lib/flat-lean160'
import { DEVICE, confirmEnrollment, connectFlat, prepareEnrollment, readFlat, replaceFlatDevice, setupFlat, stored } from '../src/lib/flat-owner'
import { sponsorFlat } from '../src/lib/flat-relay'
import type { Core } from '../src/lib/keylog'
import { MULTISEND, multiSendData } from '../src/lib/safe'
import { initializer, soloCreation } from '../src/lib/solo'
import { directCore, freshDb, wasm } from './flat-helpers'

const relay = 'http://127.0.0.1:8547'
const abi = parseAbi([
  'struct Signed { uint64 deadline; bytes proof; }',
  'function createProxyWithNonce(address,bytes,uint256) returns (address)',
  'function retireGroup(uint128,uint64,Signed,uint128)',
  'function historyRoot(uint128) view returns (bytes32)',
  'function edit(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),Signed,bytes,uint128)',
  'struct Profile { address adapter; bytes32 runtime; address dependency; bytes32 dependencyRuntime; bytes32 parameters; bool oneTime; }',
  'function configure(uint128,Profile,bool,Signed,uint128)',
])
// Each scenario once with a leanSPHINCS-f payment key and once with a leanSPHINCS:160-v1 one,
// whose profile the member's manager allows in the first setup.
const TYPES = [['leanSphincsF', manifest.profiles.leanSphincsF.id as Hex, 4_660], ['leanSphincs160', LEAN160_ID, LEAN160_PROOF_BYTES]] as const
type Request = Parameters<typeof sponsorFlat>[1]

afterEach(() => {
  vi.unstubAllEnvs()
  vi.unstubAllGlobals()
})

it('rejects a response naming another device, chain or Safe and malformed receipts', async () => {
  vi.stubEnv('VITE_FLAT_RELAYER', relay)
  const setup = { chainId: 31337, owner: MULTISEND.address, safe: zeroAddress, manager: zeroHash, device: zeroHash, deadline: '1', grant: zeroHash, possession: zeroHash }
  for (const change of [{ device: '0x' }, { owner: zeroAddress }, { safe: MULTISEND.address }, { chainId: 1 }, { txHash: '0x1234' }, { txHash: undefined }]) {
    vi.stubGlobal('fetch', async () => Response.json({ ...setup, txHash: null, ...change }))
    await expect(sponsorFlat(relay, setup)).rejects.toThrow('different setup')
  }
})

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1').each(TYPES)('signs before deployment and recovers a sponsored replacement with no browser RPC writes (%s)', async (type, profile, proofBytes) => {
  const lean = type === 'leanSphincs160'
  // The manager's one statement more: the configure that allows the key's profile. A key signs
  // again without a new record only what it recorded last, so the first setup's second attempt
  // records the manager's two statements again.
  const extra = lean ? 3 : 0
  const { proc, url, client, account, deployer, factory } = await startFlatLocal()
  const session = flatManagerOps(wasm)
  const member: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const browser = url + '/readonly'
  const reads: string[] = []
  const setups: Request[] = []
  const fetch = globalThis.fetch
  try {
    vi.stubEnv('VITE_FLAT_RELAYER', relay)
    vi.stubGlobal('fetch', async (input: string, init: RequestInit) => {
      if (String(input) === browser) {
        reads.push(JSON.parse(String(init.body)).method)
        return fetch(url, init)
      }
      if (String(input) !== relay + '/flat/setup') return fetch(input, init)
      expect(init.redirect).toBe('error')
      const setup: Request = JSON.parse(String(init.body))
      setups.push(setup)
      const fields = ['chainId', 'deadline', 'device', 'grant', 'manager', 'owner', 'possession', 'safe']
      if (setups.length === 3 || setups.length === 4) fields.push('retire')
      if (setups.length === 5) fields.push('resumeRetired')
      // The key's type, and the manager's proof for allowing it while the member doesn't yet.
      if (lean) fields.push('keyType')
      if (lean && setups.length <= 2) fields.push('allow')
      expect(Object.keys(setup).sort()).toEqual(fields.sort())
      const { owner, safe, manager, device, grant, possession, chainId, retire, allow } = setup
      expect(setup.keyType).toBe(lean ? 4 : undefined)
      expect([size(manager), size(device), size(grant), size(possession)]).toEqual([32, 32, 4660, proofBytes])
      // One deadline for every proof: the latest block's timestamp plus one hour.
      const deadline = BigInt(setup.deadline)
      expect(deadline).toBe((await client.getBlock()).timestamp + 3600n)
      const result = { owner, safe, device, chainId }
      // A claim of earlier inclusion is never sufficient on its own.
      if (setups.length === 1) return Response.json({ ...result, txHash: null })
      const key = [profile, device, safe, 0n, 0, 24] as const
      const edit = encodeFunctionData({ abi, functionName: 'edit', args: [0n, 1n << 64n, key, { deadline, proof: grant }, possession, 0n] })
      const calls = []
      if (setups.length === 2) {
        expect(setup).toEqual(setups[0])
        const creation = soloCreation(owner)
        calls.push({ to: deployer, data: flatMember(manager).data, value: 0n })
        calls.push({ to: factory, value: 0n, data: encodeFunctionData({
          abi, functionName: 'createProxyWithNonce', args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
        }) })
      }
      if (retire) {
        expect(size(retire)).toBe(4660)
        calls.push({ to: owner, value: 0n, data: encodeFunctionData({
          abi, functionName: 'retireGroup', args: [0n, 1n, { deadline, proof: retire }, 0n],
        }) })
      }
      if (allow) {
        expect(size(allow)).toBe(4660)
        calls.push({ to: owner, value: 0n, data: encodeFunctionData({
          abi, functionName: 'configure', args: [0n, LEAN160_PROFILE, true, { deadline, proof: allow }, 0n],
        }) })
      }
      // A third party could submit just the first signed operation.
      if (setups.length !== 4) calls.push({ to: owner, data: edit, value: 0n })
      const txHash = await client.sendTransaction({ chain: null, account, to: MULTISEND.address, data: multiSendData(calls) })
      expect((await client.waitForTransactionReceipt({ hash: txHash })).status).toBe('success')
      if (setups.length === 3) throw new Error('lost response')
      if (setups.length === 4) throw new Error('only the retirement landed')
      return Response.json({ ...result, txHash })
    })
    const local = await connectFlat(browser)
    expect(local.account).toBe(zeroAddress)
    await expect(local.send(zeroAddress, '0x')).rejects.toThrow('disabled')
    await expect(setupFlat(env, member, local, undefined, type)).rejects.toThrow()
    const before = await setupFlat(env, member, local, undefined, type)
    expect(before.safe).toBe(setups[0].safe)
    expect(before.registration).not.toBe(zeroHash)
    expect((await all<StatelessRecord>(db, 'stateless')).length).toBe(2 + extra)
    expect(await setupFlat(env, member, local)).toEqual(before)
    await expect(replaceFlatDevice(env, member, local, before)).rejects.toThrow('lost response')
    await expect(readFlat(env, local)).rejects.toThrow('finish device replacement')
    const after = await setupFlat(env, member, local)
    expect(after.registration).not.toBe(before.registration)
    expect(after.safe).toBe(before.safe)
    expect(setups).toHaveLength(3)
    expect((await all<StatelessRecord>(db, 'stateless')).length).toBe(5 + extra)
    await expect(replaceFlatDevice(env, member, local, after)).rejects.toThrow('only the retirement landed')
    await expect(readFlat(env, local)).rejects.toThrow('finish device replacement')
    // An empty row in a retired group cannot start a second setup. A
    // mismatched journal cannot enroll a different key into this epoch.
    const orphan = await freshDb()
    try {
      const keys = await stored(db)
      await putSetting(orphan.db, 'flat-owner.v1', { ...keys, pending: undefined })
      await expect(setupFlat({ ...env, db: orphan.db }, member, local)).rejects.toThrow('Refusing to restore')
      await putSetting(orphan.db, 'flat-owner.v1', { ...keys, pending: { ...keys.pending, expected: zeroHash } })
      await expect(setupFlat({ ...env, db: orphan.db }, member, local)).rejects.toThrow('group changed')
      expect(await all(orphan.db, 'stateless')).toHaveLength(0)
    } finally { orphan.db.close() }
    const recovered = await setupFlat(env, member, local)
    expect(recovered.registration).not.toBe(after.registration)
    expect(recovered.safe).toBe(after.safe)
    expect(setups).toHaveLength(5)
    // The resumed grant names a deadline from the block that retired the group,
    // so it signs the same edit again under a later deadline.
    const { retire: _retire, deadline, grant, possession, ...replacement } = setups[3]
    expect(setups[4]).toMatchObject({ ...replacement, resumeRetired: true })
    expect(BigInt(setups[4].deadline)).toBeGreaterThan(BigInt(deadline))
    expect([setups[4].grant, setups[4].possession]).not.toContain(grant)
    expect([setups[4].grant, setups[4].possession]).not.toContain(possession)
    expect((await all<StatelessRecord>(db, 'stateless')).length).toBe(10 + extra)
    expect(reads).toContain('eth_call')
    expect(reads).not.toContain('eth_accounts')
    expect(reads).not.toContain('eth_sendTransaction')
  } finally {
    await member.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    proc.kill()
  }
}, 120_000)

it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1').each(TYPES)('binds creation to the reviewed local chain, addresses and sealed device across an interrupted enrollment (%s)', async (type, keyProfile) => {
  const lean = type === 'leanSphincs160'
  const { proc, url, client } = await startFlatLocal()
  const session = flatManagerOps(wasm)
  const member: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  try {
    const local = await connectFlat(url)
    const review = await prepareEnrollment(env, member, local, undefined, type)
    expect(await prepareEnrollment(env, member, local)).toEqual(review)
    await expect(setupFlat(env, member, local)).rejects.toThrow('Confirm')
    await expect(readFlat(env, local)).rejects.toThrow('Confirm')
    for (const change of [{ chain: 1 }, { safe: zeroAddress }, { owner: zeroAddress }, { device: zeroHash }]) {
      await expect(confirmEnrollment(env, member, local, { ...review, ...change })).rejects.toThrow('reviewed')
    }
    expect(await client.getCode({ address: review.owner })).toBeUndefined()
    expect(await client.getCode({ address: review.safe })).toBeUndefined()
    expect(await all(db, 'stateless')).toEqual([])
    // Predict the registration without knowing the future grant block.
    const profile = manifest.profiles.leanSphincsF.id as Hex
    const bootstrap = flatBootstrap(review.chain, review.owner, profile, (await stored(db)).manager)
    const predicted = bootstrap.grantStamp(DEVICE, EMPTY_HEAD, {
      profile: keyProfile, material: review.device!, scope: review.safe, start: 0n, height: 0, rights: 24,
    })
    // The grant goes to the owner alone, or after the configure in one batch.
    const registers = lean ? MULTISEND.address : review.owner
    const interrupted = {
      ...local,
      send: async (...args: Parameters<typeof local.send>) => {
        const receipt = await local.send(...args)
        if (args[0] === registers) throw new Error('registration response lost')
        return receipt
      },
    }
    await expect(confirmEnrollment(env, member, interrupted, review)).rejects.toThrow('response lost')
    const after = await client.getBlockNumber({ cacheTime: 0 })
    await expect(readFlat(env, local)).rejects.toThrow('Confirm')
    expect(await prepareEnrollment(env, member, local)).toEqual(review)
    const active = await confirmEnrollment(env, member, local, review)
    expect(active.safe).toBe(review.safe)
    expect(active.owner).toBe(review.owner)
    expect(active.registration).toBe(predicted)
    // The history root dates the grant by its block's timestamp. It binds
    // that time even though the wallet lost the response.
    const history = (row: bigint) => client.readContract({ address: review.owner, abi, functionName: 'historyRoot', args: [row] })
    const { timestamp } = await client.getBlock({ blockNumber: after })
    expect(await history(DEVICE)).toBe(keccak256(concatHex([
      keccak256(toHex('Winterlock.history.v3')), await history(0n), predicted, toHex(timestamp, { size: 32 }),
    ])))
    expect(await readFlat(env, local)).toEqual(active)
    await expect(confirmEnrollment(env, member, local, review)).rejects.toThrow('reviewed')
    await expect(prepareEnrollment(env, member, local)).rejects.toThrow('new enrollment')
    expect(await client.getBlockNumber({ cacheTime: 0 })).toBe(after)
    expect(await all(db, 'stateless')).toHaveLength(lean ? 3 : 2)
  } finally {
    await member.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    proc.kill()
  }
}, 120_000)
