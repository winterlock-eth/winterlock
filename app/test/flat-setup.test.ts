import { existsSync, readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Hex, encodeFunctionData, parseAbi, size, zeroAddress, zeroHash } from 'viem'
import { afterEach, expect, it, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { memberOps } from '../src/core/ops'
import { type StatelessRecord, all } from '../src/lib/db'
import { connectFlat, flatMember, readFlat, replaceFlatDevice, setupFlat } from '../src/lib/flat-owner'
import { sponsorFlat } from '../src/lib/flat-relay'
import type { Core } from '../src/lib/keylog'
import { MULTISEND, multiSendData } from '../src/lib/safe'
import { initializer, soloCreation } from '../src/lib/solo'
import { directCore, freshDb, wasm } from './helpers'

const relay = 'http://127.0.0.1:8547'
const abi = parseAbi([
  'function createProxyWithNonce(address,bytes,uint256) returns (address)',
  'function edit(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),bytes,bytes,uint128)',
])
type Request = Parameters<typeof sponsorFlat>[1]

afterEach(() => {
  vi.unstubAllEnvs()
  vi.unstubAllGlobals()
})

it('rejects a response naming another device, chain or Safe and malformed receipts', async () => {
  vi.stubEnv('VITE_FLAT_RELAYER', relay)
  const setup = { chainId: 31337, owner: MULTISEND.address, safe: zeroAddress, manager: zeroHash, device: zeroHash, grant: zeroHash, possession: zeroHash }
  for (const change of [{ device: '0x' }, { owner: zeroAddress }, { safe: MULTISEND.address }, { chainId: 1 }, { txHash: '0x1234' }, { txHash: undefined }]) {
    vi.stubGlobal('fetch', async () => Response.json({ ...setup, txHash: null, ...change }))
    await expect(sponsorFlat(relay, setup)).rejects.toThrow('different setup')
  }
})

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('signs before deployment and recovers a sponsored replacement with no browser RPC writes', async () => {
  const { proc, url, client, account, deployer, factory } = await startFlatLocal()
  const session = memberOps(wasm)
  const member: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const browser = url + '/readonly'
  const reads: string[] = []
  const setups: Request[] = []
  const fetch = globalThis.fetch
  try {
    const file = '../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/MultiSendCallOnly.sol/MultiSendCallOnly.json'
    const runtime = JSON.parse(readFileSync(file, 'utf8')).deployedBytecode.object
    await client.transport.request({ method: 'anvil_setCode', params: [MULTISEND.address, runtime] })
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
      expect(Object.keys(setup).sort()).toEqual(['chainId', 'device', 'grant', 'manager', 'owner', 'possession', 'safe'])
      const { owner, safe, manager, device, grant, possession, chainId } = setup
      expect([size(manager), size(device), size(grant), size(possession)]).toEqual([32, 32, 4660, 4660])
      const result = { owner, safe, device, chainId }
      // A claim of earlier inclusion is never sufficient on its own.
      if (setups.length === 1) return Response.json({ ...result, txHash: null })
      const key = [manifest.profiles.leanSphincsF.id as Hex, device, safe, 0n, 0, 24] as const
      const edit = encodeFunctionData({ abi, functionName: 'edit', args: [0n, 1n << 64n, key, grant, possession, 0n] })
      const calls = []
      if (setups.length === 2) {
        expect(setup).toEqual(setups[0])
        const creation = soloCreation(owner)
        calls.push({ to: deployer, data: flatMember(manager).data, value: 0n })
        calls.push({ to: factory, value: 0n, data: encodeFunctionData({
          abi, functionName: 'createProxyWithNonce', args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
        }) })
      }
      calls.push({ to: owner, data: edit, value: 0n })
      const txHash = await client.sendTransaction({ chain: null, account, to: MULTISEND.address, data: multiSendData(calls) })
      expect((await client.waitForTransactionReceipt({ hash: txHash })).status).toBe('success')
      if (setups.length === 3) throw new Error('lost response')
      return Response.json({ ...result, txHash })
    })
    const local = await connectFlat(browser)
    expect(local.account).toBe(zeroAddress)
    await expect(local.send(zeroAddress, '0x')).rejects.toThrow('disabled')
    await expect(setupFlat(env, member, local)).rejects.toThrow()
    const before = await setupFlat(env, member, local)
    expect(before.safe).toBe(setups[0].safe)
    expect(before.registration).not.toBe(zeroHash)
    expect((await all<StatelessRecord>(db, 'stateless')).length).toBe(2)
    expect(await setupFlat(env, member, local)).toEqual(before)
    await expect(replaceFlatDevice(env, member, local, before)).rejects.toThrow('lost response')
    await expect(readFlat(env, local)).rejects.toThrow('finish device replacement')
    const after = await setupFlat(env, member, local)
    expect(after.registration).not.toBe(before.registration)
    expect(after.safe).toBe(before.safe)
    expect(setups).toHaveLength(3)
    expect((await all<StatelessRecord>(db, 'stateless')).length).toBe(4)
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
