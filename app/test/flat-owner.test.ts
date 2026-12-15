import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Hex, getAddress, keccak256, parseAbi, toHex, zeroHash } from 'viem'
import { expect, it } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { flatMember } from '../src/lib/flat-address'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all, get } from '../src/lib/db'
import { OWNER_ABI, connectFlat, flatMessage, flatPayment, readFlat, replaceFlatDevice, setupFlat } from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import { MULTISEND, batchCalls, multiSendData, safeTx } from '../src/lib/safe'
import { lock, unlock } from '../src/lib/vault'
import { directCore, freshDb, TEST_PASSWORD, wasm } from './flat-helpers'

it('predicts the frozen CREATE2 member fixture and refuses invalid keys', () => {
  const { material, address } = manifest.member.example
  const result = flatMember(material as Hex)
  expect(result.owner).toBe(address)
  expect(result.data).toBe(manifest.member.salt + manifest.member.initCodePrefix.slice(2) + material.slice(2))
  expect(() => flatMember('0x01')).toThrow()
  expect(() => flatMember(zeroHash)).toThrow()
})

it('only connects the test sponsor to loopback', async () => {
  await expect(connectFlat('https://example.com')).rejects.toThrow('local Anvil')
})

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('installs a scoped key, signs an ERC-1271 message and executes a Safe payment on Anvil', async () => {
  const { proc, url } = await startFlatLocal()
  const session = flatManagerOps(wasm)
  expect(() => session.flatSignRetire({ op: 1 }, () => {})).toThrow('retirement request')
  const member: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  try {
    const local = await connectFlat(url)
    const { client } = local
    const state = await setupFlat(env, member, local)
    expect(state.nonce).toBe(0n)
    expect(state.registration).not.toBe(zeroHash)
    const raw = await get<Record<string, unknown>>(db, 'settings', 'flat-owner.v1')
    expect(raw?.sealed).toBeDefined()
    expect(raw?.value).toBeUndefined()
    expect((await all<StatelessRecord>(db, 'stateless')).map(r => r.kind)).toEqual(['flat-grant', 'flat-possession'])
    expect(await setupFlat(env, member, local)).toEqual(state)
    await lock(db)
    await expect(readFlat(env, local)).rejects.toThrow(/locked/)
    await unlock(db, TEST_PASSWORD)
    expect(await readFlat(env, local)).toEqual(state)
    await member.call('forget')
    await env.core.call('forgetKeys')
    const message = keccak256(toHex('Flat owner'))
    const sig = await flatMessage(env, local, message)
    expect(sig).toMatch(/^0x/)
    expect(await flatMessage(env, local, message)).toEqual(sig)
    const to = getAddress('0x0000000000000000000000000000000000005678')
    await local.send(state.safe, '0x', 55n)
    const tx = safeTx({ to, nonce: 0n, value: 42n })
    const before = await client.getBalance({ address: to })
    const receipt = await flatPayment(env, local, tx)
    expect(receipt.status).toBe('success')
    expect(await client.getBalance({ address: to })).toBe(before + 42n)
    await expect(flatPayment(env, local, { ...tx, nonce: 1n, value: 1n, operation: 1 })).rejects.toThrow(/direct local/)
    await expect(flatPayment(env, local, { ...tx, nonce: 1n })).rejects.toThrow(/Insufficient/)
    expect(await readFlat(env, local)).toEqual({ ...state, nonce: 1n, balance: 13n })
    await expect(flatPayment(env, local, tx)).rejects.toThrow(/nonce changed/)
    expect((await all<StatelessRecord>(db, 'stateless')).map(r => r.kind)).toEqual(['flat-grant', 'flat-possession', 'message', 'flat-payment'])
    const beforeSwap = await readFlat(env, local)
    const head = () => client.readContract({ address: state.owner, abi: OWNER_ABI, functionName: 'head', args: [1n] })
    const group = await head()
    expect(group).toMatchObject({ epoch: 0n, writes: 1n })
    const lostReceipt = { ...local, send: async (...args: Parameters<typeof local.send>) => {
      const [to, data] = args
      expect(to).toBe(MULTISEND.address)
      const calls = batchCalls(safeTx({ to, data, operation: 1, nonce: 0n }))!
      expect(calls.map(c => c.to)).toEqual([state.owner, state.owner])
      // A broken replacement call must roll the entire retirement back.
      await expect(local.send(to, multiSendData([calls[0], calls[0]]))).rejects.toThrow()
      expect(await head()).toEqual(group)
      await local.send(...args)
      throw new Error('lost receipt')
    } }
    await expect(replaceFlatDevice(env, member, lostReceipt, beforeSwap)).rejects.toThrow('lost receipt')
    await expect(flatMessage(env, local, message)).rejects.toThrow('finish device replacement')
    await lock(db)
    await unlock(db, TEST_PASSWORD)
    const after = await setupFlat(env, member, local)
    expect(after.registration).not.toBe(beforeSwap.registration)
    expect(await head()).toMatchObject({ epoch: 1n, writes: 1n })
    expect((await all<StatelessRecord>(db, 'stateless')).slice(-3).map(r => r.kind))
      .toEqual(['flat-retire', 'flat-grant', 'flat-possession'])
    expect(after).toEqual({ ...beforeSwap, registration: after.registration })
    await expect(replaceFlatDevice(env, member, local, beforeSwap)).rejects.toThrow('registration changed')
    const check = () => client.readContract({
      address: state.safe, abi: parseAbi(['function isValidSignature(bytes32,bytes) view returns (bytes4)']),
      functionName: 'isValidSignature', args: [message, sig],
    })
    await expect(check()).rejects.toThrow(/GS024|revert/i)
    expect(await flatMessage(env, local, message)).not.toBe(sig)
    await flatPayment(env, local, { ...tx, nonce: 1n, value: 1n })
    expect(await readFlat(env, local)).toEqual({ ...after, nonce: 2n, balance: 12n })
    await client.transport.request({ method: 'anvil_setCode', params: [state.owner, '0x00'] })
    await expect(flatMessage(env, local, message)).rejects.toThrow(/Unexpected flat contract code/)
  } finally {
    await member.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    proc.kill()
  }
}, 120_000)
