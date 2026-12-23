import { existsSync } from 'node:fs'
import { type Hex, parseEther, zeroHash } from 'viem'
import { expect, it, onTestFinished, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type UseRecord, all, get, setting } from '../src/lib/db'
import { enrollFlatTree } from '../src/lib/flat-d6'
import {
  cancelPendingFlat, connectFlat, flatPayment, holdFlatPayment, lastFlatOutcome, readFlat, readPendingFlat,
  resolveFlatPayment, resumeFlatPayment, retirePendingFlat, setupFlat, stored,
} from '../src/lib/flat-owner'
import { readFlatActivity } from '../src/lib/flat-home'
import type { Core } from '../src/lib/keylog'
import { cancelTx, execCalldata, fromService, safeTx } from '../src/lib/safe'
import { lock, unlock } from '../src/lib/vault'
import { directCore, freshDb, randAddress, TEST_PASSWORD, wasm } from './flat-helpers'

const localTest = it.skipIf(!existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') && process.env.FLAT_OWNER_TESTS !== '1')
async function fixture() {
  const { proc, url } = await startFlatLocal()
  onTestFinished(() => { proc.kill() })
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  onTestFinished(async () => {
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    vi.restoreAllMocks()
  })
  const local = await connectFlat(url)
  const { safe } = await setupFlat(env, manager, local)
  await local.send(safe, '0x', parseEther('1'))
  const wallet = await readFlat(env, local)
  const to = randAddress()
  const tx = (nonce = 0n) => safeTx({ to, nonce, value: 100n })
  const refused = { ...local, send: async () => { throw new Error('permanently refused') } }
  const pending = () => readPendingFlat(env, local)
  const check = (hash: Hex) => resolveFlatPayment(env, local, hash)
  const latest = () => lastFlatOutcome(db, local.chain, safe)
  return { db, env, local, refused, wallet, manager, safe, to, tx, pending, check, latest }
}

localTest('a refused approval stays sealed until a verified retirement, including an interrupted replacement', async () => {
  const { db, env, local, refused, wallet, manager, safe, tx, pending, check, latest } = await fixture()
  const tree = (await enrollFlatTree(env, manager, local, wallet)).tree!
  const send = () => flatPayment(env, refused, tx(), undefined, undefined, tree)
  await expect(send()).rejects.toThrow('permanently refused')
  const { hash } = (await pending())!
  await expect(check(hash)).rejects.toThrow('still open')
  await expect(check(zeroHash)).rejects.toThrow('Review')
  await expect(send()).rejects.toThrow('pending payment')
  await expect(retirePendingFlat(env, manager, local, wallet, zeroHash)).rejects.toThrow('receipt')
  const lost = { ...local, send: async (...args: Parameters<typeof local.send>) => {
    await local.send(...args)
    throw new Error('lost retirement receipt')
  } }
  await expect(retirePendingFlat(env, manager, lost, wallet, hash)).rejects.toThrow('lost retirement')
  await lock(db)
  await unlock(db, TEST_PASSWORD)
  const replacement = await setupFlat(env, manager, local)
  expect(replacement.registration).not.toBe(wallet.registration)
  const simulate = vi.spyOn(local.client, 'call')
  await expect(resumeFlatPayment(env, local)).rejects.toThrow('registration changed')
  expect(simulate).not.toHaveBeenCalled()
  const outcome = await check(hash)
  expect(outcome).toMatchObject({ status: 'retired', hash, safe, nonce: '0' })
  expect(await pending()).toBeUndefined()
  expect(await latest()).toEqual(outcome)
  const key = 'flat-outcome.v1:' + local.chain + ':' + safe + ':' + hash + ':' + wallet.registration
  expect(await get(db, 'settings', key)).not.toHaveProperty('value')
  expect(await setting(db, key)).toMatchObject({ saved: { hash, treeStamp: tree.stamp }, summary: outcome })
  // Activity lists it, though it never ran: when it was signed, with no transaction of its own (#382)
  const listed = async () => (await readFlatActivity(db, local, safe)).entries.filter(e => e.id === hash)
  const { saved } = (await setting<{ saved: { block: string; signed?: string } }>(db, key))!
  const signedAt = Number((await local.client.getBlock({ blockNumber: BigInt(saved.signed ?? saved.block) })).timestamp) * 1000
  expect(await listed()).toEqual([{ id: hash, kind: 'sent', amount: { value: 100n, decimals: 18, symbol: 'ETH', token: null }, party: tx().to, at: signedAt, hash: null, explorer: null, ok: false, never: { instead: null } }])
  await flatPayment(env, local, tx())
  // the same payment signed again has the same hash: listed once, as it ran
  expect(await listed()).toMatchObject([{ ok: true }])
  expect((await listed())[0]).not.toHaveProperty('never')
}, 120_000)

localTest('a pending D6 cancellation retains both approvals and determines which won after 1,024 blocks', async () => {
  const { db, env, local, wallet, manager, to, tx, pending, check, latest } = await fixture()
  const tree = (await enrollFlatTree(env, manager, local, wallet)).tree!
  const requests: Parameters<typeof local.send>[] = []
  const lost = { ...local, send: async (...args: Parameters<typeof local.send>) => {
    requests.push(args)
    throw new Error('no reply')
  } }
  await expect(flatPayment(env, lost, tx(), undefined, undefined, tree)).rejects.toThrow('no reply')
  const original = (await pending())!
  await expect(cancelPendingFlat(env, lost, zeroHash, undefined, undefined, tree)).rejects.toThrow('Review')
  await expect(cancelPendingFlat(env, lost, original.hash, undefined, undefined, tree)).rejects.toThrow('no reply')
  const cancel = (await pending())!
  expect(cancel.original?.hash).toBe(original.hash)
  await expect(cancelPendingFlat(env, lost, cancel.hash, undefined, undefined, tree)).rejects.toThrow('Review')
  await expect(resumeFlatPayment(env, lost, undefined, original.hash)).rejects.toThrow('matching')
  expect((await all<UseRecord>(db, 'uses')).map(r => r.keyIndex)).toEqual([0, 1])
  await local.send(...requests[0])
  await local.client.transport.request({ method: 'anvil_mine', params: ['0x450'] })
  await lock(db)
  await unlock(db, TEST_PASSWORD)
  await expect(resumeFlatPayment(env, lost)).rejects.toThrow('Another outcome')
  expect(requests).toHaveLength(2)
  const logs = vi.spyOn(local.client, 'getLogs').mockResolvedValueOnce([])
  await expect(check(cancel.hash)).rejects.toThrow('unique direct')
  expect((await pending())?.hash).toBe(cancel.hash)
  logs.mockRestore()
  expect(await check(cancel.hash)).toMatchObject({ status: 'paid', hash: original.hash, winner: original.hash })
  expect(await local.client.getBalance({ address: to })).toBe(100n)
  expect(await pending()).toBeUndefined()
  await expect(flatPayment(env, lost, tx(1n), undefined, undefined, tree)).rejects.toThrow('no reply')
  const next = (await pending())!
  await cancelPendingFlat(env, local, next.hash, undefined, undefined, tree)
  expect(await latest()).toMatchObject({ status: 'cancelled', hash: next.hash })
  expect(await local.client.getBalance({ address: to })).toBe(100n)
  expect((await all<UseRecord>(db, 'uses')).map(r => r.keyIndex)).toEqual([0, 1, 2, 3])
}, 120_000)

localTest('distinguishes a different nonce consumer and recovers after simulation disclosed bytes', async () => {
  const { db, env, local, refused, wallet, manager, safe, tx, pending, check } = await fixture()
  const tree = (await enrollFlatTree(env, manager, local, wallet)).tree!
  await holdFlatPayment(env, local, tx(), undefined, undefined, tree)
  const held = (await stored(env.db)).tree!.held!
  await expect(flatPayment(env, refused, cancelTx(safe, 0n), undefined, undefined, tree)).rejects.toThrow('refused')
  const cancel = (await pending())!
  await local.send(safe, execCalldata(fromService(held.safeTx), held.signatures))
  const superseded = await check(cancel.hash)
  expect(superseded).toMatchObject({ status: 'superseded', winner: held.hash })
  // Activity lists it as never run, with the transaction that ran in its place, and not that one's fee as its own (#382)
  const listed = (await readFlatActivity(db, local, safe)).entries.find(e => e.id === cancel.hash)
  expect(listed).toMatchObject({ kind: 'other', change: 'rejection', hash: null, ok: false, never: { instead: superseded.transaction } })
  expect(listed).not.toHaveProperty('moved')
  const simulate = vi.spyOn(local.client, 'call').mockImplementationOnce(async ({ data }) => {
    expect(await pending()).toBeDefined()
    await local.send(safe, data!)
    throw new Error('lost simulation')
  })
  await expect(flatPayment(env, local, tx(1n), undefined, undefined, tree)).rejects.toThrow('lost simulation')
  simulate.mockRestore()
  expect(await check((await pending())!.hash)).toMatchObject({ status: 'paid' })
}, 120_000)

localTest('checking retirement before reopening also completes the interrupted replacement', async () => {
  const { db, env, local, refused, wallet, manager, tx, pending, check } = await fixture()
  await expect(flatPayment(env, refused, tx())).rejects.toThrow('refused')
  const { hash } = (await pending())!
  const lost = { ...local, send: async (...args: Parameters<typeof local.send>) => {
    await local.send(...args)
    throw new Error('lost receipt')
  } }
  await expect(retirePendingFlat(env, manager, lost, wallet, hash)).rejects.toThrow('lost receipt')
  expect(await check(hash)).toMatchObject({ status: 'retired' })
  expect(await pending()).toBeUndefined()
  await lock(db)
  await unlock(db, TEST_PASSWORD)
  const next = await setupFlat(env, manager, local)
  expect(next.registration).not.toBe(wallet.registration)
  await flatPayment(env, local, tx())
}, 120_000)
