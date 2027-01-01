import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Hex, toHex, zeroAddress, zeroHash } from 'viem'
import { expect, it, onTestFinished, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type UseRecord, all, get, openDb, putSetting, remove, setting } from '../src/lib/db'
import { DIRECT, EVM, SAFE } from '../src/lib/derivation'
import { enrollFlatTree } from '../src/lib/flat-d6'
import {
  type FlatTree, connectFlat, flatMessage, flatPayment, holdFlatPayment, readFlat, replaceFlatDevice,
  sendHeldFlatPayment, setupFlat, stored,
} from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import { cancelTx, safeTx } from '../src/lib/safe'
import { FLAT_TREE_PREFIX } from '../src/lib/sealed'
import { unlock } from '../src/lib/vault'
import { directCore, freshDb, randAddress, TEST_PASSWORD, wasm } from './flat-helpers'

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
const localTest = it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')

async function fixture() {
  const { proc, url } = await startFlatLocal()
  onTestFinished(() => { proc.kill() })
  const { db, factory } = await freshDb()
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
  const wallet = await setupFlat(env, manager, local)
  await local.send(wallet.safe, '0x', 500n)
  const to = randAddress()
  const tx = (value: bigint, nonce = 0n) => safeTx({ to, value, nonce })
  const uses = () => all<UseRecord>(db, 'uses')
  return { env, db, factory, local, wallet, manager, tx, uses, to }
}

localTest('checks issuer, Safe, active D6 row and live nonce before committing any leaf', async () => {
  const { env, db, local, wallet, manager, tx, uses } = await fixture()
  const lost = { ...local, send: async (...args: Parameters<typeof local.send>) => {
    await local.send(...args)
    throw new Error('dropped enrollment response')
  } }
  await expect(enrollFlatTree(env, manager, lost, wallet)).rejects.toThrow('dropped enrollment')
  const account = await setupFlat(env, manager, local)
  const tree = account.tree!
  expect(tree.device).toBe(wallet.registration)
  await expect(enrollFlatTree(env, manager, local, account)).rejects.toThrow('Retire')
  const hold = (t: FlatTree, nonce = 0n) => holdFlatPayment(env, local, tx(1n, nonce), undefined, undefined, t)
  await expect(hold(tree, 1n)).rejects.toThrow('nonce changed')
  for (const change of [{ stamp: zeroHash }, { material: zeroHash }, { device: zeroHash }, { start: 5 }])
    await expect(hold({ ...tree, ...change })).rejects.toThrow('registration changed')
  await expect(flatPayment(env, local, tx(1n))).rejects.toThrow('D6')
  await expect(holdFlatPayment(env, { ...local, chain: 31338 }, tx(1n), undefined, undefined, tree)).rejects.toThrow('different local chain')
  const key = FLAT_TREE_PREFIX + tree.material
  const descriptor = (await setting<{ issuerCtx: Hex; derivation: string }>(db, key))!
  expect(await stored(db)).toMatchObject({ managerDerivation: SAFE, deviceDerivation: EVM })
  expect(descriptor.derivation).toBe(EVM)
  await putSetting(db, key, { ...descriptor, derivation: DIRECT })
  await expect(hold(tree)).rejects.toThrow('different derivations')
  await putSetting(db, key, { ...descriptor, issuerCtx: descriptor.issuerCtx.slice(0, -64) + zeroHash.slice(2) })
  await expect(hold(tree)).rejects.toThrow('issuer')
  await putSetting(db, key, descriptor)
  // Change the grant between selection and commit. The inside-lock read must
  // catch this even though the preflight saw the genuine registration.
  const real = local.client.readContract.bind(local.client)
  for (const change of [{ scope: zeroAddress }, { rights: 24 }, { height: 1 }, { start: 1n }, { profile: zeroHash }]) {
    const read = vi.spyOn(local.client, 'readContract')
    let selected = false
    const coreCall = env.core.call.bind(env.core)
    const core = vi.spyOn(env.core, 'call').mockImplementation(async (op, args) => {
      if (op === 'flatTreeUse') selected = true
      return coreCall(op, args)
    })
    read.mockImplementation(async options => {
      const row = await real(options)
      if (selected && options.functionName === 'rowAt' && options.args?.[0] === (1n << 64n) + 1n &&
          row && typeof row === 'object' && 'key' in row)
        return { ...row, key: { ...row.key as object, ...change } }
      return row
    })
    await expect(hold(tree)).rejects.toThrow('no longer active')
    expect(core.mock.calls.some(([op]) => op === 'flatSignTree')).toBe(false)
    read.mockRestore()
    core.mockRestore()
  }
  // D6 is built in: the owner calls its verifier directly and never needs the adapter.
  await local.client.transport.request({ method: 'anvil_setCode', params: [manifest.profiles.d6.dependency, '0x00'] })
  await expect(hold(tree)).rejects.toThrow('no longer active')
  await flatMessage(env, local, toHex(1, { size: 32 }))
  expect(await uses()).toHaveLength(0)
  expect((await replaceFlatDevice(env, manager, local, account)).tree).toBeUndefined()
}, 120_000)

localTest('two tabs share a payment leaf, preserve cancellation and retire missing tree secrets safely', async () => {
  const { env, db, factory, local, wallet, manager, tx, uses, to } = await fixture()
  const { tree, safe } = await enrollFlatTree(env, manager, local, wallet)
  const other = { db: await openDb(factory), core: directCore() }
  onTestFinished(async () => { other.db.close(); await other.core.call('forgetKeys') })
  await unlock(other.db, TEST_PASSWORD)
  const simulate = vi.spyOn(local.client, 'call')
  const attempts = await Promise.allSettled([env, other].map((tab, i) =>
    holdFlatPayment(tab, local, tx(BigInt(i + 1)), undefined, undefined, tree!)))
  expect(attempts.filter(a => a.status === 'fulfilled')).toHaveLength(1)
  expect(attempts.find(a => a.status === 'rejected')?.reason.message).toMatch(/reserved for cancellation/)
  expect(simulate).not.toHaveBeenCalled()
  simulate.mockRestore()
  expect((await uses()).map(r => r.keyIndex)).toEqual([0])
  expect(await get(db, 'settings', 'flat-owner.v1')).not.toHaveProperty('value')
  const held = await readFlat(other, local)
  expect(held.held?.to).toBe(to)
  await flatMessage(env, local, zeroHash)
  expect(await uses()).toHaveLength(1)
  await flatPayment(env, local, cancelTx(safe, 0n), undefined, undefined, tree)
  expect((await uses()).map(r => r.keyIndex)).toEqual([0, 1])
  await expect(sendHeldFlatPayment(other, local, held)).rejects.toThrow('Review')
  expect(await local.client.getBalance({ address: to })).toBe(0n)
  const [use] = await uses()
  await remove(db, 'uses', [use.chain, use.safe, use.root, use.keyIndex])
  await expect(holdFlatPayment(other, local, tx(1n, 1n), undefined, undefined, tree!)).rejects.toThrow('history')
  await remove(db, 'settings', FLAT_TREE_PREFIX + tree!.material)
  await expect(holdFlatPayment(other, local, tx(1n, 1n), undefined, undefined, tree!)).rejects.toThrow('Missing sealed')
  // Only the manager and public device metadata survive. No one-time
  // material or old usage record is imported to authorize recovery.
  const old = await stored(db)
  await putSetting(db, 'flat-owner.v1', { ...old, seed: undefined, keptLeaves: undefined })
  const replacement = await replaceFlatDevice(env, manager, local, held)
  expect(replacement).toMatchObject({ safe, owner: wallet.owner, nonce: 1n })
  expect(replacement.tree).toBeUndefined()
  const fresh = await enrollFlatTree(env, manager, local, replacement)
  expect(fresh.tree?.material).not.toBe(tree!.material)
  await expect(holdFlatPayment(other, local, tx(1n, 1n), undefined, undefined, tree!)).rejects.toThrow('registration')
  await holdFlatPayment(env, local, tx(3n, 1n), undefined, undefined, fresh.tree!)
  const call = vi.spyOn(other.core, 'call')
  await sendHeldFlatPayment(other, local, await readFlat(other, local))
  expect(call.mock.calls.some(([op]) => op === 'flatSignTree')).toBe(false)
  expect(await local.client.getBalance({ address: to })).toBe(3n)
  expect((await readFlat(env, local)).held).toBeUndefined()
}, 120_000)
