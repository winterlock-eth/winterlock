import { encodeAbiParameters, hexToBytes, parseAbiParameters, toHex } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { flatManagerOps } from '../src/core/ops'
import { get, openDb, putSetting, remove, setting, usesOf, wipe, writeStrict } from '../src/lib/db'
import { createFlatTree, signFlatTree as reserveAndSign } from '../src/lib/flat-tree'
import { encodeForCore, safeTx } from '../src/lib/safe'
import { FLAT_TREE_PREFIX } from '../src/lib/sealed'
import { changePassword, lock, unlock } from '../src/lib/vault'
import { TEST_PASSWORD, directCore, freshDb, rand, randAddress, wasm } from './flat-helpers'

// These unit tests isolate the two-leaf reservation primitive. The wallet
// policy and live contract checks run in flat-d6.test.ts.
const signFlatTree = (env: Parameters<typeof reserveAndSign>[0], tree: Parameters<typeof reserveAndSign>[1],
  tx: Parameters<typeof reserveAndSign>[2]) => reserveAndSign(env, tree, tx, async () => {})
const chain = 31337
async function setup() {
  const { db, factory } = await freshDb()
  const core = directCore()
  await putSetting(db, 'flat-owner.v1', { seed: toHex(rand(32)), publicKey: toHex(rand(32)), chain })
  const safe = randAddress(), owner = randAddress(), to = randAddress(), plan = toHex(rand(32))
  const context = (row: bigint, network = chain) => hexToBytes(encodeAbiParameters(
    parseAbiParameters('uint64,address,bytes32,uint128,bytes32'), [BigInt(network), owner, plan, row, toHex(rand(32))]))
  const row = (1n << 64n) + 1n
  const placement = { safe, issuerCtx: context(row - 1n), row, start: 5, height: 2 }
  const tree = { ...await createFlatTree({ db, core }, placement), ctx: context(row) }
  const uses = (d = db) => usesOf(d, chain, safe, tree.root)
  const tx = (value: bigint, nonce = 6n) => safeTx({ to, value, nonce })
  return { db, factory, core, tree, placement, tx, uses, context }
}

describe('flat D6 reservations with the WASM worker operations and IndexedDB', () => {
  it('seals a fresh tree and strictly commits the typed approval before signing', async () => {
    const env = await setup()
    const { db, tree, tx, uses, placement } = env
    const raw = await get(db, 'settings', FLAT_TREE_PREFIX + tree.material)
    expect(raw).toEqual({ key: FLAT_TREE_PREFIX + tree.material, sealed: expect.any(Object) })
    expect((await createFlatTree(env, placement)).material).not.toBe(tree.material)
    const spy = vi.spyOn(db, 'transaction')
    const first = await signFlatTree(env, tree, tx(1n))
    expect(spy).toHaveBeenCalledWith(['settings', 'uses'], 'readwrite', { durability: 'strict' })
    spy.mockRestore()
    expect(first).toMatchObject({ already: false, keyIndex: 2, slot: 0 })
    expect((await uses())[0].hash).not.toBe(toHex(wasm.safe_tx_hash(BigInt(chain), hexToBytes(tree.safe), encodeForCore(tx(1n)))))
    await signFlatTree(env, tree, tx(1n, 5n))
    const retry = await signFlatTree(env, tree, tx(1n))
    expect(retry.already).toBe(true)
    expect(toHex(retry.data)).toBe(toHex(first.data))
    expect((await uses()).map(r => r.keyIndex)).toEqual([0, 2])
  })

  it('serializes competing tabs, permits exact retries on reopen, refuses a third spend', async () => {
    const env = await setup()
    const { db, tree, tx, factory, uses } = env
    const second = await openDb(factory)
    await unlock(second, TEST_PASSWORD)
    const [a, b] = await Promise.all([db, second].map((d, i) => signFlatTree({ ...env, db: d }, tree, tx(BigInt(i)))))
    expect(new Set([a.slot, b.slot])).toEqual(new Set([0, 1]))
    db.close()
    second.close()
    const reopened = await openDb(factory)
    const fresh = { db: reopened, core: directCore() }
    await expect(signFlatTree(fresh, tree, tx(0n))).rejects.toThrow(/Unlock/)
    await unlock(reopened, TEST_PASSWORD)
    for (const [i, signed] of [a, b].entries()) {
      const retry = await signFlatTree(fresh, tree, tx(BigInt(i)))
      expect(retry.already).toBe(true)
      expect(toHex(retry.data)).toBe(toHex(signed.data))
    }
    await expect(signFlatTree(fresh, tree, tx(2n))).rejects.toThrow(/both leaves already used/)
    expect(await uses(reopened)).toHaveLength(2)
  })

  it('an aborted reservation commits neither the leaf nor its new log hash and releases no signature', async () => {
    const env = await setup()
    const { db, tree, core, tx, uses } = env
    const key = FLAT_TREE_PREFIX + tree.material
    const before = await get(db, 'settings', key)
    const transaction = db.transaction.bind(db)
    const spy = vi.spyOn(db, 'transaction').mockImplementation((stores, mode, options) => {
      const t = transaction(stores, mode, options)
      if (mode === 'readwrite' && Array.isArray(stores) && stores.includes('uses'))
        queueMicrotask(() => t.abort())
      return t
    })
    const call = vi.spyOn(core, 'call')
    await expect(signFlatTree(env, tree, tx(1n))).rejects.toThrow()
    spy.mockRestore()
    expect(call.mock.calls.map(([op]) => op)).toEqual(['flatTreeUse'])
    expect(await uses()).toHaveLength(0)
    expect(await get(db, 'settings', key)).toEqual(before)
    expect((await signFlatTree(env, tree, tx(2n))).slot).toBe(0)
  })

  it('a crash after reservation cannot free the leaf, WASM refuses a missing readback', async () => {
    const env = await setup()
    const { tree, tx, core, uses } = env
    const call = core.call.bind(core)
    const spy = vi.spyOn(core, 'call').mockImplementation(async (op, args) => {
      if (op === 'flatSignTree') {
        expect(await uses()).toHaveLength(1)
        return call(op, { ...(args as object), uses: new Uint8Array() })
      }
      return call(op, args)
    })
    await expect(signFlatTree(env, tree, tx(1n))).rejects.toThrow(/record this typed approval/)
    spy.mockRestore()
    expect((await signFlatTree(env, tree, tx(2n))).slot).toBe(1)
    expect((await signFlatTree(env, tree, tx(1n))).already).toBe(true)
  })

  it('fails closed on a changed digest, a deleted final use or a missing tree', async () => {
    const env = await setup()
    const { db, tree, tx, uses } = env
    await signFlatTree(env, tree, tx(1n))
    const [r] = await uses()
    await writeStrict(db, 'uses', [{ ...r, hash: toHex(rand(32)) }])
    await expect(signFlatTree(env, tree, tx(2n))).rejects.toThrow(/history/)
    await remove(db, 'uses', [chain, r.safe, r.root, r.keyIndex])
    await expect(signFlatTree(env, tree, tx(2n))).rejects.toThrow(/history/)
    await remove(db, 'settings', FLAT_TREE_PREFIX + tree.material)
    await expect(signFlatTree(env, tree, tx(2n))).rejects.toThrow(/Missing sealed/)
    expect(await uses()).toHaveLength(0)
  })

  it('a password change preserves the encrypted descriptor and lock hides it', async () => {
    const env = await setup()
    const { db, tree, tx, uses } = env
    const key = FLAT_TREE_PREFIX + tree.material
    await signFlatTree(env, tree, tx(1n))
    const raw = await get(db, 'settings', key)
    await changePassword(db, TEST_PASSWORD, 'a new password')
    expect(await get(db, 'settings', key)).toEqual(raw)
    await lock(db)
    expect(await setting(db, key)).toBeUndefined()
    await expect(signFlatTree(env, tree, tx(2n))).rejects.toThrow(/Unlock/)
    await unlock(db, 'a new password')
    expect((await signFlatTree(env, tree, tx(1n))).already).toBe(true)
    await wipe(db)
    expect(await get(db, 'settings', key)).toBeUndefined()
    expect(await uses()).toHaveLength(1)
  }, 30000)

  it('a descriptor deleted between selection and commit stays deleted', async () => {
    const env = await setup()
    const { db, tree, core, tx, uses } = env
    const key = FLAT_TREE_PREFIX + tree.material
    const call = core.call.bind(core)
    const spy = vi.spyOn(core, 'call').mockImplementation(async (op, args) => {
      if (op === 'flatTreeUse') await remove(db, 'settings', key)
      return call(op, args)
    })
    await expect(signFlatTree(env, tree, tx(1n))).rejects.toThrow()
    expect(spy.mock.calls.map(([op]) => op)).toEqual(['flatTreeUse'])
    expect(await get(db, 'settings', key)).toBeUndefined()
    expect(await uses()).toHaveLength(0)
  })

  it('rejects a damaged cache and an interrupted device rotation', async () => {
    const env = await setup()
    const { db, tree, tx, uses } = env
    const device = await setting<object>(db, 'flat-owner.v1')
    await putSetting(db, 'flat-owner.v1', { ...device, pending: {} })
    await expect(signFlatTree(env, tree, tx(1n))).rejects.toThrow(/active local device/)
    await putSetting(db, 'flat-owner.v1', device)
    await putSetting(db, 'flat-cache.v1:' + tree.material, rand(32))
    await expect(signFlatTree(env, tree, tx(1n))).rejects.toThrow(/cache/)
    expect(await uses()).toHaveLength(0)
  })

  it('keeps configuration and grants separate at the manager worker boundary', () => {
    const ops = flatManagerOps(wasm)
    expect(() => ops.flatSignConfigure({ op: 1 }, () => {})).toThrow(/configuration request/)
    expect(() => ops.flatSignGrant({ op: 0 }, () => {})).toThrow(/grant request/)
  })

  it('binds chain, Safe, row, nonce range and registration before spending', async () => {
    const env = await setup()
    const { tree, tx, context, placement, uses } = env
    await expect(signFlatTree(env, tree, tx(1n, 7n))).rejects.toThrow(/nonce outside/)
    for (const changed of [{ ctx: context(placement.row, 31338) }, { ctx: context(1n) }, { safe: randAddress() }])
      await expect(signFlatTree(env, { ...tree, ...changed }, tx(1n))).rejects.toThrow(/placement/)
    expect(await uses()).toHaveLength(0)
    await signFlatTree(env, tree, tx(1n))
    await expect(signFlatTree(env, { ...tree, ctx: context(placement.row) }, tx(2n))).rejects.toThrow(/registration/)
    expect(await uses()).toHaveLength(1)
  })
})
