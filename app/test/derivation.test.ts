import { IDBFactory } from 'fake-indexeddb'
import { toHex } from 'viem'
import { describe, expect, it } from 'vitest'
import { derivation, DIRECT } from '../src/lib/derivation'
import { get, getAdminDevice, openDb, putSetting, setting, treesFor, usesOf, writeStrict } from '../src/lib/db'
import { recordThenSign } from '../src/lib/keylog'
import { encodeForCore, safeTx } from '../src/lib/safe'
import { createVault, lock, unlock } from '../src/lib/vault'
import { deviceWithTree, directCore, hexBytes, TEST_PASSWORD, wasm } from './helpers'

describe('vault compatibility', () => {
  it('upgrades a version 4 vault without reinterpreting a device, tree or spent key', async () => {
    const factory = new IDBFactory()
    const old = await new Promise<IDBDatabase>((resolve, reject) => {
      const r = factory.open('winterlock', 4)
      r.onupgradeneeded = () => {
        for (const [name, keyPath] of [['settings', 'key'], ['device', 'id']]) r.result.createObjectStore(name, { keyPath })
        r.result.createObjectStore('trees', { keyPath: 'id' }).createIndex('place', ['chain', 'safeLower'])
        r.result.createObjectStore('uses', { keyPath: ['chain', 'safe', 'root', 'keyIndex'] })
      }
      r.onsuccess = () => resolve(r.result)
      r.onerror = () => reject(r.error)
    })
    await createVault(old, TEST_PASSWORD, 1)
    const { device, tree, core } = await deviceWithTree(old)
    await writeStrict(old, 'device', [device])
    await putSetting(old, 'adminSetup', { device: { seed: device.seed } })
    const before = await get(old, 'device', 'this')
    const tx = encodeForCore(safeTx({ to: device.owner, value: 1n, nonce: 5n }))
    const hash = toHex(wasm.safe_tx_hash(BigInt(tree.chain), hexBytes(tree.safe), tx))
    const signed = await recordThenSign(old, core, device, tree, tx, 5, hash)
    await lock(old)
    old.close()

    const db = await openDb(factory)
    expect(await get(db, 'device', 'this')).toEqual(before)
    await unlock(db, TEST_PASSWORD)
    const kept = (await getAdminDevice(db))!
    expect(await setting(db, 'adminSetup')).toEqual({ device: { seed: device.seed } })
    const [active] = await treesFor(db, tree.chain, tree.safe)
    expect(derivation(kept.deviceDerivation)).toBe(DIRECT)
    const again = await recordThenSign(db, directCore(), kept, active, tx, 5, hash)
    expect(again.already).toBe(true)
    expect(again.data).toEqual(signed.data)
    expect(await usesOf(db, tree.chain, tree.safe, tree.root)).toHaveLength(1)
    db.close()
    await expect(new Promise((resolve, reject) => {
      const r = factory.open('winterlock', 4)
      r.onsuccess = () => resolve(r.result)
      r.onerror = () => reject(r.error)
    })).rejects.toMatchObject({ name: 'VersionError' })
  })
})
