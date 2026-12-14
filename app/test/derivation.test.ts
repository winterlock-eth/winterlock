import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { getAddress, toHex } from 'viem'
import { beforeAll, describe, expect, it, vi } from 'vitest'
import { memberOps } from '../src/core/ops'
import * as chains from '../src/lib/chain'
import * as adminChain from '../src/lib/admin-chain'
import { readAdminKey } from '../src/lib/admin'
import { derivation, DIRECT, EVM, type Derivation } from '../src/lib/derivation'
import { ADMIN_KEYS, type AdminDeviceRecord, get, getAdminDevice, openDb, putSetting, setting, treesFor, usesOf, writeStrict } from '../src/lib/db'
import { buildBrowserTree, enrollment } from '../src/lib/admin-join'
import { type Core, recordThenSign } from '../src/lib/keylog'
import { browserCandidates, inspectWallets, recoverBrowser, singleHit, type Identity, type WalletCheck } from '../src/lib/recover-browser'
import { encodeForCore, safeTx } from '../src/lib/safe'
import { soloSafe } from '../src/lib/solo'
import { createVault, lock, unlock } from '../src/lib/vault'
import * as adminWasm from '../src/wasm/admin.js'
import { deviceWithTree, directCore, freshDb, hexBytes, TEST_PASSWORD, wasm } from './helpers'

const fixture = JSON.parse(readFileSync(new URL('../../core/tests/vectors/erc8499_versions.json', import.meta.url), 'utf8'))
const words = 'abandon '.repeat(11) + 'about'
const member = (): Core => {
  const ops = memberOps(wasm)
  return { call: async (name, args = {}) => ops[name](args, () => {}) as any }
}

let candidates: Identity[]
beforeAll(async () => {
  adminWasm.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) })
  const session = member()
  await session.call('fromAdminPhrase', { text: words })
  candidates = await browserCandidates(session)
  await session.call('forget')
}, 60_000)

describe('ERC-8499 browser recovery', () => {
  it('resolves both versions locally from a recorded signer or personal wallet', async () => {
    for (const [path, vector] of [[DIRECT, fixture.direct], [EVM, fixture.subroot]] as const) {
      const expected = getAddress(vector.winterlock.owner)
      const found = recoverBrowser(candidates, expected, '')
      expect(found.derivation).toBe(path)
      expect(found.key.toLowerCase()).toBe(vector.winterlock.key)
      expect(recoverBrowser(candidates, undefined, soloSafe(expected))).toBe(found)
      const session = member()
      await session.call('fromAdminSeed', { seed: new Uint8Array(16), derivation: path })
      expect(getAddress((await readAdminKey(await session.call<Uint8Array>('adminInfo'))).owner)).toBe(expected)
      await session.call('forget')
    }
  })

  it('keeps both addresses available but never recommends a wallet after an incomplete search', async () => {
    const { db } = await freshDb()
    const first = soloSafe(candidates[0].owner)
    const client = {
      getBlockNumber: async () => 42n,
      getCode: async () => undefined,
      getBalance: vi.fn(async ({ address }: { address: string }) => {
        if (address === first) return 1n
        throw new Error('RPC unavailable')
      }),
      readContract: vi.fn(async () => 0n),
    }
    const ctx = vi.spyOn(chains, 'ctxFor').mockResolvedValue({ client } as unknown as chains.Ctx)
    try {
      const checks = await inspectWallets({ db, core: directCore() }, candidates)
      expect(checks.map(c => c.key)).toEqual(candidates)
      expect(checks[0].balances[0].amount).toBe(1n)
      expect(checks[1].incomplete).toBe(true)
      expect(singleHit(checks)).toBeUndefined()
      expect(client.getBalance).toHaveBeenCalledWith({ address: first, blockNumber: 42n })
      expect(client.readContract).toHaveBeenCalledWith(expect.objectContaining({ args: [first], blockNumber: 42n }))
    } finally {
      ctx.mockRestore()
      db.close()
    }
  })

  it('rejects unexpected code and an admin key that has moved', async () => {
    const { db } = await freshDb()
    const core = directCore()
    const proxy = chains.adminOwnerProxy(await chains.ownerCodeOf(core))
    let code = '0x1234'
    const client = { getBlockNumber: async () => 42n, getCode: async () => code }
    const ctx = vi.spyOn(chains, 'ctxFor').mockResolvedValue({ client } as unknown as chains.Ctx)
    const read = vi.spyOn(adminChain, 'readOwner').mockResolvedValue({ exists: true, counter: 1, slots: [], admin: candidates[1] })
    try {
      await expect(inspectWallets({ db, core }, [candidates[0]])).rejects.toThrow(/Unexpected signer/)
      expect(read).not.toHaveBeenCalled()
      code = proxy
      await expect(inspectWallets({ db, core }, [candidates[0]])).rejects.toThrow(/admin key has changed/)
    } finally {
      ctx.mockRestore()
      read.mockRestore()
      db.close()
    }
  })

  it('requires exactly one matching identity and never silently falls back', async () => {
    const empty: WalletCheck[] = candidates.map(key => ({ key, deployed: false, incomplete: false, balances: [] }))
    const active = { ...empty[0], deployed: true }
    const funded = { ...empty[1], balances: [{ chain: 'Sepolia', symbol: 'ETH', decimals: 18, amount: 1n }] }
    expect(singleHit(empty)).toBeUndefined()
    expect(singleHit([active, empty[1]])).toBe(active)
    expect(singleHit([empty[0], funded])).toBe(funded)
    expect(singleHit([active, funded])).toBeUndefined()
    expect(singleHit([{ ...empty[0], incomplete: true }, funded])).toBeUndefined()
    expect(singleHit([{ ...empty[0], balances: funded.balances }, funded])).toBeUndefined()
    expect(() => recoverBrowser(candidates, toHex(new Uint8Array(20)), candidates[0].owner)).toThrow(/Neither/)
    expect(() => recoverBrowser(candidates, undefined, '')).toThrow(/full Winterlock/)
    expect(() => recoverBrowser([...candidates, candidates[0]], undefined, candidates[0].owner)).toThrow(/Both versions/)
    expect(derivation(undefined)).toBe(DIRECT)
    for (const path of [null, '', 'slip44:60', 'future']) expect(() => derivation(path)).toThrow(/Unknown/)
    const session = member()
    await session.call('fromAdminPhrase', { text: words })
    await expect(session.call('fromAdminSeed', { seed: new Uint8Array(16), derivation: 'future' })).rejects.toThrow(/Unknown/)
    await expect(session.call('adminInfo')).rejects.toThrow(/no 12-word phrase/)
  })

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

  it('keeps a legacy admin and EVM device separate across unlock, enrollment and WOTS retries', async () => {
    const { db } = await freshDb()
    const core = directCore()
    const seed = new Uint8Array(32).fill(7)
    const { publicKey, keptLeaves } = await core.call<{ publicKey: Uint8Array; keptLeaves: Uint8Array }>('newDeviceKey', { seed, derivation: EVM })
    expect(toHex(publicKey)).toBe(fixture.subroot.winterlock.device)
    const owner = getAddress(fixture.direct.winterlock.owner)
    const safe = soloSafe(owner)
    const first = candidates.find(k => k.derivation === DIRECT)!
    const device: AdminDeviceRecord = {
      id: 'this', kind: 'admin', keys: ADMIN_KEYS, owner, firstAdmin: { key: first.key, verifier: first.verifier },
      adminDevice: 'browser', adminDerivation: DIRECT, adminSeed: toHex(new Uint8Array(16)), deviceDerivation: EVM,
      seed: toHex(seed), publicKey: toHex(publicKey), keptLeaves: toHex(keptLeaves), slot: 1, setting: 1, createdAt: 0,
    }
    await writeStrict(db, 'device', [device])
    const tree = await buildBrowserTree({ db, core }, device, 1, safe, 0, () => {})
    const t = encodeForCore(safeTx({ to: owner, value: 1n, nonce: 0n }))
    const hash = toHex(wasm.safe_tx_hash(1n, hexBytes(safe), t))
    await expect(recordThenSign(db, core, device, { ...tree, derivation: DIRECT }, t, 0, hash)).rejects.toThrow(/different derivations/)
    expect(await usesOf(db, 1, safe, tree.root)).toHaveLength(0)
    const firstUse = await recordThenSign(db, core, device, tree, t, 0, hash)
    await core.call('forgetKeys')
    await lock(db)
    expect(await get(db, 'device', 'this')).not.toHaveProperty('deviceDerivation')
    await unlock(db, TEST_PASSWORD)
    const loaded = (await getAdminDevice(db))!
    const [reopened] = await treesFor(db, 1, safe)
    expect(loaded).toMatchObject({ adminDerivation: DIRECT, deviceDerivation: EVM })
    expect(reopened.derivation).toBe(EVM)
    const cert = await enrollment({ db, core }, loaded, reopened, () => {})
    expect(cert).toMatch(/^0x811adf4f/)
    const retry = await recordThenSign(db, core, loaded, reopened, t, 0, hash)
    expect(retry.already).toBe(true)
    expect(retry.data).toEqual(firstUse.data)
    expect(await usesOf(db, 1, safe, tree.root)).toHaveLength(1)
    await writeStrict(db, 'device', [{ ...loaded, deviceDerivation: 'future' as Derivation }])
    await expect(getAdminDevice(db)).rejects.toThrow(/Unknown/)
  })
})
