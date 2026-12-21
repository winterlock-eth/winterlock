import { walletPins } from '../scripts/wallet-local'
import { assertWalletProfile } from '../src/lib/browser-profile'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { hasLocalWallet, localOnboarding, passwordFirst } from '../src/screens/intro'
import { openDb, putSetting, setting, wipe } from '../src/lib/db'
import { lock, unlock } from '../src/lib/vault'
import { TEST_PASSWORD, freshDb } from './flat-helpers'

afterEach(() => vi.unstubAllEnvs())

describe('local wallet onboarding', () => {
  it('only changes the welcome choice in development with a configured relayer', () => {
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    expect(localOnboarding()).toBe(false)
    vi.stubEnv('VITE_FLAT_RELAYER', 'http://127.0.0.1:8547')
    expect(localOnboarding()).toBe(true)
    expect(passwordFirst('/flat')).toBe(true)
    expect(passwordFirst('/setup/start/create')).toBe(true)
    for (const path of ['/', '/settings', '/install', '/setup/start/safe', '/setup/device', '/setup/key'])
      expect(passwordFirst(path)).toBe(false)
    vi.stubEnv('DEV', false)
    expect(localOnboarding()).toBe(false)
    expect(passwordFirst('/flat')).toBe(false)
  })

  it('asks for the password first on the routes that start a setup from the welcome’s doors, not on its intros', () => {
    const doors = ['/setup/start/wallet/next', '/setup/start/safe/next', '/setup/device/phone', '/setup/device/board']
    for (const path of ['/setup/start/create', ...doors]) expect(passwordFirst(path), path).toBe(true)
    for (const path of ['/', '/setup/start/wallet', '/setup/start/safe', '/setup/device', '/setup/key']) expect(passwordFirst(path), path).toBe(false)
    vi.stubEnv('DEV', false)
    for (const path of doors) expect(passwordFirst(path), path).toBe(false)
  })

  it('distinguishes a password alone from an encrypted local wallet even after a restart', async () => {
    const { db, factory } = await freshDb()
    expect(await hasLocalWallet(db)).toBe(false)
    await putSetting(db, 'flat-owner.v1', { localTest: true })
    await lock(db)
    expect(await hasLocalWallet(db)).toBe(true)
    expect(await setting(db, 'flat-owner.v1')).toBeUndefined()
    db.close()
    const reopened = await openDb(factory)
    expect(await hasLocalWallet(reopened)).toBe(true)
    await unlock(reopened, TEST_PASSWORD)
    expect(await hasLocalWallet(reopened)).toBe(true)
    await wipe(reopened)
    expect(await hasLocalWallet(reopened)).toBe(false)
    reopened.close()
  })
})

describe('ordinary local wallet build', () => {
  it('requires explicit development and loopback configuration before loading any artifacts', () => {
    const env = { VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545' }
    expect(walletPins({}, 'development')).toBeNull()
    expect(walletPins({}, 'production')).toBeNull()
    expect(() => walletPins(env, 'production')).toThrow('development')
    for (const change of [
      { NODE_ENV: 'production' }, { MAINNETS_ON: '1' }, { CHAINS_ON: '11155111' },
      { RELAYER_URL: 'https://example.org' }, { VITE_FLAT_RPC: '' },
      { VITE_FLAT_RPC: 'http://127.0.0.1@example.org' }, { VITE_FLAT_RPC: 'http://127.0.0.1:8545/path' },
      { VITE_FLAT_RELAYER: 'https://example.org' }, { VITE_FLAT_RELAYER: 'http://test@127.0.0.1' },
    ]) expect(() => walletPins({ ...env, ...change }, 'development')).toThrow()
  })

  it('rejects incompatible signing records even before unlocking', async () => {
    const { db } = await freshDb()
    await lock(db)
    await assertWalletProfile(db)
    for (const [store, row] of [
      ['device', { id: 'this' }],
      ...['adminSetup', 'flat-guardian.v1', 'flat-chains.v1', 'flat-owner.v1'].map(key => ['settings', { key, value: {} }] as const),
    ] as const) {
      db.transaction(store, 'readwrite').objectStore(store).put(row)
      await expect(assertWalletProfile(db)).rejects.toThrow(/different signing setup|Invalid local device seal/)
      db.transaction(store, 'readwrite').objectStore(store).clear()
      await assertWalletProfile(db)
    }
    db.close()
  })
})
