import { afterEach, describe, expect, it, vi } from 'vitest'
import { hasLocalWallet, localOnboarding, passwordBack, passwordFirst } from '../src/screens/intro'
import { openDb, putSetting, setting, wipe } from '../src/lib/db'
import { lock, unlock } from '../src/lib/vault'
import { TEST_PASSWORD, freshDb } from './helpers'

afterEach(() => vi.unstubAllEnvs())

describe('local wallet onboarding', () => {
  it('only changes the welcome choice in development with a configured relayer', () => {
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    expect(localOnboarding()).toBe(false)
    vi.stubEnv('VITE_FLAT_RELAYER', 'http://127.0.0.1:8547')
    expect(localOnboarding()).toBe(true)
    expect(passwordFirst('/flat')).toBe(true)
    expect(passwordBack('/flat')).toBe('/')
    vi.stubEnv('DEV', false)
    expect(localOnboarding()).toBe(false)
    expect(passwordFirst('/flat')).toBe(false)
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
