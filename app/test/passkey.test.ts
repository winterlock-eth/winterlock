// Unlocking with a passkey: the stub the app has until the WebAuthn code is written, the play page's
// stand-in and its three devices (src/play/passkey.ts), the words the screens choose for what the
// passkey was made on and the platform the browser says it runs on (src/screens/passkey.tsx), and
// the setup's step bar, which counts the offer only where it shows.

import { IDBFactory } from 'fake-indexeddb'
import { afterEach, describe, expect, it } from 'vitest'
import { openDb } from '../src/lib/db'
import { PASSKEY_ERRORS, type Passkey, type PasskeyKind, canOffer, offersPasskey, passkey, setPasskey } from '../src/lib/passkey'
import { type Os, osOf } from '../src/lib/platform'
import { createVault, lock, vaultView } from '../src/lib/vault'
import { standInPasskey } from '../src/play/passkey'
import { PASSWORD } from '../src/play/world'
import { TEXTS, offerName, passkeyPlace, unlockName } from '../src/screens/passkey'
import { setupSteps } from '../src/screens/setup'

const stub = passkey()
afterEach(() => setPasskey(stub))

/** A browser with the play page's password set, locked. */
async function locked() {
  const db = await openDb(new IDBFactory())
  await createVault(db, PASSWORD, 1)
  await lock(db, 'idle')
  return db
}

/** `p` in the stub's place, once what it can do is read. */
async function use(p: Passkey) {
  setPasskey(p)
  await p.available()
  await Promise.resolve()
}

describe('the stub', () => {
  it('shows no passkey and offers none: every screen keeps to the password', async () => {
    const db = await locked()
    expect(await stub.available()).toBe('hidden')
    expect(await stub.registered(db)).toBeNull()
    expect(await canOffer(db)).toBe(false)
    expect(offersPasskey()).toBe(false)
    await expect(stub.register(db)).rejects.toThrow('isn’t built yet')
    await expect(stub.unlock(db)).rejects.toThrow('isn’t built yet')
    expect(vaultView(db).status).toBe('locked')
  })
})

describe('the play page’s stand-in', () => {
  it('a device with a passkey: it unlocks the vault, and once removed it doesn’t', async () => {
    const db = await locked()
    const p = standInPasskey('with')
    expect(await p.available()).toBe('yes')
    expect(await p.registered(db)).toEqual({ kind: 'platform' })
    await use(p)
    expect(await canOffer(db)).toBe(false)
    expect(await p.unlock(db)).toBe(true)
    expect(vaultView(db).status).toBe('unlocked')
    await p.remove(db)
    expect(await p.registered(db)).toBeNull()
    await lock(db)
    await expect(p.unlock(db)).rejects.toThrow(PASSKEY_ERRORS.failed)
    expect(vaultView(db).status).toBe('locked')
  })

  it('a device without one: offered; from Settings it takes the password first', async () => {
    const db = await locked()
    const p = standInPasskey('without', 'phone')
    expect(await p.available()).toBe('yes')
    expect(await p.registered(db)).toBeNull()
    await use(p)
    expect(await canOffer(db)).toBe(true)
    await expect(p.unlock(db)).rejects.toThrow(PASSKEY_ERRORS.failed)
    await expect(p.register(db, 'not the password')).rejects.toThrow('That password is wrong.')
    expect(await p.registered(db)).toBeNull()
    expect(await p.register(db, PASSWORD)).toEqual({ kind: 'phone' })
    expect(await canOffer(db)).toBe(false)
    expect(await p.unlock(db)).toBe(true)
    expect(vaultView(db).status).toBe('unlocked')
  })

  it('a device that can’t keep the keys safe with one: not offered, and setting one up is refused', async () => {
    const db = await locked()
    const p = standInPasskey('unable')
    expect(await p.available()).toBe('no')
    expect(await p.registered(db)).toBeNull()
    await use(p)
    expect(await canOffer(db)).toBe(false)
    await expect(p.register(db)).rejects.toThrow(PASSKEY_ERRORS.refused)
    expect(await p.registered(db)).toBeNull()
  })
})

describe('the platform', () => {
  it('as the browser tells it: Client Hints first, then navigator.platform; an iPad is no Mac', () => {
    expect(osOf({ userAgentData: { platform: 'macOS' }, platform: 'MacIntel', maxTouchPoints: 0 })).toBe('mac')
    expect(osOf({ platform: 'MacIntel', maxTouchPoints: 0 })).toBe('mac')
    expect(osOf({ platform: 'MacIntel', maxTouchPoints: 5 })).toBe('other')
    expect(osOf({ userAgentData: { platform: 'Windows' }, platform: 'Win32' })).toBe('windows')
    expect(osOf({ platform: 'Win32' })).toBe('windows')
    expect(osOf({ userAgentData: { platform: 'Linux' }, platform: 'Linux x86_64' })).toBe('other')
    expect(osOf({ userAgentData: { platform: 'Android' }, platform: 'Linux armv8l' })).toBe('other')
    expect(osOf({ platform: 'iPhone', maxTouchPoints: 5 })).toBe('other')
    expect(osOf({})).toBe('other')
  })
})

describe('the words', () => {
  const button = (os: Os, kind: PasskeyKind) => TEXTS.unlock(unlockName(os, { kind }))

  it('the lock’s button names what the passkey was made on', () => {
    expect(button('mac', 'platform')).toBe('Unlock with Touch ID')
    expect(button('windows', 'platform')).toBe('Unlock with Windows Hello')
    expect(button('other', 'platform')).toBe('Unlock with your passkey')
    for (const os of ['mac', 'windows', 'other'] as const) {
      expect(button(os, 'phone')).toBe('Unlock with your phone')
      expect(button(os, 'security-key')).toBe('Unlock with your security key')
      expect(button(os, 'other')).toBe('Unlock with your passkey')
    }
  })

  it('the offer names the platform’s own unlock', () => {
    expect([TEXTS.offerTitle(offerName('mac')), TEXTS.offerSetUp(offerName('mac'))]).toEqual(['Unlock with Touch ID?', 'Set up Touch ID'])
    expect([TEXTS.offerTitle(offerName('windows')), TEXTS.offerSetUp(offerName('windows'))]).toEqual(['Unlock with Windows Hello?', 'Set up Windows Hello'])
    expect([TEXTS.offerTitle(offerName('other')), TEXTS.offerSetUp(offerName('other'))]).toEqual(['Unlock with a passkey?', 'Set up a passkey'])
  })

  it('Settings says where the passkey is, and where it stays once removed', () => {
    const line = (os: Os, kind: PasskeyKind) => TEXTS.state({ kind }, passkeyPlace(os, { kind }))
    expect(line('mac', 'platform')).toBe('Passkey: on this Mac')
    expect(line('windows', 'platform')).toBe('Passkey: on this PC')
    expect(line('other', 'platform')).toBe('Passkey: on this device')
    expect(line('mac', 'phone')).toBe('Passkey: on your phone')
    expect(line('windows', 'security-key')).toBe('Passkey: on your security key')
    expect(line('mac', 'other')).toBe('Passkey: set up')
    expect(TEXTS.state(null, null)).toBe('Passkey: not set up')
    expect(TEXTS.removeStays({ kind: 'platform' })).toBe('The passkey itself stays in your password manager. You can delete it there.')
    expect(TEXTS.removeStays({ kind: 'security-key' })).toBe('The passkey itself stays on your security key. You can delete it there.')
  })
})

describe('the setup’s step bar', () => {
  const pair = () => setupSteps('pair', { intent: 'create', newWords: true })

  it('counts the offer only where it shows: between the pairing and the last step', async () => {
    expect(pair().steps).toEqual(['Choose a password', 'Your 12 words', 'Check your words', 'Pair this browser', 'Your Winterlock Wallet'])
    await use(standInPasskey('unable'))
    expect(pair().steps).toHaveLength(5)
    await use(standInPasskey('without'))
    expect(pair().steps).toEqual(['Choose a password', 'Your 12 words', 'Check your words', 'Pair this browser', 'Unlock with a passkey', 'Your Winterlock Wallet'])
    expect(setupSteps('passkey', { intent: 'create', newWords: true }).at).toBe(4)
    expect(setupSteps('last', { intent: 'create', newWords: true }).at).toBe(5)
  })
})
