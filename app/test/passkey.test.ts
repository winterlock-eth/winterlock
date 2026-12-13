// Unlocking with a passkey, one way chosen at the setup: the stub the app has until the WebAuthn
// code is written, the play page's stand-in and its three devices (src/play/passkey.ts), the
// setup's choice and its trade-off's words for where the admin key is, what the lock shows for each
// way, Settings' switch, the words for what the passkey was made on and the platform the browser
// says it runs on (src/screens/passkey.tsx), and the setup's step bar.

import { IDBFactory } from 'fake-indexeddb'
import { afterEach, describe, expect, it } from 'vitest'
import type { AdminDeviceRecord } from '../src/lib/db'
import { openDb } from '../src/lib/db'
import { PASSKEY_ERRORS, type Passkey, type PasskeyKind, offersPasskey, passkey, setPasskey } from '../src/lib/passkey'
import { type Os, osOf } from '../src/lib/platform'
import { WrongPassword, createVault, lock, unlock, vaultView } from '../src/lib/vault'
import { standInPasskey } from '../src/play/passkey'
import { PASSWORD } from '../src/play/world'
import { TEXTS, lockFace, offerName, passkeyPlace, recordPlace, setupPlace, switchOf, unlockName } from '../src/screens/passkey'
import { passwordSteps, setupSteps } from '../src/screens/setup'

const stub = passkey()
afterEach(() => setPasskey(stub))

/** A browser with `password` set, locked. */
async function locked(password = PASSWORD) {
  const db = await openDb(new IDBFactory())
  await createVault(db, password, 1)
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
    expect(offersPasskey()).toBe(false)
    await expect(stub.register(db)).rejects.toThrow('isn’t built yet')
    await expect(stub.unlock(db)).rejects.toThrow('isn’t built yet')
    await expect(stub.remove(db, 'a new password')).rejects.toThrow('isn’t built yet')
    expect(vaultView(db).status).toBe('locked')
  })
})

describe('the play page’s stand-in', () => {
  it('the passkey chosen at the setup: it makes the vault, with no password asked, and unlocks it', async () => {
    const db = await openDb(new IDBFactory())
    const p = standInPasskey('without')
    await use(p)
    expect(offersPasskey()).toBe(true)
    expect(vaultView(db).status).toBe('none')
    expect(await p.register(db)).toEqual({ kind: 'platform' })
    expect(vaultView(db).status).toBe('unlocked')
    await lock(db)
    expect(await p.unlock(db)).toBe(true)
    expect(vaultView(db).status).toBe('unlocked')
  })

  it('a device with the passkey as its lock: it unlocks; switched to a password, only the password does', async () => {
    const db = await locked()
    const p = standInPasskey('with')
    expect(await p.available()).toBe('yes')
    expect(await p.registered(db)).toEqual({ kind: 'platform' })
    expect(await p.unlock(db)).toBe(true)
    expect(await p.remove(db, 'my own password')).toBe(true)
    expect(await p.registered(db)).toBeNull()
    await lock(db)
    await expect(p.unlock(db)).rejects.toThrow(PASSKEY_ERRORS.failed)
    await expect(unlock(db, PASSWORD)).rejects.toThrow(WrongPassword)
    await unlock(db, 'my own password')
    expect(vaultView(db).status).toBe('unlocked')
  })

  it('a device with the password: from Settings the switch takes the password first, then the password no longer unlocks', async () => {
    const db = await locked('my own password')
    const p = standInPasskey('without', 'phone')
    expect(await p.available()).toBe('yes')
    expect(await p.registered(db)).toBeNull()
    await unlock(db, 'my own password')
    await expect(p.unlock(db)).rejects.toThrow(PASSKEY_ERRORS.failed)
    await expect(p.register(db, 'not the password')).rejects.toThrow('That password is wrong.')
    expect(await p.registered(db)).toBeNull()
    expect(await p.register(db, 'my own password')).toEqual({ kind: 'phone' })
    await lock(db)
    await expect(unlock(db, 'my own password')).rejects.toThrow(WrongPassword)
    expect(await p.unlock(db)).toBe(true)
    expect(vaultView(db).status).toBe('unlocked')
  })

  it('a device that can’t keep the keys safe with one: not offered, and making one is refused, nothing made', async () => {
    const db = await openDb(new IDBFactory())
    const p = standInPasskey('unable')
    expect(await p.available()).toBe('no')
    await use(p)
    expect(offersPasskey()).toBe(false)
    await expect(p.register(db)).rejects.toThrow(PASSKEY_ERRORS.refused)
    expect(await p.registered(db)).toBeNull()
    expect(vaultView(db).status).toBe('none')
  })
})

describe('the setup’s choice', () => {
  it('the passkey beside a password, named for the platform', () => {
    expect([TEXTS.choicePasskey(offerName('mac')), TEXTS.choicePassword]).toEqual(['Touch ID', 'A password'])
    expect(TEXTS.choicePasskey(offerName('windows'))).toBe('Windows Hello')
    expect(TEXTS.choicePasskey(offerName('other'))).toBe('A passkey')
    expect(TEXTS.choiceLabel).toBe('Lock this browser with:')
  })

  it('the trade-off’s line, for where the admin key is on each of the welcome’s paths', () => {
    const line = (path: string) => TEXTS.lost(setupPlace(path))
    for (const path of ['/setup/start/create', '/setup/start/wallet', '/setup/start/safe', '/setup/device/browser', '/setup/words/again/2/0xabc'])
      expect(line(path)).toBe('If you lose the passkey, you set this browser up again from your 12 words.')
    expect(line('/setup/device/phone')).toBe('If you lose the passkey, you set this browser up again with your phone.')
    expect(line('/setup/device/board')).toBe('If you lose the passkey, you set this browser up again with your board.')
    expect(line('/setup/again/2/0xabc')).toBe('If you lose the passkey, you set this browser up again with your admin key.')
    expect(line('/setup')).toBe('If you lose the passkey, you set this browser up again with your admin key.')
    expect(setupPlace('/setup/device/companion')).toBe(__COMPANION_PHONE__ ? 'companion' : 'admin')
    expect(TEXTS.lost('companion')).toBe('If you lose the passkey, you pair your phone with this browser again.')
  })

  it('its tip: the browser’s own keys are lost, the funds aren’t, and the admin key gives a new one', () => {
    expect(TEXTS.lostWhy('words')).toBe(
      'Without the passkey, nobody can open this browser’s keys: they were made here at random and exist nowhere else. Your funds stay in your Safes. This browser’s key is one of your Winterlock signer’s three slots, and your 12 words give back your admin key, which gives this browser a new one.',
    )
    expect(TEXTS.lostWhy('board')).toContain('the admin key on your board gives this browser a new one.')
  })

  it('in Settings, the same line from this browser’s record', () => {
    const rec = (r: Partial<AdminDeviceRecord>) => r as AdminDeviceRecord
    expect(recordPlace(rec({ adminDevice: 'browser' }))).toBe('words')
    expect(recordPlace(rec({ adminDevice: 'phone' }))).toBe('phone')
    expect(recordPlace(rec({ adminDevice: 'board' }))).toBe('board')
    expect(recordPlace(rec({ adminDevice: 'phone', txDevice: 'phone' }))).toBe('companion')
    expect(recordPlace(null)).toBe('admin')
  })
})

describe('the lock, for each way', () => {
  it('with the password: the lock as it is', () => {
    for (const os of ['mac', 'windows', 'other'] as const) expect(lockFace(os, null)).toBeNull()
  })

  it('with a passkey: one button, named for what it was made on, and “Can’t unlock?”', () => {
    const button = (os: Os, kind: PasskeyKind) => lockFace(os, { kind })!.unlock
    expect(button('mac', 'platform')).toBe('Unlock with Touch ID')
    expect(button('windows', 'platform')).toBe('Unlock with Windows Hello')
    expect(button('other', 'platform')).toBe('Unlock with your passkey')
    for (const os of ['mac', 'windows', 'other'] as const) {
      expect(button(os, 'phone')).toBe('Unlock with your phone')
      expect(button(os, 'security-key')).toBe('Unlock with your security key')
      expect(button(os, 'other')).toBe('Unlock with your passkey')
      expect(lockFace(os, { kind: 'platform' })!.stuck).toBe('Can’t unlock?')
    }
    expect(TEXTS.unlock(unlockName('mac', { kind: 'platform' }))).toBe('Unlock with Touch ID')
  })
})

describe('Settings’ Unlock group', () => {
  it('the way chosen, and the switch to the other, never both', () => {
    expect(switchOf('yes', { kind: 'platform' })).toBe('to-password')
    expect(switchOf('yes', null)).toBe('to-passkey')
    expect(switchOf('no', null)).toBe('unavailable')
    expect(switchOf('hidden', null)).toBeNull()
    expect(switchOf(null, null)).toBeNull()
  })

  it('says where the passkey is, and where it stays once switched to a password', () => {
    const line = (os: Os, kind: PasskeyKind) => TEXTS.state({ kind }, passkeyPlace(os, { kind }))
    expect(line('mac', 'platform')).toBe('Passkey: on this Mac')
    expect(line('windows', 'platform')).toBe('Passkey: on this PC')
    expect(line('other', 'platform')).toBe('Passkey: on this device')
    expect(line('mac', 'phone')).toBe('Passkey: on your phone')
    expect(line('windows', 'security-key')).toBe('Passkey: on your security key')
    expect(line('mac', 'other')).toBe('Passkey: set up')
    expect(TEXTS.state(null, null)).toBe('Password: set')
    expect([TEXTS.toPassword, TEXTS.toPasskey, TEXTS.switchTo(offerName('mac'))]).toEqual(['Switch to a password', 'Switch to a passkey', 'Switch to Touch ID'])
    expect(TEXTS.removeStays({ kind: 'platform' })).toBe('The passkey itself stays in your password manager. You can delete it there.')
    expect(TEXTS.removeStays({ kind: 'security-key' })).toBe('The passkey itself stays on your security key. You can delete it there.')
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

describe('the setup’s step bar', () => {
  const pair = () => setupSteps('pair', { intent: 'create', newWords: true })

  it('its first step is the choice of the lock where a passkey is offered, else the password; no step more', async () => {
    expect(pair().steps).toEqual(['Choose a password', 'Your 12 words', 'Check your words', 'Pair this browser', 'Your Winterlock Wallet'])
    await use(standInPasskey('unable'))
    expect(pair().steps[0]).toBe('Choose a password')
    await use(standInPasskey('without'))
    expect(pair().steps).toEqual(['Choose a lock', 'Your 12 words', 'Check your words', 'Pair this browser', 'Your Winterlock Wallet'])
    expect(passwordSteps('/setup/start/create').at).toBe(0)
    expect(setupSteps('last', { intent: 'create', newWords: true }).at).toBe(4)
  })
})
