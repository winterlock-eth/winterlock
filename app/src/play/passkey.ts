// The play page's passkey, in this page's memory, in place of lib/passkey.ts's stub: a device that
// has a passkey for this browser's keys, one that has none yet, or one that can't keep the keys
// safe with a passkey. Setting one up or removing it changes what it answers next. Its unlock opens
// the vault with the sample password, as the passkey's secret is to open it; nothing here is
// WebAuthn.

import { PASSKEY_ERRORS, type Passkey, type PasskeyKind, type PasskeyRecord, setPasskey } from '../lib/passkey'
import { WrongPassword, unlock } from '../lib/vault'
import { PASSWORD } from './world'

/** The three devices: with a passkey made for this browser, without one, and unable to keep one. */
export type PasskeyDevice = 'with' | 'without' | 'unable'

/** The stand-in for `device`; `kind`: what its passkey is made on, once there is one. */
export function standInPasskey(device: PasskeyDevice, kind: PasskeyKind = 'platform'): Passkey {
  let made: PasskeyRecord | null = device === 'with' ? { kind } : null
  return {
    available: async () => (device === 'unable' ? 'no' : 'yes'),
    registered: async () => made,
    register: async (_db, password) => {
      if (password !== undefined && password !== PASSWORD) throw new WrongPassword()
      if (device === 'unable') throw new Error(PASSKEY_ERRORS.refused)
      made = { kind }
      return made
    },
    unlock: async (db) => {
      if (!made) throw new Error(PASSKEY_ERRORS.failed)
      await unlock(db, PASSWORD)
      return true
    },
    remove: async () => {
      made = null
    },
  }
}

/** A seed's step: the stand-in for `device` in the stub's place, before the app opens. */
export const seedPasskey = (device: PasskeyDevice, kind?: PasskeyKind) => setPasskey(standInPasskey(device, kind))
