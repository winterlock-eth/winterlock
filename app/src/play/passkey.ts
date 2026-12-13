// The play page's passkey, in this page's memory, in place of lib/passkey.ts's stub: a device whose
// passkey locks this browser's keys, one that can keep a passkey and has the password instead, or
// one that can't keep the keys safe with a passkey. A switch in Settings changes what it answers
// next. The sample password stands in for the passkey's secret: with the passkey as the lock, the
// vault is under the sample password, so its unlock opens the vault with it; nothing here is
// WebAuthn.

import { PASSKEY_ERRORS, type Passkey, type PasskeyKind, type PasskeyRecord, setPasskey } from '../lib/passkey'
import { changePassword, createVault, unlock, vaultView } from '../lib/vault'
import { PASSWORD } from './world'

/** The three devices: with a passkey as the lock, with the password and able to keep a passkey,
 * and unable to keep one. */
export type PasskeyDevice = 'with' | 'without' | 'unable'

/** The stand-in for `device`; `kind`: what its passkey is made on, once there is one. */
export function standInPasskey(device: PasskeyDevice, kind: PasskeyKind = 'platform'): Passkey {
  let made: PasskeyRecord | null = device === 'with' ? { kind } : null
  return {
    available: async () => (device === 'unable' ? 'no' : 'yes'),
    registered: async () => made,
    register: async (db, password) => {
      if (device === 'unable') throw new Error(PASSKEY_ERRORS.refused)
      // at the setup the vault is made under the stand-in's secret; from Settings the password is
      // checked (WrongPassword) and the vault put under it
      if (vaultView(db).status === 'none') await createVault(db, PASSWORD, 1)
      else await changePassword(db, password ?? '', PASSWORD)
      made = { kind }
      return made
    },
    unlock: async (db) => {
      if (!made) throw new Error(PASSKEY_ERRORS.failed)
      await unlock(db, PASSWORD)
      return true
    },
    remove: async (db, password) => {
      await changePassword(db, PASSWORD, password)
      made = null
      return true
    },
  }
}

/** A seed's step: the stand-in for `device` in the stub's place, before the app opens. */
export const seedPasskey = (device: PasskeyDevice, kind?: PasskeyKind) => setPasskey(standInPasskey(device, kind))
