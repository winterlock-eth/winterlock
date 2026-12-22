// The play page's passkey, in this page's memory, in place of the browser's own (lib/passkey.ts): a device whose
// passkey locks this browser's keys, one that can keep a passkey and has the password instead, or
// one that can't keep the keys safe with a passkey. The sample password stands in for the passkey's
// secret: with the passkey as the lock, the vault is under the sample password, so its unlock opens
// the vault with it; nothing here is the browser's passkey code,
// but for the states that ask for it (REAL_PASSKEY). What the passkey answers can be
// set for the states that show its failures: a passkey that gives no secret at the setup
// (`register: 'refuses'`), and at the lock a prompt left open (`unlock: 'waits'`) or a passkey that
// doesn't unlock (`unlock: 'fails'`).

import { PASSKEY_ERRORS, type Passkey, type PasskeyKind, type PasskeyRecord, passkey, setPasskey } from '../lib/passkey'
import { changePassword, createVault, unlock, vaultView } from '../lib/vault'
import { PASSWORD } from './world'

/** The three devices: with a passkey as the lock, with the password and able to keep a passkey,
 * and unable to keep one. */
export type PasskeyDevice = 'with' | 'without' | 'unable'

/** The browser's own passkeys, for the states that try them for real. */
export const REAL_PASSKEY = passkey()

/** Every other state's: none, so the setup asks for a password. */
export const hidePasskey = () => setPasskey({ ...REAL_PASSKEY, available: async () => 'hidden', registered: async () => null })

/** What the stand-in's passkey does. `kind`: what it is made on, once there is one; `register`:
 * makes it, or refuses it as a passkey that gives no secret does; `unlock`: opens the vault, waits
 * as an open prompt does, or fails as another passkey does. */
export interface PasskeyAnswers {
  kind?: PasskeyKind
  register?: 'makes' | 'refuses'
  unlock?: 'opens' | 'waits' | 'fails'
}

/** The stand-in for `device`. */
export function standInPasskey(device: PasskeyDevice, answers: PasskeyAnswers = {}): Passkey {
  const kind = answers.kind ?? 'platform'
  let made: PasskeyRecord | null = device === 'with' ? { kind } : null
  return {
    available: async () => (device === 'unable' ? 'no' : 'yes'),
    registered: async () => made,
    register: async (db, password) => {
      if (device === 'unable' || answers.register === 'refuses') throw new Error(PASSKEY_ERRORS.refused)
      // at the setup the vault is made under the stand-in's secret; from Settings the password is
      // checked (WrongPassword) and the vault put under it
      if (vaultView(db).status === 'none') await createVault(db, PASSWORD, 1)
      else await changePassword(db, password ?? '', PASSWORD)
      made = { kind }
      return made
    },
    unlock: async (db) => {
      if (answers.unlock === 'waits') return new Promise<boolean>(() => {})
      if (!made || answers.unlock === 'fails') throw new Error(PASSKEY_ERRORS.failed)
      await unlock(db, PASSWORD)
      return true
    },
    confirm: async (_db, signal) => {
      if (answers.unlock === 'waits') return new Promise<boolean>((done) => signal?.addEventListener('abort', () => done(false)))
      if (!made || answers.unlock === 'fails') throw new Error(PASSKEY_ERRORS.unconfirmed)
      return true
    },
  }
}

/** A seed's step: the stand-in for `device` in the stub's place, before the app opens. */
export const seedPasskey = (device: PasskeyDevice, answers?: PasskeyAnswers) => setPasskey(standInPasskey(device, answers))
