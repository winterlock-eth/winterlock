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
import { type PasskeyVault, changePassword, changeToPassword, createPasskeyVault, createVault, isPasskeySecret, openForPassword, unlock, unlockWithPasskey, vaultRecord, vaultView } from '../lib/vault'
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
    toPassword: async (db, signal) => {
      if (answers.unlock === 'waits') return new Promise<null>((done) => signal?.addEventListener('abort', () => done(null)))
      if (!made || answers.unlock === 'fails') throw new Error(PASSKEY_ERRORS.unchanged)
      return async (password, again) => {
        await changePassword(db, PASSWORD, password, again)
        made = null
      }
    },
  }
}

/** The sample wallet with a passkey as its lock in the vault itself, where password() (play/world.ts)
 * gives it the sample password: its screens then say and ask what a passkey's wallet does. The
 * passkey answers with a secret of this page's, at once; `closes`: its prompt is closed each time. */
export async function lockWithPasskey(db: IDBDatabase, closes = false) {
  const secret = () => new Uint8Array(32).fill(7)
  await createPasskeyVault(db, { id: '0x01', transports: ['internal'], kind: 'platform' }, crypto.getRandomValues(new Uint8Array(32)), secret())
  const kept = async (at: IDBDatabase) => {
    const rec = await vaultRecord(at)
    if (rec?.kdf !== 'WebAuthn-PRF') throw new Error('No passkey is set in this browser.')
    return rec as PasskeyVault
  }
  setPasskey({
    ...standInPasskey('without'),
    registered: async (at) => ((await vaultRecord(at))?.kdf === 'WebAuthn-PRF' ? { kind: 'platform' } : null),
    unlock: async (at) => !closes && (await unlockWithPasskey(at, await kept(at), secret())) === 'opened',
    confirm: async (at) => !closes && (await isPasskeySecret(at, await kept(at), secret())),
    toPassword: async (at) => {
      const opened = closes ? null : await openForPassword(at, await kept(at), secret())
      return opened && ((password, again) => changeToPassword(at, opened, password, again))
    },
  })
}

/** A seed's step: the stand-in for `device` in the stub's place, before the app opens. */
export const seedPasskey = (device: PasskeyDevice, answers?: PasskeyAnswers) => setPasskey(standInPasskey(device, answers))
