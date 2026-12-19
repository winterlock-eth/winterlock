// Unlocking with a passkey (#114): what the screens ask of a passkey, and what the app has until the
// WebAuthn code is written, a stub that has no passkey and offers none.
//
// One way to unlock, chosen at the setup: a password or a passkey, never both. Chosen, the passkey
// is the only lock. WebAuthn's PRF extension gives a secret from the passkey, and through HKDF that
// secret wraps the vault's main key (lib/vault.ts) directly, in the password's place: no password
// is set. Signing stays with the hash-based keys. A passkey that gives no PRF secret is refused,
// and nothing falls back to a check without a secret: a "user verified" answer carries none, so it
// never unlocks. Lost, the passkey leaves this browser's keys closed for good: the way on is the
// one a forgotten password has, this browser set up again from the manager key (screens/lock.tsx,
// "Can't unlock?"). Settings switches from one way to the other, the new lock set before the old
// one goes.

/** What this browser can do with a passkey here. `yes`: make one that keeps a secret (PRF) and
 * lock the keys with it; `no`: it can't keep the keys safe with one (no PRF), which Settings says;
 * `hidden`: no screen shows a passkey, as this build has no passkey code yet (the stub), or the
 * browser can't make one for the extension's own origin (Firefox, until bug 1693562 lands). */
export type Availability = 'yes' | 'no' | 'hidden'

/** What a passkey was made on, as the browser said when it was made: `platform`, this device's own
 * authenticator (Touch ID on a Mac, Windows Hello: authenticatorAttachment "platform"); `phone`,
 * a phone over the hybrid transport (QR); `security-key`, a key over USB, NFC or Bluetooth;
 * `other`, anything else (a password manager on another system, or not told). */
export type PasskeyKind = 'platform' | 'phone' | 'security-key' | 'other'

/** The passkey that locks this browser's keys. */
export interface PasskeyRecord {
  kind: PasskeyKind
}

/** What the screens ask of a passkey. `register`, `unlock` and `remove` show the browser's own
 * passkey prompt; none starts by itself. */
export interface Passkey {
  /** whether this browser can lock its keys with a passkey */
  available(): Promise<Availability>
  /** the passkey that locks this browser's keys, where it is the way chosen; null where the password
   * is */
  registered(db: IDBDatabase): Promise<PasskeyRecord | null>
  /** makes a passkey and makes it the lock: its secret wraps the main key directly. At the setup,
   * where no vault is set yet: a new main key, wrapped by the passkey alone, as createVault makes
   * one under a password. From Settings, while unlocked, a switch from the password: `password`
   * checked first, then the main key wrapped by the passkey, opened again and compared, and only
   * then the password's record deleted. Null where the person closed the prompt: no error, and
   * nothing changes. A passkey that gives no secret is refused (PASSKEY_ERRORS.refused), and
   * nothing is stored. */
  register(db: IDBDatabase, password?: string): Promise<PasskeyRecord | null>
  /** asks for the passkey and opens the vault with its secret, as the password's unlock does;
   * false where the person closed the prompt, which is no error */
  unlock(db: IDBDatabase): Promise<boolean>
  /** switches to a password, from Settings while unlocked: asks for the passkey first, so that
   * whoever uses an unlocked browser can't put a lock of their own on it; then `password` wraps the
   * main key (the password's record, as createVault writes it), and only then the passkey's copy is
   * deleted. The passkey itself stays where it was saved. False where the person closed the
   * prompt: nothing changes. */
  remove(db: IDBDatabase, password: string): Promise<boolean>
}

/** What a passkey's failures say. */
export const PASSKEY_ERRORS = {
  /** at register: the passkey gave no secret */
  refused: 'This passkey can’t keep your keys safe. Choose another place to save it, or use a password.',
  /** at unlock: no secret, or not this passkey's */
  failed: 'That passkey didn’t unlock Winterlock. Try again with the one you set up for it.',
  /** at unlock: the passkey is right, its copy of the main key isn't */
  damaged: 'The passkey is right, but the copy of the key it opens is damaged. See “Can’t unlock?”.',
}

const NOT_BUILT = 'Unlocking with a passkey isn’t built yet: use your password.'

// ---- The WebAuthn PRF code goes here --------------------------------------------------------
// Until it is written, every answer is "hidden": the setup asks for a password only, the lock asks
// for the password only, and Settings shows nothing of a passkey. What each part is to do:
//   available   Chromium, the PRF extension not refused by getClientCapabilities(); "hidden" on
//               Firefox;
//   registered  the setting vault:passkey: its credential id, transports, attachment, salt, check
//               and the main key wrapped by its secret;
//   register    navigator.credentials.create with the extension's own origin as the relying
//               party and prf.eval at create; with no secret back (prf.enabled false, or no output
//               from one get) it stores nothing and throws PASSKEY_ERRORS.refused; the secret
//               through HKDF wraps the main key directly (at the setup a new one), opened again and
//               compared before vault:passkey is written; from Settings the password's record goes
//               only then;
//   unlock      navigator.credentials.get with that credential and salt; a closed prompt answers
//               false, no secret throws PASSKEY_ERRORS.failed; the same key unwraps the main key,
//               then held as the password's unlock holds it, so the auto-lock and the other pages
//               don't change;
//   remove      a get first, its secret opening the passkey's copy; then the password's record
//               written as createVault writes it; then vault:passkey deleted.
// lib/vault.ts then reads vault:passkey where it reads the password's record today, for the
// status, the lock and the auto-lock. What to check first is in #114: the side panel's prompts,
// the password managers that take over WebAuthn, and the threat model's paragraph for
// lib/vault.ts.
const UNBUILT: Passkey = {
  available: async () => 'hidden',
  registered: async () => null,
  register: async () => {
    throw new Error(NOT_BUILT)
  },
  unlock: async () => {
    throw new Error(NOT_BUILT)
  },
  remove: async () => {
    throw new Error(NOT_BUILT)
  },
}

let current: Passkey = UNBUILT
/** What `current` last answered to available(), for what must know it at once: the setup's first
 * screen, which asks how to lock this browser only where a passkey is offered, and its step bar. */
let known: Availability = 'hidden'

/** The passkey the screens use: the stub above, unless the play page put its stand-in in place. */
export const passkey = (): Passkey => current

/** Puts `p` in the stub's place (the play page's stand-in, play/passkey.ts), and reads what it can
 * do for offersPasskey. */
export function setPasskey(p: Passkey) {
  current = p
  known = 'hidden'
  p.available().then(
    (a) => current === p && (known = a),
    () => {},
  )
}

/** Whether the setup offers a passkey in this browser, as far as is known now. */
export const offersPasskey = (): boolean => known === 'yes'
