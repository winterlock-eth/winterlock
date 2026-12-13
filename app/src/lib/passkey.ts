// Unlocking with a passkey, a choice next to the password (#114): what the screens ask of a
// passkey, and what the app has until the WebAuthn code is written, a stub that has no passkey
// and offers none.
//
// The passkey only unlocks. WebAuthn's PRF extension gives a secret from the passkey; through HKDF
// that secret wraps the vault's main key (lib/vault.ts) a second time, so the main key opens with
// the passkey or with the password. Signing stays with the hash-based keys. The password stays: it
// is set first, it is always on the lock screen, and it is the way back if the passkey is lost.
// A passkey that gives no PRF secret is refused: a "user verified" answer carries no secret, so it
// never unlocks.

/** What this browser can do with a passkey here. `yes`: make one that keeps a secret (PRF) and
 * unlock with it; `no`: it can't keep the keys safe with one (no PRF), which Settings says;
 * `hidden`: no screen shows a passkey, as this build has no passkey code yet (the stub), or the
 * browser can't make one for the extension's own origin (Firefox, until bug 1693562 lands). */
export type Availability = 'yes' | 'no' | 'hidden'

/** What a passkey was made on, as the browser said when it was made: `platform`, this device's own
 * authenticator (Touch ID on a Mac, Windows Hello: authenticatorAttachment "platform"); `phone`,
 * a phone over the hybrid transport (QR); `security-key`, a key over USB, NFC or Bluetooth;
 * `other`, anything else (a password manager on another system, or not told). */
export type PasskeyKind = 'platform' | 'phone' | 'security-key' | 'other'

/** The passkey set up for this browser's keys. */
export interface PasskeyRecord {
  kind: PasskeyKind
}

/** What the screens ask of a passkey. `register` and `unlock` show the browser's own passkey
 * prompt; neither starts by itself. */
export interface Passkey {
  /** whether this browser can unlock with a passkey */
  available(): Promise<Availability>
  /** the passkey set up for this browser's keys, if there is one */
  registered(db: IDBDatabase): Promise<PasskeyRecord | null>
  /** makes a passkey and keeps the main key wrapped by its secret, beside the password's copy;
   * only while unlocked. `password`: checked first, from Settings; at the end of the setup it has
   * just been typed and isn't asked again. A passkey that gives no secret is refused
   * (PASSKEY_ERRORS.refused). */
  register(db: IDBDatabase, password?: string): Promise<PasskeyRecord>
  /** asks for the passkey and opens the vault with its secret, as the password's unlock does;
   * false where the person closed the prompt, which is no error */
  unlock(db: IDBDatabase): Promise<boolean>
  /** deletes the main key's copy that the passkey wraps, with no password: it only takes a way in
   * away. The password's copy stays, and the passkey itself stays where it was saved. */
  remove(db: IDBDatabase): Promise<void>
}

/** What a passkey's failures say. */
export const PASSKEY_ERRORS = {
  /** at register: the passkey gave no secret */
  refused: 'This passkey can’t unlock Winterlock. Choose another place to save it, or keep using your password.',
  /** at unlock: no secret, or not this passkey's */
  failed: 'Your passkey didn’t unlock Winterlock. Use your password.',
  /** at unlock: the passkey is right, its copy of the main key isn't */
  damaged: 'The passkey is right, but its copy of the key is damaged. Use your password, then set up the passkey again.',
}

const NOT_BUILT = 'Unlocking with a passkey isn’t built yet: use your password.'

// ---- The WebAuthn PRF code goes here --------------------------------------------------------
// Until it is written, every answer is "hidden": the lock asks for the password only, the setup
// offers no passkey, and Settings shows nothing of one. What each part is to do:
//   available   Chromium, the PRF extension not refused by getClientCapabilities(), a password set;
//               "hidden" on Firefox;
//   registered  the setting vault:passkey: its credential id, transports, attachment, salt, check
//               and the main key's copy;
//   register    navigator.credentials.create with the extension's own origin as the relying
//               party and prf.eval at create; with no secret back (prf.enabled false, or no output
//               from one get) it stores nothing and throws PASSKEY_ERRORS.refused; the secret
//               through HKDF wraps the main key, opened again and compared before vault:passkey is
//               written;
//   unlock      navigator.credentials.get with that credential and salt; a closed prompt answers
//               false, no secret throws PASSKEY_ERRORS.failed; the same key unwraps the main key,
//               then held as the password's unlock holds it, so the auto-lock and the other pages
//               don't change;
//   remove      vault:passkey deleted.
// What to check first is in #114: the side panel's prompts, the password managers that take over
// WebAuthn, and the threat model's paragraph for lib/vault.ts.
const UNBUILT: Passkey = {
  available: async () => 'hidden',
  registered: async () => null,
  register: async () => {
    throw new Error(NOT_BUILT)
  },
  unlock: async () => {
    throw new Error(NOT_BUILT)
  },
  remove: async () => {},
}

let current: Passkey = UNBUILT
/** What `current` last answered to available(), for what must know it at once: the setup's step
 * bar, which counts the offer's step only where the offer shows. */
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

/** Whether to offer a passkey now: this browser can keep one, and none is set up yet. */
export async function canOffer(db: IDBDatabase): Promise<boolean> {
  return (await current.available()) === 'yes' && !(await current.registered(db))
}
