// Unlocking with a passkey (#114): what the screens ask of a passkey, and the browser's own passkeys
// behind it (WEBAUTHN).
//
// One way to unlock, chosen at the setup: a password or a passkey, never both. Chosen, the passkey
// is the only lock. WebAuthn's PRF extension gives a secret from the passkey, and through HKDF that
// secret wraps the vault's main key (lib/vault.ts) directly, in the password's place: no password
// is set. Signing stays with the hash-based keys. A passkey that gives no PRF secret is refused,
// and nothing falls back to a check without a secret: a "user verified" answer carries none, so it
// never unlocks. Lost, the passkey leaves this browser's keys closed for good: the way on is the
// one a forgotten password has (screens/lock.tsx, "Can't unlock?") — deleting this browser's keys
// and starting a new wallet in NO_BACKUP builds (lib/flat-networks.ts, flatBuild), or setting this
// browser up again from the manager key where one exists. Settings puts a passkey in the password's
// place, and a password in the passkey's once the passkey has answered (screens/security.tsx).
//
// With a passkey as the lock, it also confirms what the wallet signs, in the place of the hold, and
// of a message's Sign (ui.tsx, HoldButton's `signs`, SignButton): the same secret, checked against the record, not a mere "user
// verified". It is a consent: the keys are already open in this page, as while a password holds them.

import { bytesToHex, hexToBytes } from 'viem'
import { type PasskeyCredential, changeToPasskey, changeToPassword, checkPassword, createPasskeyVault, isPasskeySecret, openForPassword, unlockWithPasskey, vaultRecord } from './vault'

/** What this browser can do with a passkey here. `yes`: make one that keeps a secret (PRF) and
 * lock the keys with it; `no`: it can't keep the keys safe with one (no PRF), which Settings says;
 * `hidden`: no screen shows a passkey, as this browser has none or can't make one for the
 * extension's own origin (Firefox, until bug 1693562 lands). */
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

/** What the screens ask of a passkey. `register` and `unlock` show the browser's own
 * passkey prompt; none starts by itself. */
export interface Passkey {
  /** whether this browser can lock its keys with a passkey */
  available(): Promise<Availability>
  /** the passkey that locks this browser's keys, where it is the way chosen; null where the password
   * is */
  registered(db: IDBDatabase): Promise<PasskeyRecord | null>
  /** makes a passkey and makes it the lock: its secret wraps the main key directly. At the setup,
   * where no vault is set yet: a new main key, wrapped by the passkey alone, as createVault makes
   * one under a password. With `password`, the one in use (WrongPassword before any prompt): the
   * passkey takes its place, for the same keys. Null where the person closed the prompt: no error,
   * and nothing changes. A passkey that gives no secret is refused
   * (PASSKEY_ERRORS.refused), and nothing is stored. */
  register(db: IDBDatabase, password?: string): Promise<PasskeyRecord | null>
  /** asks for the passkey and opens the vault with its secret, as the password's unlock does;
   * false where the person closed the prompt, which is no error */
  unlock(db: IDBDatabase): Promise<boolean>
  /** asks for the passkey to confirm what the wallet is about to sign: true only with the secret of
   * the passkey that locks this browser, the wallet still open; false where the prompt was closed,
   * by the person or by `signal` */
  confirm(db: IDBDatabase, signal?: AbortSignal): Promise<boolean>
  /** asks for the passkey to put a password in its place; what does so, once a new one is typed
   * (both, checked as at the setup), or null where the prompt was closed. Nothing changes until it
   * is called, and the passkey stays the lock if it fails. */
  toPassword(db: IDBDatabase, signal?: AbortSignal): Promise<ToPassword | null>
}

export type ToPassword = (password: string, again: string) => Promise<void>

/** What a passkey's failures say. */
export const PASSKEY_ERRORS = {
  /** at register: the passkey gave no secret */
  refused: 'This passkey can’t keep your keys safe. Choose another place to save it, or use a password.',
  /** at register: made, but the second prompt, for its secret, was closed */
  unanswered: 'The passkey was made, but it didn’t answer. Try again, or use a password.',
  /** at unlock: no secret, or not this passkey's */
  failed: 'That passkey didn’t unlock Winterlock. Try again with the one you set up for it.',
  /** at a confirmation: no secret, or not this passkey's */
  unconfirmed: 'That passkey didn’t confirm it, so nothing was signed. Try again with the one you set up for Winterlock.',
  /** at a new password in its place: no secret, or not this passkey's */
  unchanged: 'That passkey isn’t the one that locks Winterlock, so nothing was changed. Try again with the one you set up for it.',
  /** at unlock: the passkey is right, its copy of the main key isn't */
  damaged: 'The passkey is right, but the copy of the key it opens is damaged. See “Can’t unlock?”.',
}

const bytesOf = (h: `0x${string}`) => hexToBytes(h) as Uint8Array<ArrayBuffer>
const rand = (n: number) => crypto.getRandomValues(new Uint8Array(n))

/** What `ask` answers, or null where the person closed the prompt (or it ran out of time): the
 * browser says NotAllowedError for each. */
async function prompt<T>(ask: () => Promise<T>): Promise<T | null> {
  try {
    return await ask()
  } catch (e) {
    if (e instanceof DOMException && (e.name === 'NotAllowedError' || e.name === 'AbortError')) return null
    throw e
  }
}

/** The passkey's secret for the salt it was asked with, where it gave one. */
function secretOf(c: PublicKeyCredential): Uint8Array | null {
  const first = c.getClientExtensionResults().prf?.results?.first
  if (!first) return null
  const bytes = ArrayBuffer.isView(first) ? new Uint8Array(first.buffer, first.byteOffset, first.byteLength) : new Uint8Array(first)
  return bytes.length === 32 ? bytes : null
}

/** Asks the passkey for its secret for `salt`; null where the prompt was closed. */
const askSecret = (p: PasskeyCredential, salt: Uint8Array<ArrayBuffer>, signal?: AbortSignal) =>
  prompt(async () => {
    const got = (await navigator.credentials.get({
      signal,
      publicKey: {
        // no server checks the answer: what counts is the secret, which opens the main key or doesn't
        challenge: rand(32),
        allowCredentials: [{ type: 'public-key', id: bytesOf(p.id), transports: p.transports as AuthenticatorTransport[] }],
        userVerification: 'required',
        // `eval`, not `evalByCredential`, which some password managers fail on
        extensions: { prf: { eval: { first: salt } } },
      },
    })) as PublicKeyCredential
    return { secret: secretOf(got) }
  })

/** What a passkey was made on, from what the browser said as it was made. */
export function kindOf(attachment: string | null, transports: string[]): PasskeyKind {
  if (attachment === 'platform') return 'platform'
  if (transports.some((t) => t === 'usb' || t === 'nfc' || t === 'ble' || t === 'smart-card')) return 'security-key'
  return transports.includes('hybrid') ? 'phone' : 'other'
}

/** The browser's own passkeys, through WebAuthn. The passkey belongs to the page's own origin (no
 * rp.id is named): for the extension, chrome-extension:// and its id, which no site can ask for. Its
 * key pair is never used: signing stays with the hash-based keys. */
const WEBAUTHN: Passkey = {
  available: async () => {
    // Firefox lets no extension page make a passkey for its own origin (bug 1693562)
    if (typeof PublicKeyCredential === 'undefined' || !globalThis.isSecureContext || location.protocol === 'moz-extension:') return 'hidden'
    // a browser that can't say is asked all the same: only a passkey's own answer settles it
    const can: Record<string, boolean | undefined> = (await PublicKeyCredential.getClientCapabilities?.().catch(() => undefined)) ?? {}
    return can['extension:prf'] === false ? 'no' : 'yes'
  },
  registered: async (db) => {
    const rec = await vaultRecord(db)
    return rec?.kdf === 'WebAuthn-PRF' ? { kind: rec.passkey.kind } : null
  },
  register: async (db, password) => {
    if (password !== undefined) await checkPassword(db, password)
    else if (await vaultRecord(db)) throw new Error('This browser’s keys have a lock already. Reload this page.')
    const salt = rand(32)
    // told apart from an older wallet's in the person's list of passkeys by its day
    const name = `Winterlock, ${new Date().toLocaleDateString('en-GB', { day: 'numeric', month: 'short', year: 'numeric' })}`
    const made = await prompt(async () => (await navigator.credentials.create({
      publicKey: {
        challenge: rand(32),
        rp: { name: 'Winterlock' },
        user: { id: rand(32), name, displayName: name },
        pubKeyCredParams: [{ type: 'public-key', alg: -7 }, { type: 'public-key', alg: -257 }],
        authenticatorSelection: { userVerification: 'required', residentKey: 'discouraged' },
        attestation: 'none',
        // the salt already here: some give a secret later only if they were asked for one as they were made
        extensions: { prf: { eval: { first: salt } } },
      },
    })) as PublicKeyCredential)
    if (!made) return null
    const transports = (made.response as AuthenticatorAttestationResponse).getTransports?.() ?? []
    const credential: PasskeyCredential = { id: bytesToHex(new Uint8Array(made.rawId)), transports, kind: kindOf(made.authenticatorAttachment, transports) }
    let secret = secretOf(made)
    if (!secret) {
      if (!made.getClientExtensionResults().prf?.enabled) throw new Error(PASSKEY_ERRORS.refused)
      // it keeps a secret and gives it only when it is asked again
      const asked = await askSecret(credential, salt)
      if (!asked) throw new Error(PASSKEY_ERRORS.unanswered)
      secret = asked.secret
      if (!secret) throw new Error(PASSKEY_ERRORS.refused)
    }
    try {
      await (password === undefined ? createPasskeyVault(db, credential, salt, secret) : changeToPasskey(db, password, credential, salt, secret))
    } finally {
      secret.fill(0)
    }
    return { kind: credential.kind }
  },
  unlock: async (db) => {
    const rec = await vaultRecord(db)
    if (rec?.kdf !== 'WebAuthn-PRF') throw new Error('No passkey is set in this browser.')
    const asked = await askSecret(rec.passkey, bytesOf(rec.salt))
    if (!asked) return false
    if (!asked.secret) throw new Error(PASSKEY_ERRORS.failed)
    try {
      const got = await unlockWithPasskey(db, rec, asked.secret)
      if (got !== 'opened') throw new Error(got === 'damaged' ? PASSKEY_ERRORS.damaged : PASSKEY_ERRORS.failed)
    } finally {
      asked.secret.fill(0)
    }
    return true
  },
  confirm: async (db, signal) => {
    const rec = await vaultRecord(db)
    if (rec?.kdf !== 'WebAuthn-PRF') throw new Error('No passkey is set in this browser.')
    const asked = await askSecret(rec.passkey, bytesOf(rec.salt), signal)
    if (!asked) return false
    const ok = !!asked.secret && (await isPasskeySecret(db, rec, asked.secret))
    asked.secret?.fill(0)
    if (!ok) throw new Error(PASSKEY_ERRORS.unconfirmed)
    return !signal?.aborted
  },
  toPassword: async (db, signal) => {
    const rec = await vaultRecord(db)
    if (rec?.kdf !== 'WebAuthn-PRF') throw new Error('No passkey is set in this browser.')
    const asked = await askSecret(rec.passkey, bytesOf(rec.salt), signal)
    if (!asked) return null
    const opened = asked.secret && (await openForPassword(db, rec, asked.secret))
    asked.secret?.fill(0)
    if (!opened) throw new Error(PASSKEY_ERRORS.unchanged)
    return signal?.aborted ? null : (password, again) => changeToPassword(db, opened, password, again)
  },
}

let current: Passkey = WEBAUTHN
/** What `current` last answered to available(), for what must know it at once: the setup's first
 * screen, which asks how to lock this browser only where a passkey is offered, and its step bar. */
let known: Availability = 'hidden'

/** The passkey the screens use: the browser's, unless the play page put its stand-in in place. */
export const passkey = (): Passkey => current

/** Puts `p` in its place (the play page's stand-in, play/passkey.ts), and reads what it can do for
 * offersPasskey. */
export function setPasskey(p: Passkey) {
  current = p
  known = 'hidden'
  p.available().then(
    (a) => current === p && (known = a),
    () => {},
  )
}

/** Reads what this browser can do, for offersPasskey: before the wallet's first screen, so the setup
 * never changes from a password to the choice while someone types. Never fails. */
export async function readPasskey(): Promise<void> {
  const p = current
  const a = await p.available().catch((): Availability => 'hidden')
  if (current === p) known = a
}

/** Whether the setup offers a passkey in this browser, as far as is known now. */
export const offersPasskey = (): boolean => known === 'yes'
