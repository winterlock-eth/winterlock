// Password protection for local keys. Never adopt plaintext signing material.
//
// The crypto. One random main key (AES-GCM-256) seals the secrets. The password wraps it:
// PBKDF2-SHA-256 over the password (NFC) with a random 16-byte salt and ITERATIONS rounds gives 32
// bytes (one block: an attacker and the browser each run the rounds once per guess). HKDF-SHA-256
// expands them into an AES-GCM key that wraps the main key and a check value, kept so that a wrong
// password is told apart from a damaged record. The record (setting
// 'vault') holds the salt, the count, the check value and the wrapped key. A new password wraps the
// same main key again: no other record changes. WebCrypto only (no new dependency); AES and the
// hashes are symmetric, so no elliptic curve is involved.
//
// Or a passkey is the lock, in the password's place (#114; lib/passkey.ts), never beside it, chosen
// at the setup or later in Settings, which also puts a password back in its place: the same record 'vault' then holds the passkey's id, the salt it is asked with and the
// main key wrapped under the 32-byte secret the passkey answers that salt with (WebAuthn's PRF).
// HKDF expands the secret as it does the password's bits, under labels of its own, and the wrapped
// key is bound to the passkey's id. The secret is never kept. What that rests on: whoever has a copy
// of this browser's files and can use the passkey opens the keys. A passkey that syncs is as safe as
// the account that syncs it, whose encryption in transit may rest on elliptic curves or RSA.
//
// While unlocked, the main key is in this page's memory, as a CryptoKey that can't be exported. In the
// extension it is also in storage.session: memory only, cleared when the browser closes, and not
// given to content scripts (Chrome's default access, TRUSTED_CONTEXTS, which the extension never
// changes; content.js doesn't use storage). So the side panel can close and open again, and a site's
// request can open it, without the password until the auto-lock. Any page of the extension can read
// it there, as it can read the keys' records. In the web app (development and tests), page memory
// only: a reload locks.
//
// Auto-lock: after `autoLock` minutes without the member's input in the app (a click or a key), the
// key is dropped everywhere. A site's request isn't the member's input and doesn't keep it unlocked.
// While no page of the extension is open, an alarm (the alarms permission) wakes background.js when
// the lock is due, and it drops the key from storage.session: counted from the input time kept
// there, which touch() keeps at most every 30 s, so up to 30 s after the deadline, never before it.
// A page that opens checks the deadline too.
//
// Not protected: anything that runs in this browser while it is unlocked (malware, a page of this
// extension that is compromised) can use the keys. The password protects a copy of the profile's
// files, and the keys of a browser someone uses while it is locked.
import { bytesToHex } from 'viem'
import { get, putSetting, setting, wipe, writeStrict } from './db'
import { ext } from './extension'
import { dropChosen } from './last-known'
import { clearKey, dropKey, fromHex, isLocked, keyOf, plainSecrets, setKey } from './sealed'

type Hex = `0x${string}`

/** PBKDF2's rounds for a new password. */
export const ITERATIONS = 600_000
/** The shortest password taken. */
export const MIN_LENGTH = 8
/** Auto-lock after this many minutes without input, unless the member chose otherwise; 0: only when
 * the browser closes. */
export const AUTO_LOCK_DEFAULT = 60
export const AUTO_LOCK_CHOICES = [10, 60, 480, 0] as const

const RECORD = 'vault'
const AUTO_LOCK = 'vault:autoLock'
const CHECK_LABEL = 'winterlock/vault/check/v1'
const KEK_LABEL = 'winterlock/vault/wrap/v1'
const WRAP_AAD = 'winterlock/vault/main-key/v1'

interface Wrapped {
  v: 1
  salt: Hex
  check: Hex
  iv: Hex
  wrapped: Hex
  at: number
}

export interface PasswordVault extends Wrapped {
  kdf: 'PBKDF2-SHA-256'
  iterations: number
}

/** The passkey that is the lock, as lib/passkey.ts made it: its credential id, how the browser
 * reaches it, and what it was made on. */
export interface PasskeyCredential {
  id: Hex
  transports: string[]
  kind: 'platform' | 'phone' | 'security-key' | 'other'
}

export interface PasskeyVault extends Wrapped {
  kdf: 'WebAuthn-PRF'
  passkey: PasskeyCredential
}

/** The one lock of this browser's keys. */
export type VaultRecord = PasswordVault | PasskeyVault

export class WrongPassword extends Error {
  constructor() {
    super('That password is wrong.')
  }
}

const enc = new TextEncoder()
const rand = (n: number) => crypto.getRandomValues(new Uint8Array(n))

// --- the password ---

async function derive(password: string, salt: Uint8Array<ArrayBuffer>, iterations: number): Promise<{ kek: CryptoKey; check: Hex }> {
  const pw = enc.encode(password.normalize('NFC'))
  const base = await crypto.subtle.importKey('raw', pw, 'PBKDF2', false, ['deriveBits'])
  pw.fill(0)
  const bits = new Uint8Array(await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt, iterations }, base, 256))
  return expandBits(bits, KEK_LABEL, CHECK_LABEL)
}

/** The wrapping key and the check value from 32 secret bytes, which are cleared. */
async function expandBits(bits: Uint8Array<ArrayBuffer>, kekLabel: string, checkLabel: string): Promise<{ kek: CryptoKey; check: Hex }> {
  const prk = await crypto.subtle.importKey('raw', bits, 'HKDF', false, ['deriveBits'])
  bits.fill(0)
  const expand = async (label: string) =>
    new Uint8Array(await crypto.subtle.deriveBits({ name: 'HKDF', hash: 'SHA-256', salt: new Uint8Array(0), info: enc.encode(label) }, prk, 256))
  const wrapping = await expand(kekLabel)
  const kek = await crypto.subtle.importKey('raw', wrapping, 'AES-GCM', false, ['encrypt', 'decrypt'])
  wrapping.fill(0)
  const check = bytesToHex(await expand(checkLabel))
  return { kek, check }
}

/** The main key, wrapped under the password: a new record. */
async function wrap(main: Uint8Array<ArrayBuffer>, password: string, iterations: number): Promise<PasswordVault> {
  const salt = rand(16)
  const { kek, check } = await derive(password, salt, iterations)
  const iv = rand(12)
  const wrapped = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv, additionalData: enc.encode(WRAP_AAD) }, kek, main))
  return { v: 1, kdf: 'PBKDF2-SHA-256', iterations, salt: bytesToHex(salt), check, iv: bytesToHex(iv), wrapped: bytesToHex(wrapped), at: Date.now() }
}

/** The main key's bytes from the record and the password: WrongPassword, or damage. */
async function unwrap(rec: PasswordVault, password: string): Promise<Uint8Array<ArrayBuffer>> {
  if (rec.v !== 1 || rec.kdf !== 'PBKDF2-SHA-256') throw new Error('This browser’s password record is of a version this app doesn’t know.')
  const { kek, check } = await derive(password, fromHex(rec.salt), rec.iterations)
  if (check !== rec.check) throw new WrongPassword()
  try {
    return new Uint8Array(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: fromHex(rec.iv), additionalData: enc.encode(WRAP_AAD) }, kek, fromHex(rec.wrapped)))
  } catch {
    throw new Error('The password is right, but the key it unlocks is damaged in this browser’s storage. Start again as for a forgotten password.')
  }
}

const importMain = (main: Uint8Array<ArrayBuffer>) => crypto.subtle.importKey('raw', main, 'AES-GCM', false, ['encrypt', 'decrypt'])

// --- the passkey ---

const PASSKEY_KEK_LABEL = 'winterlock/vault/passkey/wrap/v1'
const PASSKEY_CHECK_LABEL = 'winterlock/vault/passkey/check/v1'
const passkeyAad = (p: PasskeyCredential) => enc.encode(`${WRAP_AAD}/passkey/${p.id}`)

/** The passkey's secret for a record's salt, copied: the keys' bytes are cleared once used. */
function passkeyKeys(secret: Uint8Array): Promise<{ kek: CryptoKey; check: Hex }> {
  if (secret.length !== 32) throw new Error('A passkey’s secret has 32 bytes.')
  return expandBits(new Uint8Array(secret), PASSKEY_KEK_LABEL, PASSKEY_CHECK_LABEL)
}

const openPasskeyCopy = async (rec: PasskeyVault, kek: CryptoKey) =>
  new Uint8Array(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: fromHex(rec.iv), additionalData: passkeyAad(rec.passkey) }, kek, fromHex(rec.wrapped)))

/** The main key, wrapped under the passkey's `secret` for `salt`: a new record, opened again before
 * anyone writes it. */
async function wrapPasskey(main: Uint8Array<ArrayBuffer>, passkey: PasskeyCredential, salt: Uint8Array, secret: Uint8Array): Promise<PasskeyVault> {
  const { kek, check } = await passkeyKeys(secret)
  const iv = rand(12)
  const wrapped = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv, additionalData: passkeyAad(passkey) }, kek, main))
  const rec: PasskeyVault = { v: 1, kdf: 'WebAuthn-PRF', passkey, salt: bytesToHex(salt), check, iv: bytesToHex(iv), wrapped: bytesToHex(wrapped), at: Date.now() }
  const again = await openPasskeyCopy(rec, kek)
  const same = again.every((b, i) => b === main[i])
  again.fill(0)
  if (!same) throw new Error('The passkey’s copy of the key didn’t open again: nothing was saved.')
  return rec
}

/** What stops a new password: too short, or the two typed differ; null if nothing does. */
export type PasswordProblem = 'short' | 'differ'
export function newPasswordProblem(password: string, again?: string): PasswordProblem | null {
  if ([...password].length < MIN_LENGTH) return 'short'
  if (again !== undefined && password !== again) return 'differ'
  return null
}

/** Refuses a password too short to set. */
export function checkNewPassword(password: string, again?: string) {
  const p = newPasswordProblem(password, again)
  if (p === 'short') throw new Error(`Use at least ${MIN_LENGTH} characters: a copy of this browser’s files can be tried against your password without limit.`)
  if (p === 'differ') throw new Error('The two passwords differ.')
}

export async function vaultRecord(db: IDBDatabase): Promise<VaultRecord | undefined> {
  return (await setting<VaultRecord | null>(db, RECORD)) ?? undefined
}

// --- the unlocked key in this browser session (the extension's storage.session) ---

interface Kept {
  key: Hex
  /** the password record's salt when it was kept: another record (another password, or a profile
   * started again) doesn't take it */
  salt: Hex
}

const sessionArea = (): any => ext()?.storage?.session
const keptName = (db: IDBDatabase) => `winterlock-vault:${db.name}`
const activeName = (db: IDBDatabase) => `winterlock-vault-active:${db.name}`

async function keep(db: IDBDatabase, main: Uint8Array<ArrayBuffer>, rec: VaultRecord) {
  const s = sessionArea()
  if (!s) return
  const now = Date.now()
  await s.set({ [keptName(db)]: { key: bytesToHex(main), salt: rec.salt } satisfies Kept, [activeName(db)]: now })
  scheduleLock(db, now)
}

async function unkeep(db: IDBDatabase) {
  unscheduleLock(db)
  await sessionArea()
    ?.remove([keptName(db), activeName(db)])
    .catch(() => {})
}

// --- the lock on time while no page of the extension is open (background.js) ---

/** The alarm's name; background.js takes the database's name from it. */
export const LOCK_ALARM = 'winterlock-lock:'
const alarmName = (db: IDBDatabase) => `${LOCK_ALARM}${db.name}`
/** touch() keeps the input time at most this often: the alarm allows for it. */
const KEEP_EVERY = 30_000

/** Asks the browser to wake background.js when the auto-lock is due, counting from `active`, the
 * input time kept in storage.session; none for "only when the browser closes". */
function scheduleLock(db: IDBDatabase, active: number) {
  const alarms = sessionArea() && ext()?.alarms
  if (!alarms) return
  const m = autoLockOf(db)
  const asked = m > 0 ? alarms.create(alarmName(db), { when: active + m * 60_000 + KEEP_EVERY }) : alarms.clear(alarmName(db))
  Promise.resolve(asked).catch(() => {})
}

function unscheduleLock(db: IDBDatabase) {
  const alarms = sessionArea() && ext()?.alarms
  if (alarms) Promise.resolve(alarms.clear(alarmName(db))).catch(() => {})
}

// --- the state the screens follow ---

export type VaultStatus = 'none' | 'locked' | 'unlocked'
export interface VaultView {
  /** none: no lock yet; locked: set, its key not here; unlocked */
  status: VaultStatus
  /** the lock is a passkey, not a password */
  passkey?: true
  /** records still hold a secret in the clear (from before the password) */
  plain: boolean
}

const views = new WeakMap<IDBDatabase, VaultView>()
const watchers = new Set<() => void>()
const lastActive = new WeakMap<IDBDatabase, number>()
const lastKept = new WeakMap<IDBDatabase, number>()
const minutes = new WeakMap<IDBDatabase, number>()

export const vaultView = (db: IDBDatabase): VaultView => views.get(db) ?? { status: 'none', plain: false }

export function watchVault(f: () => void): () => void {
  watchers.add(f)
  return () => watchers.delete(f)
}

// Optional profile data can be cleared without importing the catalog's queue services here.
const deletionWatchers = new Set<(db: IDBDatabase) => Promise<void>>()
export function watchVaultDeletion(f: (db: IDBDatabase) => Promise<void>): () => void {
  deletionWatchers.add(f)
  return () => deletionWatchers.delete(f)
}

async function refresh(db: IDBDatabase): Promise<VaultView> {
  const rec = await vaultRecord(db)
  const status: VaultStatus = !rec ? 'none' : keyOf(db) ? 'unlocked' : 'locked'
  if (status === 'locked' && !isLocked(db)) dropKey(db)
  const v: VaultView = { status, plain: await hasPlainSecrets(db), ...(rec?.kdf === 'WebAuthn-PRF' ? { passkey: true } : {}) }
  views.set(db, v)
  for (const f of watchers) f()
  return v
}

async function useMain(db: IDBDatabase, main: Uint8Array<ArrayBuffer>, rec: VaultRecord) {
  setKey(db, await importMain(main))
  lastActive.set(db, Date.now())
  lastKept.set(db, Date.now())
  await keep(db, main, rec)
}

const watching = new WeakSet<IDBDatabase>()

export async function resumeVault(db: IDBDatabase): Promise<VaultView> {
  const rec = await vaultRecord(db)
  await loadAutoLock(db)
  if (rec && !keyOf(db)) {
    const s = sessionArea()
    const got = s ? await s.get([keptName(db), activeName(db)]).catch(() => ({})) : {}
    const kept = got?.[keptName(db)] as Kept | undefined
    const active = Number(got?.[activeName(db)] ?? 0)
    if (kept?.salt === rec.salt && !overdue(db, active, Date.now())) {
      const main = fromHex(kept.key)
      setKey(db, await importMain(main))
      main.fill(0)
      lastActive.set(db, active)
      lastKept.set(db, active)
      scheduleLock(db, active)
    } else {
      dropKey(db)
      if (kept) await unkeep(db)
    }
  }
  watchSession(db)
  return refresh(db)
}

/** Another page of the extension locked, unlocked or set a new password: this one follows. */
function watchSession(db: IDBDatabase) {
  const c = ext()
  if (!c?.storage?.onChanged || watching.has(db)) return
  watching.add(db)
  c.storage.onChanged.addListener((changes: Record<string, { oldValue?: unknown; newValue?: unknown }>, area: string) => {
    if (area !== 'session') return
    if (!(keptName(db) in changes)) return
    const now = changes[keptName(db)].newValue as Kept | undefined
    if (!now && keyOf(db)) {
      dropKey(db)
      refresh(db)
    } else if (now && !keyOf(db)) {
      resumeVault(db)
    } else if (now && now.salt !== (changes[keptName(db)].oldValue as Kept | undefined)?.salt) {
      // another lock for the same key: a passkey's asks before anything signs (ui.tsx)
      refresh(db)
    }
  })
}

// --- setting, unlocking, locking ---

/** Sets the first password, this browser's lock: a new main key, wrapped under it. */
export async function createVault(db: IDBDatabase, password: string, iterations = ITERATIONS): Promise<void> {
  checkNewPassword(password)
  const main = rand(32)
  try {
    const rec = await wrap(main, password, iterations)
    await addRecord(db, rec)
    await useMain(db, main, rec)
  } finally {
    main.fill(0)
  }
  await refresh(db)
}

/** Writes the first record. `add`: refused if another window set a lock meanwhile. */
async function addRecord(db: IDBDatabase, rec: VaultRecord): Promise<void> {
  await writeStrict(db, 'settings', [{ key: RECORD, value: rec }], 'add').catch(async (e) => {
    const there = await vaultRecord(db)
    if (there) throw new Error(`A ${there.kdf === 'WebAuthn-PRF' ? 'passkey' : 'password'} was set for this browser in another window just now. Reload this page, then unlock with that one.`)
    throw e
  })
}

/** Makes the passkey this browser's first lock: a new main key, wrapped under `secret`, what the
 * passkey answers `salt` with. */
export async function createPasskeyVault(db: IDBDatabase, passkey: PasskeyCredential, salt: Uint8Array, secret: Uint8Array): Promise<void> {
  const main = rand(32)
  try {
    const rec = await wrapPasskey(main, passkey, salt, secret)
    await addRecord(db, rec)
    await useMain(db, main, rec)
  } finally {
    main.fill(0)
  }
  await refresh(db)
}

/** Refuses a password that isn't this browser's (WrongPassword). */
export async function checkPassword(db: IDBDatabase, password: string): Promise<void> {
  const rec = await vaultRecord(db)
  if (rec?.kdf !== 'PBKDF2-SHA-256') throw new Error('No password is set in this browser.')
  ;(await unwrap(rec, password)).fill(0)
}

/** Puts the passkey in the password's place, for the same main key: from then on the password opens
 * nothing here. */
export async function changeToPasskey(db: IDBDatabase, password: string, passkey: PasskeyCredential, salt: Uint8Array, secret: Uint8Array): Promise<void> {
  const rec = await vaultRecord(db)
  if (rec?.kdf !== 'PBKDF2-SHA-256') throw new Error('No password is set in this browser.')
  const main = await unwrap(rec, password)
  try {
    const now = await wrapPasskey(main, passkey, salt, secret)
    await swapRecord(db, rec, now)
    if (keyOf(db)) await keep(db, main, now)
  } finally {
    main.fill(0)
  }
  await refresh(db)
}

/** What the passkey's answer opens for a new password: the record its prompt was asked for and the
 * key that opens its copy of the main key. Held by the screen that asks for the password, in memory;
 * the key can't be exported. */
export interface PasskeyOpened {
  rec: PasskeyVault
  kek: CryptoKey
}

/** `secret` as the passkey's that locks this browser, `rec`, for a new password in its place; null
 * where it isn't, or the wallet isn't open under it. */
export async function openForPassword(db: IDBDatabase, rec: PasskeyVault, secret: Uint8Array): Promise<PasskeyOpened | null> {
  if (!(await isPasskeySecret(db, rec, secret))) return null
  return { rec, kek: (await passkeyKeys(secret)).kek }
}

/** Puts a password in the passkey's place, for the same main key: from then on the passkey opens
 * nothing here. The password's record is opened again with the password before it is written, and it
 * takes the passkey's place in one transaction: stopped at any point, the browser has the one lock
 * or the other, whole. */
export async function changeToPassword(db: IDBDatabase, { rec, kek }: PasskeyOpened, password: string, again?: string, iterations = ITERATIONS): Promise<void> {
  checkNewPassword(password, again)
  const main = await openPasskeyCopy(rec, kek).catch(() => {
    throw new Error('The copy of the key your passkey opens is damaged: nothing was changed.')
  })
  try {
    const now = await wrap(main, password, iterations)
    const opened = await unwrap(now, password)
    const same = opened.every((b, i) => b === main[i])
    opened.fill(0)
    if (!same) throw new Error('The password didn’t open the key again: nothing was changed.')
    if (!keyOf(db)) throw new Error('Winterlock locked in the meantime: nothing was changed.')
    await swapRecord(db, rec, now)
    if (keyOf(db)) await keep(db, main, now)
  } finally {
    main.fill(0)
  }
  await refresh(db)
}

/** Whether `secret` is the passkey's that locks this browser, `rec`, and the wallet is still open
 * under it: what a confirmation with the passkey rests on (ui.tsx, HoldButton's `signs`). */
export async function isPasskeySecret(db: IDBDatabase, rec: PasskeyVault, secret: Uint8Array): Promise<boolean> {
  const { check } = await passkeyKeys(secret)
  return check === rec.check && (await vaultRecord(db))?.salt === rec.salt && !!keyOf(db)
}

/** Unlocks with the passkey's secret for `rec`, the record its prompt was opened for: `wrong` where
 * it isn't that passkey's, or the lock changed while the prompt was open; `damaged` where it is, and
 * the copy of the main key doesn't open. */
export async function unlockWithPasskey(db: IDBDatabase, rec: PasskeyVault, secret: Uint8Array): Promise<'opened' | 'wrong' | 'damaged'> {
  const { kek, check } = await passkeyKeys(secret)
  if (check !== rec.check || (await vaultRecord(db))?.salt !== rec.salt) return 'wrong'
  const main = await openPasskeyCopy(rec, kek).catch(() => null)
  if (!main) return 'damaged'
  try {
    await useMain(db, main, rec)
  } finally {
    main.fill(0)
  }
  await refresh(db)
  return 'opened'
}

/** Unlocks with the password (WrongPassword if it isn't). */
export async function unlock(db: IDBDatabase, password: string): Promise<void> {
  const rec = await vaultRecord(db)
  if (rec?.kdf !== 'PBKDF2-SHA-256') throw new Error('No password is set in this browser.')
  const main = await unwrap(rec, password)
  try {
    await useMain(db, main, rec)
  } finally {
    main.fill(0)
  }
  await refresh(db)
}

/** Locks: the main key is dropped here and from the browser session. */
export async function lock(db: IDBDatabase): Promise<void> {
  if (!(await vaultRecord(db))) return
  dropKey(db)
  lastActive.delete(db)
  await unkeep(db)
  await refresh(db)
}

/** A new password for the same main key. */
export async function changePassword(db: IDBDatabase, current: string, next: string, again?: string): Promise<void> {
  checkNewPassword(next, again)
  const rec = await vaultRecord(db)
  if (rec?.kdf !== 'PBKDF2-SHA-256') throw new Error('No password is set in this browser.')
  const main = await unwrap(rec, current)
  try {
    const now = await wrap(main, next, ITERATIONS)
    await swapRecord(db, rec, now)
    if (keyOf(db)) await keep(db, main, now)
  } finally {
    main.fill(0)
  }
}

/** Replaces the lock's record only if it is still `was` (another window may have changed it). */
function swapRecord(db: IDBDatabase, was: VaultRecord, now: VaultRecord): Promise<void> {
  return new Promise((resolve, reject) => {
    const t = db.transaction('settings', 'readwrite', { durability: 'strict' })
    const s = t.objectStore('settings')
    let changed = false
    const g = s.get(RECORD)
    g.onsuccess = () => {
      if ((g.result?.value as VaultRecord | undefined)?.salt !== was.salt) {
        changed = true
        t.abort()
        return
      }
      s.put({ key: RECORD, value: now })
    }
    t.oncomplete = () => resolve()
    t.onabort = () => reject(changed ? new Error('The lock was changed in another window just now: nothing changed here.') : (t.error ?? new Error('the lock wasn’t changed')))
  })
}

/** Forgotten password: deletes the keys and what goes with them, the password's record included; the
 * key log stays (db.ts, KEPT_STORES). */
export async function deleteEverything(db: IDBDatabase): Promise<void> {
  dropChosen(db, () => false)
  await wipe(db)
  clearKey(db)
  lastActive.delete(db)
  await unkeep(db)
  for (const clear of deletionWatchers) await clear(db).catch(() => {})
  await refresh(db)
}

// --- auto-lock ---

async function loadAutoLock(db: IDBDatabase): Promise<number> {
  const m = (await setting<number>(db, AUTO_LOCK)) ?? AUTO_LOCK_DEFAULT
  minutes.set(db, m)
  return m
}

/** Minutes without input before the lock; 0: only when the browser closes. */
export const autoLockOf = (db: IDBDatabase): number => minutes.get(db) ?? AUTO_LOCK_DEFAULT

export async function setAutoLock(db: IDBDatabase, m: number): Promise<void> {
  if (!(AUTO_LOCK_CHOICES as readonly number[]).includes(m)) throw new Error(`no auto-lock of ${m} minutes`)
  await putSetting(db, AUTO_LOCK, m)
  minutes.set(db, m)
  if (!keyOf(db)) return
  // from the latest input any page of the extension kept, not only this page's
  const s = sessionArea()
  const got = s ? await s.get([activeName(db)]).catch(() => ({})) : {}
  scheduleLock(db, Math.max(lastKept.get(db) ?? 0, Number(got?.[activeName(db)] ?? 0)) || Date.now())
}

function overdue(db: IDBDatabase, active: number, now: number): boolean {
  const m = autoLockOf(db)
  return m > 0 && now - active >= m * 60_000
}

/** The member's input in the app: the auto-lock counts from here. Kept for the next page of the
 * extension at most every 30 s. */
export function touch(db: IDBDatabase, now = Date.now()) {
  if (!keyOf(db)) return
  lastActive.set(db, now)
  if (now - (lastKept.get(db) ?? 0) < KEEP_EVERY) return
  lastKept.set(db, now)
  sessionArea()
    ?.set({ [activeName(db)]: now })
    .catch(() => {})
  scheduleLock(db, now)
}

/** Whether the auto-lock is due now. */
export function dueToLock(db: IDBDatabase, now = Date.now()): boolean {
  return !!keyOf(db) && overdue(db, lastActive.get(db) ?? now, now)
}


async function hasPlainSecrets(db: IDBDatabase): Promise<boolean> {
  const keys = await get(db, 'settings', 'flat-owner.v1')
  return !!plainSecrets('settings', keys)
}
