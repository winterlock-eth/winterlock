// Authenticated settings seal local signing material to its database location.
// Reservation and signature history stays readable after a password reset.
import { bytesToHex, hexToBytes } from 'viem'

type Hex = `0x${string}`

/** Secrets, sealed under the main key. */
export interface Sealed {
  v: 1
  iv: Hex
  ct: Hex
}

/** Signing, or a write of a secret, while the keys are locked. */
export class LockedError extends Error {
  constructor(message = 'Winterlock is locked: unlock it with your password first.') {
    super(message)
  }
}

// the main key of each database while it is unlocked; `locked` marks a database whose password is
// set and whose key is not here (lib/vault.ts sets both)
const keys = new WeakMap<IDBDatabase, CryptoKey>()
const locked = new WeakSet<IDBDatabase>()

/** The main key of `db` is here: unlocked. */
export function setKey(db: IDBDatabase, key: CryptoKey) {
  keys.set(db, key)
  locked.delete(db)
}

/** The main key of `db` is gone: locked. */
export function dropKey(db: IDBDatabase) {
  keys.delete(db)
  locked.add(db)
}

/** Neither key nor lock: `db` has no password (it was deleted). */
export function clearKey(db: IDBDatabase) {
  keys.delete(db)
  locked.delete(db)
}

export const keyOf = (db: IDBDatabase): CryptoKey | undefined => keys.get(db)
export const isLocked = (db: IDBDatabase): boolean => locked.has(db)

/** Refuses while `db`'s password is set and its key isn't here. */
export function assertUnlocked(db: IDBDatabase) {
  if (locked.has(db)) throw new LockedError('Winterlock is locked: unlock it with your password, then sign. Nothing was signed.')
}

const enc = new TextEncoder()
const dec = new TextDecoder()
const AAD = 'winterlock/sealed/v1/'

/** Bytes from hex, in an ArrayBuffer of their own (as WebCrypto's types want them). */
export const fromHex = (h: string): Uint8Array<ArrayBuffer> => new Uint8Array(hexToBytes(h as Hex))

/** `value` as JSON, sealed under `key` for `place`. */
export async function seal(key: CryptoKey, place: string, value: unknown): Promise<Sealed> {
  const iv = crypto.getRandomValues(new Uint8Array(12))
  const pt = enc.encode(JSON.stringify(value))
  const ct = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv, additionalData: enc.encode(AAD + place) }, key, pt))
  pt.fill(0)
  return { v: 1, iv: bytesToHex(iv), ct: bytesToHex(ct) }
}

/** What `seal` sealed for `place`; refused for another key or place, or damage. */
export async function open<T>(key: CryptoKey, place: string, s: Sealed): Promise<T> {
  if (s?.v !== 1) throw new Error(`the sealed record ${place} is of a version this app doesn’t know`)
  let pt: Uint8Array
  try {
    pt = new Uint8Array(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: fromHex(s.iv), additionalData: enc.encode(AAD + place) }, key, fromHex(s.ct)))
  } catch {
    throw new Error(`the sealed record ${place} doesn’t open with this browser’s key: it is damaged, or not this browser’s`)
  }
  try {
    return JSON.parse(dec.decode(pt)) as T
  } finally {
    pt.fill(0)
  }
}

export const PHONE_PROFILE = 'flat-phone.v1'
export const FLAT_TREE_PREFIX = 'flat-tree.v1:'
/** A team Safe's vote, sealed before it is posted (flat-owner.ts, teamVote). */
export const FLAT_TEAM_VOTE_PREFIX = 'flat-team-vote.v1:'
/** A team Safe's payment seen paid in a block that isn't final yet (team-send.ts, keepPaid). */
export const FLAT_INCLUDED_PREFIX = 'flat-included.v1:'

/** The fields of a record in `store` that are secret. */
export function secretFields(store: string, rec: any): string[] {
  if (!rec || typeof rec !== 'object') return []
  if (store === 'settings') {
    const local = rec.key === PHONE_PROFILE || rec.key === 'flat-chains.v1' || rec.key === 'flat-guardian.v1' || rec.key === 'flat-payment.v1' || rec.key === 'flat-payment.v1:2' ||
      (typeof rec.key === 'string' && (rec.key.startsWith('flat-outcome.v1:') || rec.key.startsWith('flat-notices.v1:'))) ||
      (typeof rec.key === 'string' && (rec.key.startsWith(FLAT_TREE_PREFIX) || rec.key.startsWith(FLAT_TEAM_VOTE_PREFIX) || rec.key.startsWith(FLAT_INCLUDED_PREFIX)))
    return local || rec.key === 'flat-owner.v1' ? ['value'] : []
  }
  return []
}

/** The stores that hold secrets. */
export const SECRET_STORES = ['settings']

/** A record's place: what its seal is bound to. */
export function placeOf(store: string, rec: { id?: string; key?: string }): string {
  return store === 'settings' ? `settings/${rec.key}` : `${store}/${rec.id}`
}

/** The secrets `rec` holds in the clear, by field; null when none (a setting's null value is none). */
export function plainSecrets(store: string, rec: any): Record<string, unknown> | null {
  const out: Record<string, unknown> = {}
  for (const f of secretFields(store, rec)) if (rec[f] !== undefined && rec[f] !== null) out[f] = rec[f]
  return Object.keys(out).length ? out : null
}

/** `rec` as it is written: its secrets sealed, the rest as it was. A record with no secret in the
 * clear is written as it is (one read while locked keeps its `sealed`). Refused without the key: the
 * app writes no key in the clear. */
export async function sealRecord<T>(db: IDBDatabase, store: string, rec: T): Promise<T> {
  const plain = plainSecrets(store, rec)
  if (!plain) return rec
  const key = keys.get(db)
  if (!key) throw locked.has(db) ? new LockedError() : new LockedError('No password is set in this browser yet: Winterlock writes no key without one.')
  const out: any = { ...rec }
  for (const f of Object.keys(plain)) delete out[f]
  out.sealed = await seal(key, placeOf(store, rec as any), plain)
  return out
}

/** `rec` as the app uses it: its secrets opened while unlocked. While locked it stays as it is, its
 * secrets in `sealed`. Never accept an unsealed copy alongside the authenticated value. */
export async function openRecord<T>(db: IDBDatabase, store: string, rec: T): Promise<T> {
  const r = rec as any
  if (plainSecrets(store, r)) throw new Error('Unsupported unencrypted signing record.')
  if (!r?.sealed) return rec
  const { sealed, ...rest } = r
  const key = keys.get(db)
  if (!key) return rec
  return { ...rest, ...(await open<Record<string, unknown>>(key, placeOf(store, r), sealed)) }
}
