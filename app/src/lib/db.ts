// Durable D6 reservations and stateless signature history are never erased on reset.
import { FLAT_TREE_PREFIX, PHONE_PROFILE, SECRET_STORES, type Sealed, openRecord, sealRecord } from './sealed'

export type Hex = `0x${string}`

export const DB_NAME = 'winterlock'
// A v4 client would silently read an EVM key as direct. Block older clients
// without rewriting any existing secrets, operation history or one-time uses.
export const DB_VERSION = 5

export interface UseRecord {
  chain: number
  safe: string // lower case
  root: Hex
  keyIndex: number
  nonce: number
  slot: number
  start: number
  hash: Hex
  at: number
}

export interface StatelessRecord {
  id?: number
  kind: 'message' | 'flat-configure' | 'flat-grant' | 'flat-retire' | 'flat-possession' | 'flat-release' | 'flat-accept' | 'flat-payment'
  signer: 'member' | 'device'
  chain: number
  detail: string
  at: number
  /** The device key that signs (its public key), and the digest it signs: what its budget counts. */
  key?: Hex
  digest?: Hex
}

export interface CheckedRecord {
  txHash: Hex
  chain: number
  at: number
}

/** A Safe transaction proposed for a dapp over WalletConnect (the earlier setup); the dapp got its
 * SafeTx hash. */
export interface DappTxRecord {
  /** lower case */
  safeTxHash: Hex
  chain: number
  safe: Hex
  nonce: number
  /** 1 for a call, more for a batch */
  calls: number
  method: string
  /** the WalletConnect request and session it answered */
  requestId: number
  topic: string
  /** the dapp as it described itself (unverified) */
  dapp: { name: string; url: string }
  at: number
  /** whether the answer reached the relay before the request expired */
  answered: boolean
  /** the transaction that executed it, once known */
  execution?: { tx: Hex; success: boolean }
  /** for an approveHash whose approved transaction's fields came with the request and were taken
   * off the call (nested.ts): that transaction of the Safe `safe`, as Safe's service takes it, to
   * propose it there once the approval is executed (flows.ts, listApproved) */
  approved?: { safe: Hex; hash: Hex; tx: ServiceFields }
}

/** A Safe transaction's fields as Safe's service takes them (safe.ts, toService). */
export interface ServiceFields {
  to: string
  value: string
  data: string
  operation: number
  safeTxGas: string
  baseGas: string
  gasPrice: string
  gasToken: string
  refundReceiver: string
  nonce: number
}

export interface HeldRecord {
  safeTxHash: Hex
  chain: number
  safe: Hex
  signature: Hex
  at: number
}

const STRICT: IDBTransactionOptions = { durability: 'strict' }

/** Opens the app's database, upgrading it if needed. An open tab of an older version blocks the
 * upgrade (it has to close first); this version gives way to a newer one opened in another tab and
 * calls `onNewer`. */
export function openDb(factory: IDBFactory = indexedDB, name = DB_NAME, onNewer?: () => void): Promise<IDBDatabase> {
  return new Promise((resolve, reject) => {
    const req = factory.open(name, DB_VERSION)
    req.onupgradeneeded = (e) => {
      const db = req.result
      if (e.oldVersion < 1) {
        db.createObjectStore('device', { keyPath: 'id' })
        db.createObjectStore('certs', { keyPath: 'chain' })
        const trees = db.createObjectStore('trees', { keyPath: 'id' })
        trees.createIndex('place', ['chain', 'safeLower'])
        db.createObjectStore('uses', { keyPath: ['chain', 'safe', 'root', 'keyIndex'] })
        db.createObjectStore('stateless', { keyPath: 'id', autoIncrement: true })
        db.createObjectStore('safes', { keyPath: ['chain', 'safeLower'] })
        db.createObjectStore('settings', { keyPath: 'key' })
        db.createObjectStore('checked', { keyPath: 'txHash' })
        db.createObjectStore('held', { keyPath: 'safeTxHash' })
      }
      if (e.oldVersion < 2) db.createObjectStore('dapp', { keyPath: 'safeTxHash' })
      // Preserve older journals without interpreting, rewriting or deleting their rows.
      if (e.oldVersion < 3) db.createObjectStore('ops', { keyPath: ['owner', 'number'] })
    }
    req.onsuccess = () => {
      const db = req.result
      // a newer version in another tab waits for this connection: let it go
      db.onversionchange = () => {
        db.close()
        onNewer?.()
      }
      resolve(db)
    }
    req.onerror = () => reject(req.error)
    req.onblocked = () => reject(new Error('the app is open in an older version in another tab: close that tab, then reload this page'))
  })
}

function done(t: IDBTransaction): Promise<void> {
  return new Promise((resolve, reject) => {
    t.oncomplete = () => resolve()
    t.onerror = () => reject(t.error)
    t.onabort = () => reject(t.error ?? new Error('transaction aborted'))
  })
}

function result<T>(r: IDBRequest<T>): Promise<T> {
  return new Promise((resolve, reject) => {
    r.onsuccess = () => resolve(r.result)
    r.onerror = () => reject(r.error)
  })
}

/** Writes records in one strict-durability transaction and resolves once it has completed. `add`
 * refuses an existing key, which is how a one-time key's use stays unique. A secret in a record is
 * sealed first (lib/sealed.ts), and refused without the key: nothing writes a key in the clear. */
export async function writeStrict(db: IDBDatabase, store: string, records: unknown[], mode: 'put' | 'add' = 'put'): Promise<void> {
  if (['device', 'trees', 'ops'].includes(store) || (store === 'settings' && records.some((r: any) => r?.key === 'adminSetup')))
    throw new Error('Unsupported signing profile.')
  if (SECRET_STORES.includes(store)) records = await Promise.all(records.map((r) => sealRecord(db, store, r)))
  const t = db.transaction(store, 'readwrite', STRICT)
  const s = t.objectStore(store)
  const fin = done(t)
  for (const r of records) {
    const req = mode === 'add' ? s.add(r) : s.put(r)
    // an error aborts the transaction; the abort is what rejects
    req.onerror = (e) => e.preventDefault()
  }
  await fin
}

export async function get<T>(db: IDBDatabase, store: string, key: IDBValidKey): Promise<T | undefined> {
  const t = db.transaction(store, 'readonly')
  return (await result(t.objectStore(store).get(key))) as T | undefined
}

export async function all<T>(db: IDBDatabase, store: string, query?: IDBKeyRange | IDBValidKey): Promise<T[]> {
  const t = db.transaction(store, 'readonly')
  return (await result(t.objectStore(store).getAll(query))) as T[]
}

export async function remove(db: IDBDatabase, store: string, key: IDBValidKey): Promise<void> {
  const t = db.transaction(store, 'readwrite', STRICT)
  const fin = done(t)
  t.objectStore(store).delete(key)
  await fin
}

/** A device key's stateless signatures, in the order they were recorded (the store's keys count up). Every record
 * with the key, so that one without a digest reaches the check (encodeDigests) as damage. */
export async function signaturesOf(db: IDBDatabase, key: Hex): Promise<StatelessRecord[]> {
  const k = key.toLowerCase()
  return (await all<StatelessRecord>(db, 'stateless')).filter((r) => r.key?.toLowerCase() === k)
}

/** The key log's uses of one tree. */
export function usesOf(db: IDBDatabase, chain: number, safe: string, root: string): Promise<UseRecord[]> {
  const s = safe.toLowerCase()
  const r = root.toLowerCase()
  return all<UseRecord>(db, 'uses', IDBKeyRange.bound([chain, s, r, 0], [chain, s, r, Number.MAX_SAFE_INTEGER]))
}

/** Pairing commits the profile and optional D6 tree in one transaction. Later
 * approvals can only advance the same profile that was read before verification.
 * A concurrent vault wipe must never resurrect the previous payment key. */
export async function commitPhoneProfile(db: IDBDatabase, value: unknown, previous?: Sealed,
  tree: { key: string; value: unknown }[] = []) {
  if (tree.some(r => !r.key.startsWith(FLAT_TREE_PREFIX) && !r.key.startsWith('flat-cache.v1:')))
    throw new Error('Unexpected tree record.')
  const record = await sealRecord(db, 'settings', { key: PHONE_PROFILE, value })
  const records = await Promise.all(tree.map(r => sealRecord(db, 'settings', r)))
  const t = db.transaction('settings', 'readwrite', STRICT)
  const fin = done(t)
  const store = t.objectStore('settings')
  const vault = store.getKey('vault')
  const read = store.get(PHONE_PROFILE)
  read.onsuccess = () => {
    const current = read.result?.sealed
    if (t.durability !== 'strict' || !vault.result ||
        (previous ? previous.iv !== current?.iv || previous.ct !== current?.ct : read.result !== undefined)) {
      t.abort()
      return
    }
    for (const r of records) store.add(r)
    store.put(record)
  }
  await fin
}

/** The sealed D6 descriptor commits to the complete set of reservations. Advance
 * it together with one unique use, only if the descriptor we checked is still
 * current. Never resurrect a deleted tree, including during a concurrent wipe. */
export async function reserveFlatUse(db: IDBDatabase, key: string, previous: Sealed, value: unknown, use: UseRecord) {
  if (!key.startsWith(FLAT_TREE_PREFIX)) throw new Error('Expected a local D6 tree.')
  const next = await sealRecord(db, 'settings', { key, value })
  const t = db.transaction(['settings', 'uses'], 'readwrite', STRICT)
  if (t.durability !== 'strict') {
    t.abort()
    throw new Error('Strict durability is required for one-time keys.')
  }
  const fin = done(t)
  const settings = t.objectStore('settings')
  const read = settings.get(key)
  read.onsuccess = () => {
    const current = read.result?.sealed
    if (!current || current.iv !== previous.iv || current.ct !== previous.ct) {
      t.abort()
      return
    }
    t.objectStore('uses').add(use)
    settings.put(next)
  }
  await fin
}

/** Writes settings of the wallet whose keys are in the record `keys`, only while that record is
 * there, in one transaction: a wallet deleted meanwhile (wipe) leaves nothing to the next one. The
 * caller holds the lock under which `keys` is first written, so the record is its own wallet's.
 * `sent`: what the error adds where a payment may be on its way. */
export async function writeOfWallet(db: IDBDatabase, keys: string, records: { key: string; value: unknown }[], mode: 'put' | 'add' = 'put',
  sent = ' A payment it already sent may still go through.'): Promise<void> {
  const sealed = await Promise.all(records.map((r) => sealRecord(db, 'settings', r)))
  const t = db.transaction('settings', 'readwrite', STRICT)
  const fin = done(t)
  const store = t.objectStore('settings')
  let deleted = false
  const read = store.getKey(keys)
  read.onsuccess = () => {
    if (read.result === undefined) {
      deleted = true
      t.abort()
      return
    }
    for (const r of sealed) {
      const req = mode === 'add' ? store.add(r) : store.put(r)
      // an error aborts the transaction; the abort is what rejects
      req.onerror = (e) => e.preventDefault()
    }
  }
  await fin.catch((e) => {
    throw deleted ? new Error(`This wallet was deleted from this browser.${sent}`) : e
  })
}

/** A setting's value. Sealed settings are undefined while locked. */
export async function setting<T>(db: IDBDatabase, key: string): Promise<T | undefined> {
  const r = await get<{ key: string; value: T; sealed?: Sealed }>(db, 'settings', key)
  return (await openRecord(db, 'settings', r))?.value
}

export function putSetting(db: IDBDatabase, key: string, value: unknown): Promise<void> {
  return writeStrict(db, 'settings', [{ key, value }])
}

/** Keep signature history, including any historical journal we cannot interpret. */
export const KEPT_STORES = ['uses', 'stateless', 'ops']

/** Everything this device holds but the records of what its keys signed (KEPT_STORES), for "forget
 * this device" and for a forgotten password. */
export async function wipe(db: IDBDatabase): Promise<void> {
  const names = Array.from(db.objectStoreNames).filter((n) => !KEPT_STORES.includes(n))
  const t = db.transaction(names, 'readwrite', STRICT)
  const fin = done(t)
  for (const n of names) t.objectStore(n).clear()
  await fin
}

/** Public address only. Read-only Safe views have no signing credentials. */
export interface SafeAccount { owner: Hex }

export const getSafeAccount = (db: IDBDatabase) => setting<SafeAccount>(db, 'safeAccount')
