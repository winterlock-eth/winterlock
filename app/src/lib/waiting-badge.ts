// The count on the extension's toolbar icon of the transactions that wait for this browser's
// signer, and the notifications behind Settings' switch (#172). The background script counts and
// tells (src/play/waiting-background.js, which says how and how often, and keeps what it is given where no
// content script reaches); this side hands it, per profile, what to watch, each time that changes,
// and what each of the panel's own queue reads found, so the badge counts what the person just saw.
// Nothing here waits for the background's answer, which may come after a check under way. The
// panel's marks of what waits for the signer in other accounts (screens/switcher.tsx) read back
// what the background counted (waitingForYou). In the web app it does nothing.

import { getAddress } from 'viem'
import type { JoinedSafe } from './safe-list'
import { NETWORKS_STAND_IN } from './chain'
import { chainEnabled } from './chains'
import { getSafeAccount, putSetting, setting } from './db'
import { ext, inExtension } from './extension'
import { hiddenHashes } from './queue-hidden'
import { queuesFor } from './queues'
import type { ServiceTx } from './service'
import { SAFE_SERVICE_ID, serviceOn } from './services'
import { watchVaultDeletion } from './vault'
import { safeName } from './wallet-view'

/** How often the background reads the queues, in minutes (background.js, WAIT_EVERY). */
export const WAITING_EVERY = 5
/** The panel's word to the background (background.js, WAIT_MESSAGE). */
export const WAITING_MESSAGE = 'winterlock:waiting'
const NOTIFY = 'waiting:notify'
const NOTIFICATIONS = { permissions: ['notifications'] }

export interface Watched {
  chain: number
  safe: string
  /** as the account stands alone (lib/wallet-view.ts, safeName), or the name given it */
  name: string
  /** the queues' API bases the panel reads for it (lib/queues.ts): the relayer's, and Safe's
   * service's while it is on and runs on the chain */
  queues: string[]
  /** the entries hidden on it here (lib/queue-hidden.ts), lower case */
  hidden: string[]
}

export interface WatchList {
  /** Safe's Transaction Service switched on (Settings): the background reads only then */
  on: boolean
  notify: boolean
  /** this browser's Winterlock signer, or null before there is one */
  owner: string | null
  safes: Watched[]
}

/** A read of an account's queues, as the background takes it: the Safe's nonce, signers and
 * threshold on the chain, and what the queues list from that nonce on, with the fields the
 * background hashes to check each one's SafeTx hash (background.js, safeTxHashOf). */
export interface QueueRead {
  chain: number
  safe: string
  nonce: number
  owners: string[]
  threshold?: number
  rows: (Pick<ServiceTx, 'to' | 'value' | 'data' | 'operation' | 'safeTxGas' | 'baseGas' | 'gasPrice' | 'gasToken' | 'refundReceiver' | 'nonce'> & {
    safeTxHash: string
    isExecuted: boolean
    confirmations: { owner: string }[]
    confirmationsRequired?: number
  })[]
  hidden?: string[]
}

/** The profile's accounts as the background watches them: the Safes in the switcher, not those
 * hidden from it, on the networks this build has on (as lib/safe-list.ts's joinedSafes), and on the
 * play page those it stands in for a build of mainnets (lib/chain.ts, NETWORKS_STAND_IN, empty in
 * the extension). */
export async function watchList(db: IDBDatabase): Promise<WatchList> {
  const owner = await ownerOf(db)
  const on = (chain: number) => chainEnabled(chain) || NETWORKS_STAND_IN.some((n) => n.chain === chain)
  const joined = owner ? ((await setting<JoinedSafe[] | null>(db, 'joinedSafes')) ?? []).filter((s) => on(s.chain) && !s.hidden) : []
  const queues = new Map<number, string[]>()
  for (const chain of new Set(joined.map((s) => s.chain))) {
    const q = await queuesFor(db, chain)
    queues.set(chain, [q.relayer?.read.base, q.service?.read.base].filter((b): b is string => !!b))
  }
  return {
    on: await serviceOn(db, SAFE_SERVICE_ID),
    notify: await notifyOn(db),
    owner,
    safes: await Promise.all(
      joined.map(async (s) => ({
        chain: s.chain,
        safe: getAddress(s.safe),
        name: s.name || safeName(!!s.solo, s.safe),
        queues: queues.get(s.chain) ?? [],
        hidden: [...(await hiddenHashes(db, s.chain, s.safe))],
      })),
    ),
  }
}

/** The profile's account (lib/db.ts, getSafeAccount), in lower case, or null; its address is
 * stored in the clear: read as it is, locked or not. */
async function ownerOf(db: IDBDatabase): Promise<string | null> {
  const account = await getSafeAccount(db)
  return account?.owner ? account.owner.toLowerCase() : null
}

/** The watch lists, one after another: each reads the profile when its turn comes, so the last
 * list the background gets is the profile as it is now. */
let turns: Promise<unknown> = Promise.resolve()
/** How often each profile's watch was forgotten: a list asked for before that isn't sent after it. */
const forgets = new Map<string, number>()

/** Hands the background the profile's watch list, with `read` where the panel just read an
 * account's queues. */
export function syncWatch(db: IDBDatabase, read?: QueueRead): Promise<void> {
  const was = forgets.get(db.name)
  const run = turns.then(async () => {
    if (!ext()?.runtime?.sendMessage) return
    const list = await watchList(db)
    // the profile's keys deleted since this was asked for, here or in another window (whose count
    // this one doesn't see), while the list waited on the relayer's terms: it may be a list of what
    // went. The signer is read again right before the list goes: a deletion in another window is
    // either seen here, or made after this read, and then its word to the background follows the list.
    if ((await ownerOf(db)) !== list.owner || forgets.get(db.name) !== was) return
    const hidden = read && list.safes.find((s) => s.chain === read.chain && s.safe.toLowerCase() === read.safe.toLowerCase())?.hidden
    tell(db.name, { watch: list, ...(read && { read: { ...read, hidden } }) })
  })
  turns = run.catch(() => {})
  return run
}

/** Sends the background a word; its answer isn't waited for. */
function tell(db: string, m: { watch?: WatchList; read?: QueueRead; forget?: true }) {
  Promise.resolve(ext()?.runtime?.sendMessage({ type: WAITING_MESSAGE, db, ...m })).catch(() => {
    /* no background to tell: the next word hands it the list */
  })
}

/** After the panel read a Safe's queues from its nonce on (lib/flows.ts, queue): the background
 * counts what it found, what still needs a signature against `threshold`. Never waits, never fails
 * the read. */
export function noteRead(db: IDBDatabase, chain: number, safe: string, nonce: bigint | number, owners: readonly string[], rows: readonly ServiceTx[], threshold?: number): void {
  if (!inExtension()) return
  const read: QueueRead = {
    chain,
    safe,
    nonce: Number(nonce),
    owners: [...owners],
    ...(threshold !== undefined && { threshold }),
    rows: rows.map((r) => ({
      to: r.to,
      value: r.value,
      data: r.data,
      operation: r.operation,
      safeTxGas: r.safeTxGas,
      baseGas: r.baseGas,
      gasPrice: r.gasPrice,
      gasToken: r.gasToken,
      refundReceiver: r.refundReceiver,
      nonce: r.nonce,
      safeTxHash: r.safeTxHash,
      isExecuted: r.isExecuted,
      confirmations: (r.confirmations ?? []).map((x) => ({ owner: x.owner })),
      ...(r.confirmationsRequired !== undefined && { confirmationsRequired: r.confirmationsRequired }),
    })),
  }
  syncWatch(db, read).catch(() => {})
}

/** The profile's watch gone (its keys deleted, lib/vault.ts): the background deletes it and what it
 * found, and reads nothing for it any more. */
export async function forgetWatch(db: IDBDatabase): Promise<void> {
  forgets.set(db.name, (forgets.get(db.name) ?? 0) + 1)
  tell(db.name, { forget: true })
}

watchVaultDeletion(forgetWatch)

/** Whether a notification comes when a transaction waits: switched on in Settings, and allowed by
 * the browser (the person can take it back in the browser's settings). */
export async function notifyOn(db: IDBDatabase): Promise<boolean> {
  if ((await setting<boolean>(db, NOTIFY)) !== true) return false
  return Promise.resolve(ext()?.permissions?.contains(NOTIFICATIONS))
    .then((ok) => ok === true)
    .catch(() => false)
}

/** Asks the browser to allow notifications (optional_permissions in the manifest), and answers
 * whether it does. Call it inside the person's click before anything is awaited: Chrome and Firefox
 * ask only then. */
export function askNotifications(): Promise<boolean> {
  const p = ext()?.permissions
  if (!p?.request) return Promise.resolve(false)
  return Promise.resolve(p.request(NOTIFICATIONS))
    .then((ok) => ok === true)
    .catch(() => false)
}

/** The background's own database (background.js, KEPT) and its one store. */
const KEPT = 'winterlock-waiting'
const KEPT_STORE = 'kept'

/** An account's key in what the background keeps (background.js, idOf). */
export const waitingKey = (chain: number, safe: string) => `${chain}:${safe.toLowerCase()}`

/** What waits for this browser's signer in each of the profile's accounts, as the background last
 * counted it for the toolbar icon (background.js, draw), by waitingKey: only the accounts where
 * something waits. Empty where the background watches nothing for the profile (Safe's service off,
 * no signer, no account), before it has counted, and in the web app. It reads what the background
 * keeps in its own database and asks no queue; a database that isn't there yet stays so (the open
 * that would create it is aborted, so the background still makes its store). */
export async function waitingForYou(db: IDBDatabase): Promise<Map<string, number>> {
  const none = new Map<string, number>()
  if (!inExtension() || typeof indexedDB === 'undefined') return none
  const kept = await new Promise<IDBDatabase | null>((ok) => {
    const r = indexedDB.open(KEPT)
    r.onupgradeneeded = () => r.transaction?.abort()
    r.onsuccess = () => ok(r.result)
    r.onerror = () => ok(null)
  })
  if (!kept) return none
  // a deletion (the play page's, at each state) isn't kept waiting
  kept.onversionchange = () => kept.close()
  try {
    if (!kept.objectStoreNames.contains(KEPT_STORE)) return none
    const [watch, seen] = await new Promise<[any, any]>((ok, no) => {
      const s = kept.transaction(KEPT_STORE, 'readonly').objectStore(KEPT_STORE)
      const w = s.get(`winterlock-waiting:${db.name}`)
      const v = s.get(`winterlock-waited:${db.name}`)
      v.onsuccess = () => ok([w.result, v.result])
      v.onerror = () => no(v.error)
    })
    // counted only while the background watches the profile (background.js, watching and draw)
    if (!watch?.on || !watch.owner || !Array.isArray(watch.safes)) return none
    const out = new Map<string, number>()
    for (const s of watch.safes as { chain: number; safe: string }[]) {
      const n = seen?.[waitingKey(s.chain, s.safe)]?.waiting?.length ?? 0
      if (n > 0) out.set(waitingKey(s.chain, s.safe), n)
    }
    return out
  } catch {
    return none
  } finally {
    kept.close()
  }
}

/** Switches notifications on or off; off gives the browser's permission back. The background is
 * told without waiting (the watch list reads the relayer's terms, which may be slow to come). */
export async function setNotify(db: IDBDatabase, on: boolean): Promise<void> {
  await putSetting(db, NOTIFY, on)
  if (!on) await Promise.resolve(ext()?.permissions?.remove?.(NOTIFICATIONS)).catch(() => {})
  syncWatch(db).catch(() => {})
}
