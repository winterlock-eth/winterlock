// The count on the extension's toolbar icon of the transactions that wait for this browser's
// signer, and the notifications behind Settings' switch (#172). The background script counts and
// tells (extension/background.js, which says how and how often); this side keeps there, per
// profile, what to watch, and hands it what each of the panel's own queue reads found, so the badge
// counts what the person just saw. In the web app it does nothing.

import { getAddress } from 'viem'
import type { JoinedSafe } from './admin-join'
import { chainEnabled } from './chains'
import { get, putSetting, setting } from './db'
import { ext, inExtension } from './extension'
import { hiddenHashes } from './queue-hidden'
import { queuesFor } from './queues'
import type { ServiceTx } from './service'
import { SAFE_SERVICE_ID, serviceOn } from './services'
import { safeName } from './wallet-view'

/** How often the background reads the queues, in minutes (background.js, WAIT_EVERY). */
export const WAITING_EVERY = 5
/** The panel's word to the background (background.js, WAIT_MESSAGE). */
export const WAITING_MESSAGE = 'winterlock:waiting'
/** storage.local: what to watch, and what the background keeps, per profile's database. */
export const watchKey = (db: string) => `winterlock-waiting:${db}`
const seenKey = (db: string) => `winterlock-waited:${db}`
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

/** A read of an account's queues, as the background takes it: the Safe's nonce and signers on the
 * chain, and what the queues list from that nonce on. */
export interface QueueRead {
  chain: number
  safe: string
  nonce: number
  owners: string[]
  rows: { safeTxHash: string; nonce: string | number; isExecuted: boolean; confirmations: { owner: string }[] }[]
  hidden?: string[]
}

/** The profile's accounts as the background watches them: the Safes in the switcher, not those
 * hidden from it, on the networks this build has on (as lib/admin-join.ts's joinedSafes). */
export async function watchList(db: IDBDatabase): Promise<WatchList> {
  // the signer's address is stored in the clear: read it as it is, locked or not
  const device = await get<{ kind?: string; owner?: string }>(db, 'device', 'this')
  const owner = device?.kind === 'admin' && device.owner ? device.owner.toLowerCase() : null
  const joined = owner ? ((await setting<JoinedSafe[] | null>(db, 'adminSafes')) ?? []).filter((s) => chainEnabled(s.chain) && !s.hidden) : []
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

/** Writes what to watch for the profile, and tells the background, with `read` where the panel
 * just read an account's queues. */
export async function syncWatch(db: IDBDatabase, read?: QueueRead): Promise<void> {
  const c = ext()
  if (!c?.storage?.local) return
  const list = await watchList(db)
  await c.storage.local.set({ [watchKey(db.name)]: list })
  const hidden = read && list.safes.find((s) => s.chain === read.chain && s.safe.toLowerCase() === read.safe.toLowerCase())?.hidden
  await tell(db.name, read && { ...read, hidden })
}

const tell = (db: string, read?: QueueRead) =>
  Promise.resolve(ext()?.runtime?.sendMessage({ type: WAITING_MESSAGE, db, read })).catch(() => {
    /* no background to tell: the next start reads the list */
  })

/** After the panel read a Safe's queues from its nonce on (lib/flows.ts, queue): the background
 * counts what it found. Never waits, never fails the read. */
export function noteRead(db: IDBDatabase, chain: number, safe: string, nonce: bigint | number, owners: readonly string[], rows: readonly ServiceTx[]): void {
  if (!inExtension()) return
  const read: QueueRead = {
    chain,
    safe,
    nonce: Number(nonce),
    owners: [...owners],
    rows: rows.map((r) => ({ safeTxHash: r.safeTxHash, nonce: r.nonce, isExecuted: r.isExecuted, confirmations: (r.confirmations ?? []).map((x) => ({ owner: x.owner })) })),
  }
  syncWatch(db, read).catch(() => {})
}

/** The profile's watch gone (its keys deleted, lib/vault.ts): nothing is read for it any more. */
export async function forgetWatch(db: IDBDatabase): Promise<void> {
  const c = ext()
  if (!c?.storage?.local) return
  await c.storage.local.remove([watchKey(db.name), seenKey(db.name)])
  await tell(db.name)
}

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

/** Switches notifications on or off; off gives the browser's permission back. */
export async function setNotify(db: IDBDatabase, on: boolean): Promise<void> {
  await putSetting(db, NOTIFY, on)
  if (!on) await Promise.resolve(ext()?.permissions?.remove?.(NOTIFICATIONS)).catch(() => {})
  await syncWatch(db)
}
