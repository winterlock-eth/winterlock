// What a screen last read, kept in this page's memory, so that coming back to it shows the values at
// once while it reads them again (design/components.css, 59, the quiet refresh): one cache for every
// screen that keeps its last-known values, never a copy of its own. Each entry is one screen's of
// one account: its kind, the network, the Safe and the signer it was read for, so no Safe, network
// or signer ever shows another's. Nothing is written to storage: the panel's next open starts
// afresh, and the reads it shows behind are always made again.

const kept = new Map<string, unknown>()

/** The entry of screen `what` (Home: "home") of `safe` on `chain`, as read for `owner`. */
export const knownKey = (what: string, chain: number, safe: string, owner: string | null | undefined) => `${what}:${chain}:${safe.toLowerCase()}:${(owner ?? '').toLowerCase()}`

/** What was last kept under `key`; undefined where nothing was. */
export const lastKnown = <T>(key: string): T | undefined => kept.get(key) as T | undefined

/** Keeps `value` under `key` for the page's life, in place of what was kept there. */
export function keepKnown<T>(key: string, value: T): void {
  kept.set(key, value)
}

/** The Safe chosen last (lib/current.ts) as Home opens it, kept for signer `owner` of database
 * `db`: Home opens it at once on the way back, never "Opening…", and reads it again. */
export const chosenKey = (db: IDBDatabase, owner: string | null | undefined) => `chosen:${db.name}:${(owner ?? '').toLowerCase()}`

type Choice = { chain: number; safe: string }

/** A Safe chosen in `db` just now: every signer's kept choice there becomes it, in the same moment,
 * as the choice is one for the whole database. */
export function keepChosen(db: IDBDatabase, c: Choice): void {
  for (const k of kept.keys()) if (k.startsWith(`chosen:${db.name}:`)) kept.set(k, c)
}

/** The list of Safes in `db` changed: a kept choice no longer in it (`still` says which are) is
 * forgotten, so Home reads the choice again and never opens a Safe that's gone. */
export function dropChosen(db: IDBDatabase, still: (c: Choice) => boolean): void {
  for (const [k, v] of kept) if (k.startsWith(`chosen:${db.name}:`) && !still(v as Choice)) kept.delete(k)
}

/** Forgets everything kept (for tests). */
export function forgetKnown(): void {
  kept.clear()
}
