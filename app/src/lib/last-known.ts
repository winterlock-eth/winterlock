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

/** Forgets everything kept (for tests). */
export function forgetKnown(): void {
  kept.clear()
}
