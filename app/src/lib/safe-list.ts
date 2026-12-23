import { type Address, getAddress, isAddressEqual } from 'viem'
import type { Ctx } from './chain'
import { chainEnabled, enabledChains } from './chains'
import { putSetting, setting } from './db'
import type { ExposureAnswer } from './exposure'
import { dropChosen } from './last-known'
import { soloSafe } from './solo'
import { syncWatch } from './waiting-badge'

/** The Safes this browser has joined or is joining. */
export interface JoinedSafe {
  chain: number
  safe: Address
  at: number
  /** the member's own 1-of-1 Safe (lib/solo.ts) */
  solo?: boolean
  /** the name the member gave it in the switcher; none: its own ("Safe", "Winterlock Wallet") */
  name?: string
  /** left out of the switcher's list, where "Show all" shows it again */
  hidden?: boolean
  /** when it was last chosen (lib/current.ts): a Safe on several networks opens the one used last */
  used?: number
  /** what its last exposure check answered (lib/exposure.ts), for the menu's "This Safe" */
  exposure?: ExposureAnswer
}

/** What the member changes of a Safe in the list (updateSafe); a field set to undefined goes. */
export type SafeChange = Partial<Pick<JoinedSafe, 'name' | 'hidden' | 'used' | 'exposure'>>

// Keep records for disabled networks intact when this build joins another Safe.
async function savedSafes(db: IDBDatabase): Promise<JoinedSafe[]> {
  return (await setting<JoinedSafe[] | null>(db, 'joinedSafes')) ?? []
}

export async function joinedSafes(db: IDBDatabase): Promise<JoinedSafe[]> {
  return (await savedSafes(db)).filter((s) => chainEnabled(s.chain))
}

export async function chainsInUse(db: IDBDatabase): Promise<Set<number>> {
  return new Set((await joinedSafes(db)).map((s) => s.chain))
}

/** The writes of the list, one after another: each reads the list the one before it wrote, so two
 * changes at once (a Safe joined while another is renamed or chosen) both stay. */
let writes: Promise<unknown> = Promise.resolve()
const watchers = new Set<() => void>()

/** Calls `f` after each change to the list (a Safe added, renamed, hidden or chosen), so a screen
 * already open shows a new name at once (#145); returns the way to stop. */
export function watchSafes(f: () => void): () => void {
  watchers.add(f)
  return () => watchers.delete(f)
}

/** Changes the list (`edit` gives the new one, or null for no write), after the writes before it. */
function editSafes(db: IDBDatabase, edit: (list: JoinedSafe[]) => JoinedSafe[] | null): Promise<void> {
  const run = writes.then(async () => {
    const next = edit(await savedSafes(db))
    if (!next) return
    // Home's kept choice (lib/last-known.ts) goes with its Safe, before the write
    dropChosen(db, (c) => next.some((s) => s.chain === c.chain && chainEnabled(s.chain) && isAddressEqual(s.safe, c.safe as Address)))
    await putSetting(db, 'joinedSafes', next)
    for (const f of watchers) f()
  })
  writes = run.catch(() => {})
  return run
}

export async function addSafe(db: IDBDatabase, chain: number, safe: Address, solo = false) {
  if (!chainEnabled(chain)) throw new Error(`This app doesn’t use chain ${chain}.`)
  await editSafes(db, (list) => (list.some((s) => s.chain === chain && isAddressEqual(s.safe, safe)) ? null : [...list, { chain, safe: getAddress(safe), at: Date.now(), ...(solo ? { solo: true } : {}) }]))
}

/** Changes a Safe of the list (`change`): its name, whether it is hidden, when it was used. A Safe
 * not in the list is left alone. A new name or a Safe hidden or shown again goes to the toolbar
 * icon's count too (lib/waiting-badge.ts): a hidden Safe's queues aren't read in the background,
 * and a notification names a Safe as it is called now. */
export async function updateSafe(db: IDBDatabase, chain: number, safe: Address, change: SafeChange): Promise<void> {
  await editSafes(db, (list) => {
    const at = list.findIndex((s) => s.chain === chain && isAddressEqual(s.safe, safe))
    if (at < 0) return null
    const next = { ...list[at], ...change }
    for (const k of Object.keys(change) as (keyof SafeChange)[]) if (change[k] === undefined) delete next[k]
    return list.map((s, i) => (i === at ? next : s))
  })
  if ('name' in change || 'hidden' in change) syncWatch(db).catch(() => {})
}

/** The member's own Safe (lib/solo.ts) in their list, on `chain` (the first chain this app serves
 * unless the member picked another): its address is known before it exists, the same on every
 * chain, and its screen is where it is created. */
export async function addOwnSafe(db: IDBDatabase, owner: Address, chain: number = enabledChains()[0].id): Promise<{ chain: number; safe: Address }> {
  const safe = soloSafe(owner)
  await addSafe(db, chain, safe, true)
  return { chain, safe }
}

/** Whether the Safe is deployed on the chain. */
export async function deployed(ctx: Ctx, safe: Address): Promise<boolean> {
  const code = await ctx.client.getCode({ address: safe })
  return !!code && code !== '0x'
}
