// The Safe the member has chosen: the extension's home shows it, the switcher at the top of each
// screen names it, and a site that connects is offered it first. One per profile (it is a setting
// in the profile's database). Opening a Safe's screen chooses it.

import { type Address, getAddress } from 'viem'
import { type JoinedSafe, updateSafe } from './safe-list'
import { putSetting, setting } from './db'
import { keepChosen } from './last-known'

export interface Chosen {
  chain: number
  safe: Address
}

const KEY = 'currentSafe'
const watchers = new Set<(c: Chosen) => void>()

/** The chosen Safe among the member's Safes: the one chosen last while it is still among them,
 * else the first of them; none without a Safe. */
export async function currentSafe(db: IDBDatabase, joined: JoinedSafe[]): Promise<Chosen | null> {
  const c = await setting<Chosen>(db, KEY)
  const hit = c && joined.find((j) => j.chain === c.chain && j.safe.toLowerCase() === c.safe.toLowerCase())
  const s = hit ?? joined[0]
  return s ? { chain: s.chain, safe: getAddress(s.safe) } : null
}

/** Chooses a Safe, and notes when, so a Safe on several networks opens the one used last (lib/account-menu.ts, menuParts). */
export async function chooseSafe(db: IDBDatabase, chain: number, safe: Address): Promise<void> {
  const c = { chain, safe: getAddress(safe) }
  // Home's kept choice changes now, before the write, so no way back opens the Safe chosen before
  keepChosen(db, c)
  const was = await setting<Chosen>(db, KEY)
  if (was && was.chain === c.chain && was.safe.toLowerCase() === c.safe.toLowerCase()) return
  await putSetting(db, KEY, c)
  await updateSafe(db, c.chain, c.safe, { used: Date.now() })
  for (const f of watchers) f(c)
}

/** Calls `f` when another Safe is chosen; returns the way to stop. */
export function watchChosen(f: (c: Chosen) => void): () => void {
  watchers.add(f)
  return () => watchers.delete(f)
}
