// What the switcher shows (screens/switcher.tsx), kept apart from the screen so it is tested: the
// screens it stands on, the account's two lines, the parts of its menu (the member's wallet, then
// the Safes used last and the others under "Show all", a row an address, #195), a Safe's own menu,
// and its name and whether it is hidden, kept in the list of the member's Safes
// (lib/admin-join.ts); and where something waits for the signer's signature, the count badge's
// number.

import { type Address, isAddressEqual } from 'viem'
import { buildNetworks, namesOf } from './account-networks'
import { type JoinedSafe, updateSafe } from './admin-join'
import { chainById } from './chains'
import type { Chosen } from './current'
import { bookName } from './recipients'
import { isSoloSafe } from './solo'
import { waitingKey } from './waiting-badge'
import { accountName } from './wallet-view'

/** The switcher's words, in one place for the wording read. */
export const TEXTS = {
  /** the member's own wallet, and a team Safe, whose short address is the line under its name */
  wallet: 'Winterlock Wallet',
  team: 'Safe',
  /** a team Safe given a name, on the toggle's first line (barName) */
  teamNamed: (name: string) => `Safe: ${name}`,
  /** the label over the Safes, and the control that shows the rest of them */
  safes: 'Safes',
  all: 'Show all',
  /** beside a hidden Safe's name, under "Show all" */
  hidden: 'Hidden',
  /** the name of a Safe's own menu and of its button */
  options: (name: string) => `Options for ${name}`,
  /** a Safe's own menu */
  rename: 'Rename',
  copy: 'Copy address',
  explorer: 'View on the explorer',
  hide: 'Hide from this list',
  show: 'Show again',
  /** said once the address is copied */
  copied: 'Copied',
  /** the rename form */
  name: 'Name',
  save: 'Save',
  cancel: 'Cancel',
  /** the count badge of what waits for the signer's signature (design/components.css, 51): its
   * words on a row, on "Show all" and on Activity's round action; on the toggle, where it counts the
   * other accounts, `elsewhere` follows them */
  toSign: (n: number) => `${n} to sign`,
  elsewhere: ' in your other accounts',
}

/** How many Safes the switcher lists before "Show all". */
export const RECENT = 3

/** Whether the switcher stands under the screen bar at `hash` (location.hash): not on a site's
 * request (#/dapp), which decides for one account, nor on the join screens (#/join and every route
 * under it), where the member adds a Safe rather than chooses one, nor on a token's page
 * (#/safe/<chain>/<address>/token/...), a detail of the account its home has chosen
 * (design/components.css, 27). */
export const switcherShown = (hash: string) => hash !== '#/dapp' && hash !== '#/join' && !hash.startsWith('#/join/') && !/^#\/safe\/[^/]+\/[^/]+\/token\//.test(hash)

/** A row of the switcher's menu: one address (#195, Max's Q63), as the entry of the list it opens,
 * the one chosen or else the one used last, with every entry of that address in the list
 * (`entries`, the one it opens first): the member may have it on more than one network. */
export type MenuRow = JoinedSafe & { entries: JoinedSafe[] }

/** The parts of the switcher's menu: the member's wallet, one row; the Safes used last, the one
 * chosen first; and under "Show all" the other Safes, the hidden ones last. A row an address. */
export interface MenuParts {
  wallets: MenuRow[]
  recent: MenuRow[]
  more: MenuRow[]
}

const same = (s: { chain: number; safe: Address }, c: Chosen | null) => !!c && s.chain === c.chain && isAddressEqual(s.safe, c.safe)

export function menuParts(list: JoinedSafe[], owner: Address, chosen: Chosen | null): MenuParts {
  // the one chosen is the one used last, also where it was chosen before the list noted its use
  const last = (s: JoinedSafe) => (same(s, chosen) ? Infinity : (s.used ?? s.at))
  const rows: MenuRow[] = []
  for (const s of [...list].sort((a, b) => last(b) - last(a))) {
    const row = rows.find((r) => isAddressEqual(r.safe, s.safe))
    if (row) row.entries.push(s)
    else rows.push({ ...s, entries: [s] })
  }
  const safes = rows.filter((s) => !isSoloSafe(s.safe, owner))
  const shown = safes.filter((s) => !s.hidden)
  return { wallets: rows.filter((s) => isSoloSafe(s.safe, owner)), recent: shown.slice(0, RECENT), more: [...shown.slice(RECENT), ...safes.filter((s) => s.hidden)] }
}

/** An account's two lines in the switcher: its name (with the chevron, in the bar), then its
 * networks' logos (lib/account-networks.ts; ui.tsx, NetworkMarks) and the short address. `said`:
 * the words for a screen reader before the address, the networks' names. */
export interface Lines {
  name: string
  chains: number[]
  said: string
}

/** The lines of the account `s`, on the networks `chains` (its own network where none are given):
 * every network it is on, or the one a screen acts on. The member's own wallet reads the same before
 * its first transfer out creates it (#99): it can receive already, so no note says it isn't created
 * yet. */
export function accountLines(s: { chain: number; safe: Address; name?: string }, owner: Address, chains: number[] = [s.chain]): Lines {
  return {
    name: accountName(isSoloSafe(s.safe, owner), s.name),
    chains,
    said: `${namesOf(chains)} · `,
  }
}

/** The network the screen at `hash` (location.hash) acts on: on a screen under an account's home
 * (#/safe/<chain>/<address>/…: its signers, its queue, a transaction, Send's form, a replacement's
 * list at its nonce, a token's page), that network, the one the bar's indicator shows then; null
 * elsewhere, where it shows every network the account is on, as on its home, on Activity, which
 * lists them all, and on Send's list, which holds every network's rows (#195). */
export function actsOn(hash: string): number | null {
  const m = /^#\/safe\/(\d+)\/0x[0-9a-fA-F]{40}\/(?!activity(?:[/?]|$)|send\/?$)./.exec(hash)
  return m ? Number(m[1]) : null
}

/** The account at hand's first line on the switcher's toggle, in the bar: a team Safe "Safe: " and
 * the name it was given, or "Safe" while it has none, so it isn't taken for the member's own wallet,
 * which keeps its name alone. A long name is cut with "…" by the line's CSS
 * (design/components.css, 27), never here. The menu's rows keep accountLines' name. */
export function barName(s: { chain: number; safe: Address; name?: string }, owner: Address): string {
  if (isSoloSafe(s.safe, owner)) return accountLines(s, owner).name
  return s.name ? TEXTS.teamNamed(s.name) : TEXTS.team
}

/** What a Safe's own menu holds, in order; the explorer's link only on a chain with one. */
export type SafeAction = 'rename' | 'copy' | 'explorer' | 'hide' | 'show'

export function safeActions(s: { chain: number; hidden?: boolean }): SafeAction[] {
  return ['rename', 'copy', ...(chainById(s.chain).explorer ? (['explorer'] as const) : []), s.hidden ? 'show' : 'hide']
}

/** The Safe's page on its chain's explorer, or null on a chain with none. */
export function explorerUrl(chain: number, safe: Address): string | null {
  const base = chainById(chain).explorer
  return base ? `${base}/address/${safe}` : null
}

/** Gives a Safe the name `name` in the switcher, as the address book keeps one (one line, no
 * control characters, at most its length); left empty, the Safe has its own name back. */
export function renameSafe(db: IDBDatabase, chain: number, safe: Address, name: string): Promise<void> {
  return updateSafe(db, chain, safe, { name: bookName(name) || undefined })
}

/** Leaves a Safe out of the switcher's list (`hidden`), or puts it back. */
export function hideSafe(db: IDBDatabase, chain: number, safe: Address, hidden: boolean): Promise<void> {
  return updateSafe(db, chain, safe, { hidden: hidden || undefined })
}

/** What waits for the signer's signature in an account, as the background counted it (lib/waiting-
 * badge.ts, waitingForYou): 0 where nothing does. */
export const waitsIn = (counts: ReadonlyMap<string, number>, s: { chain: number; safe: string }) => counts.get(waitingKey(s.chain, s.safe)) ?? 0

/** What waits for the signer's signature in `accounts` but the one `chosen`, on any of its networks,
 * and those hidden from the list (which the background doesn't watch): the toggle's badge counts the
 * other accounts, and "Show all"'s those under it. The chosen account's other networks count on its
 * Home's Activity badge alone (waitsOnOthers, #195). */
export function waitsAmong(counts: ReadonlyMap<string, number>, accounts: readonly JoinedSafe[], chosen: Chosen | null = null): number {
  return accounts.filter((s) => !s.hidden && !(chosen && isAddressEqual(s.safe, chosen.safe))).reduce((n, s) => n + waitsIn(counts, s), 0)
}

/** What waits for the signer's signature in the account `safe` on the build's networks but `chain`,
 * as the background counted it from their queues: Home's Activity badge adds it to what Home's own
 * read of `chain`'s queue found (screens/safe-home.tsx, #195). */
export const waitsOnOthers = (counts: ReadonlyMap<string, number>, chain: number, safe: string) =>
  buildNetworks()
    .filter((c) => c !== chain)
    .reduce((n, c) => n + waitsIn(counts, { chain: c, safe }), 0)
