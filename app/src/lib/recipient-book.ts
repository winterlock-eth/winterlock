// Recipient checks and local history independent of the Safe queue or signer.
import { type Address, getAddress } from 'viem'
import { all, putSetting, remove } from './db'

// --- look-alikes ---

/** At least this many hex digits the same at the start and at the end. */
export const LOOK_ALIKE_ENDS = 3
/** At most this many of the 40 hex digits different. */
export const LOOK_ALIKE_DIFFER = 4

export interface LookAlike {
  /** hex digits the same at the start, and at the end */
  lead: number
  trail: number
  /** hex digits that differ, of 40 */
  differ: number
}

/**
 * Whether two different addresses look alike. They do when
 *   - their first 3 and their last 3 hex digits are the same (letter case aside), or
 *   - at most 4 of their 40 hex digits differ.
 *
 * Why these numbers: people compare the ends of an address. Winterlock's short forms show 6 to 8
 * hex digits at each end, other wallets and explorers as few as 4. A look-alike that doesn't share
 * at least 3 digits at each end doesn't get past even a quick glance at both ends, so it isn't the
 * danger here. Matching k digits costs whoever makes one about 16^k tries, so 10 or 12 are within
 * reach; the check fires well below that. Two unrelated addresses share their first 3 and last 3
 * digits with a chance of 16^-6, about 1 in 17 million: against a history of 1,000 addresses, a
 * new recipient is flagged by chance about once in 17,000 transfers. The second rule catches an
 * address typed with a few wrong digits, wherever they are.
 */
export function lookAlike(a: string, b: string): LookAlike | null {
  const x = a.toLowerCase().replace(/^0x/, '')
  const y = b.toLowerCase().replace(/^0x/, '')
  if (x.length !== 40 || y.length !== 40 || x === y) return null
  let lead = 0
  while (lead < 40 && x[lead] === y[lead]) lead++
  let trail = 0
  while (trail < 40 && x[39 - trail] === y[39 - trail]) trail++
  let differ = 0
  for (let i = 0; i < 40; i++) if (x[i] !== y[i]) differ++
  return (lead >= LOOK_ALIKE_ENDS && trail >= LOOK_ALIKE_ENDS) || differ <= LOOK_ALIKE_DIFFER ? { lead, trail, differ } : null
}

// --- how the screens show an address, and a look-alike ---

/** Hex digits in bold at each end of an address as the screens show it: the parts to compare first. */
export const ADDRESS_BOLD = 8
/** Hex digits per group. */
export const ADDRESS_GROUP = 4

/** An address as the screens show it: checksummed, after "0x" in groups of 4 hex digits, the
 * first and last ADDRESS_BOLD in bold. `at`: where the group starts among the 40 digits. */
export function addressGroups(address: string): { text: string; at: number; bold: boolean }[] {
  const h = getAddress(address).slice(2)
  const out: { text: string; at: number; bold: boolean }[] = []
  for (let at = 0; at < 40; at += ADDRESS_GROUP) out.push({ text: h.slice(at, at + ADDRESS_GROUP), at, bold: at < ADDRESS_BOLD || at >= 40 - ADDRESS_BOLD })
  return out
}

export const TEXTS = {
  /** the look-alike warning, before sending; `how` from howAlike */
  lookAlike: (label: string, how: string) =>
    `This address only looks like ${label}: ${how} It may be a typing error, or an address someone made so that you copy it by mistake. Compare every character before you send.`,
  /** the look-alike warning, before adding to the address book */
  bookLookAlike: (label: string, how: string) =>
    `This address only looks like ${label}: ${how} It may be a typing error, or an address someone made so that you copy it by mistake. Compare every character before you add it: once it is in your address book, Winterlock no longer warns that it looks like another address.`,
  /** the same ends: all the bold characters, or some (both stand above the comparison, where the
   * characters that differ are marked) */
  sameBold: 'all the bold characters at both ends are the same, but it is another address: the marked characters differ.',
  sameEnds: (start: number, end: number) => `it starts with the same ${start} characters after 0x and ends with the same ${end}, but it is another address: the marked characters differ.`,
  /** a few characters different */
  fewDiffer: (n: number) => `only ${n} of their 40 characters after 0x ${n === 1 ? 'differs' : 'differ'}.`,
}

/** How a look-alike matches: all the bold characters at its ends (addressGroups), the characters it
 * shares at each end, or a few characters. The screens show it above the comparison of the two
 * addresses, the characters that differ marked. */
export function howAlike(k: LookAlike): string {
  if (k.lead >= LOOK_ALIKE_ENDS && k.trail >= LOOK_ALIKE_ENDS) return k.lead >= ADDRESS_BOLD && k.trail >= ADDRESS_BOLD ? TEXTS.sameBold : TEXTS.sameEnds(k.lead, k.trail)
  return TEXTS.fewDiffer(k.differ)
}

// --- the address book ---

const BOOK = 'addressbook:'
const SENT = 'recipients:'
/** The longest name the address book keeps. */
export const NAME_MAX = 60

export interface BookEntry {
  address: Address
  name: string
  at: number
  /** saved where the screen called it a contract: a transaction's details' "Contract" (a call's
   * other party), or Send's review of a contract it doesn't recognise as a wallet; its entry shows
   * a quiet "Contract" tag. Absent on any other entry. */
  contract?: true
}

/** The settings whose keys start with `prefix`, as their values. */
async function prefixed<T>(db: IDBDatabase, prefix: string): Promise<T[]> {
  const rows = await all<{ key: string; value: T }>(db, 'settings', IDBKeyRange.bound(prefix, `${prefix}￿`))
  return rows.map((r) => r.value)
}

/** A name as the address book keeps it: one line, no control characters, at most NAME_MAX. */
export function bookName(s: string): string {
  return s.replace(/[\u0000-\u001f\u007f-\u009f​-‏‪-‮⁦-⁩]/g, ' ').replace(/\s+/g, ' ').trim().slice(0, NAME_MAX)
}

/** The address book, by name. */
export async function addressBook(db: IDBDatabase): Promise<BookEntry[]> {
  return (await prefixed<BookEntry>(db, BOOK)).sort((a, b) => a.name.localeCompare(b.name) || a.address.localeCompare(b.address))
}

/** Adds an address to the address book, or renames it there; `contract`, tagged as a contract. */
export async function putBookEntry(db: IDBDatabase, address: string, name: string, contract = false): Promise<BookEntry> {
  const e: BookEntry = { address: getAddress(address), name: bookName(name), at: Date.now(), ...(contract ? { contract: true as const } : {}) }
  await putSetting(db, `${BOOK}${e.address.toLowerCase()}`, e)
  return e
}

export function removeBookEntry(db: IDBDatabase, address: string): Promise<void> {
  return remove(db, 'settings', `${BOOK}${address.toLowerCase()}`)
}

// --- recipients this browser signed a transfer to ---

export interface SentTo {
  address: Address
  chain: number
  safe: Address
  at: number
}

/** Keeps that a transfer to `to` from `safe` was signed here. */
export function recordRecipient(db: IDBDatabase, chain: number, safe: Address, to: Address): Promise<void> {
  const r: SentTo = { address: getAddress(to), chain, safe: getAddress(safe), at: Date.now() }
  return putSetting(db, `${SENT}${r.address.toLowerCase()}`, r)
}

export function sentTo(db: IDBDatabase): Promise<SentTo[]> {
  return prefixed<SentTo>(db, SENT)
}

/** Whether `target` is already known to this browser (own addresses, address book, or previous
 * transfers), and any known addresses that look like it. */
export async function checkKnownAddress(
  db: IDBDatabase,
  own: readonly Address[],
  target: Address,
): Promise<{ known: boolean; similar: Address[] }> {
  const [book, sent] = await Promise.all([addressBook(db), sentTo(db)])
  const addresses = new Set([...own.map(getAddress), ...book.map((e) => e.address), ...sent.map((e) => e.address)])
  const to = getAddress(target)
  const known = addresses.has(to)
  const similar = known ? [] : [...addresses].filter((a) => lookAlike(to, a))
  return { known, similar }
}
