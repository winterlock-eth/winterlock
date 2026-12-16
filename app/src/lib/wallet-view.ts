// What the screens of a member's own Winterlock Wallet (lib/solo.ts) show first: the choices that
// follow from the wallet's balances and its owners, kept apart from the screens so they are tested.

import { getAddress, isAddress } from 'viem'
import { setting } from './db'

/** The names this file gives (#69, #145), in one place for the wording read. */
const TEXTS = {
  wallet: 'Winterlock Wallet',
  /** a team Safe beside its address */
  safe: 'Safe',
  /** a team Safe, with its short address */
  team: (short: string) => `Safe ${short}`,
  /** a team Safe given a name, as the bar names it, with its short address */
  named: (name: string, short: string) => `Safe: ${name}, ${short}`,
  /** a team Safe in a sentence ("Sign as the Safe") */
  theSafe: 'the Safe',
}

/** Whether a Safe's screens use the Winterlock Wallet's short layout: the member's own Safe while it
 * has one owner and a threshold of 1. A team Safe, or the own Safe once it has more owners, keeps
 * the full one. */
export function plainWallet(own: boolean, threshold: number | undefined): boolean {
  return own && threshold === 1
}

/** Whether the home shows the row of what waits ("2 waiting · Review"): while something is pending,
 * or a queue didn't answer. */
export function showWaiting(pending: number, queueAway: boolean): boolean {
  return pending > 0 || queueAway
}

/** How the home's row of what waits says its count where it is said apart (lib/activity.ts,
 * waitShown's split): 'chips', a chip for each, "2 to sign" in amber and "1 waiting" in the pending
 * chip, the look (Q147); 'line', one chip, "2 to sign · 1 waiting", kept on the play page for now. */
export const PENDING_LOOKS = ['chips', 'line'] as const
export type PendingLook = (typeof PENDING_LOOKS)[number]
export const PENDING_LOOK_KEY = 'home:pendingLook'

/** The look this browser's setting chooses, the chips where none is set. */
export async function pendingLook(db: IDBDatabase): Promise<PendingLook> {
  const v = await setting<string>(db, PENDING_LOOK_KEY).catch(() => undefined)
  return (PENDING_LOOKS as readonly string[]).includes(v ?? '') ? (v as PendingLook) : PENDING_LOOKS[0]
}

/** How the waiting screen marks an entry that waits for this browser's signer, in its own box in
 * To sign's amber tint (design/components.css, 51; Q148), compared on the play page: 'dot', an
 * amber dot at the end of its first line; 'chip', "Your signature" in an amber chip there; 'bar',
 * an amber bar on the box's leading edge, and the dot. The entries that wait on the others stay
 * plain rows. */
export const SIGN_LOOKS = ['dot', 'chip', 'bar'] as const
export type SignLook = (typeof SIGN_LOOKS)[number]
export const SIGN_LOOK_KEY = 'waiting:signLook'

/** The look this browser's setting chooses, the dot where none is set. */
export async function signLook(db: IDBDatabase): Promise<SignLook> {
  const v = await setting<string>(db, SIGN_LOOK_KEY).catch(() => undefined)
  return (SIGN_LOOKS as readonly string[]).includes(v ?? '') ? (v as SignLook) : SIGN_LOOKS[0]
}

/** Whether this browser's one-time keys for a Safe run low, so the home shows its key tree: a
 * tenth of the tree's nonces left, or 16, whichever is more. */
export function keysLow(left: number, capacity: number): boolean {
  return left <= Math.max(16, Math.floor(capacity / 10))
}

/** An address in short, as the switcher shows it: 0x53fB19…E701e8. Six characters at each end at
 * least: address poisoning makes look-alikes with the same four. */
export const shortAddress = (a: string) => `${a.slice(0, 8)}…${a.slice(-6)}`

/** A Safe's name where its address shows beside it (the switcher's rows, the owner's list, a site's
 * choice of Safe): the name the member gave it in the switcher (lib/account-menu.ts, renameSafe),
 * else its own: the member's own Safe is their Winterlock Wallet, a team Safe "Safe" (#145). */
export function accountName(own: boolean, name?: string): string {
  return name || (own ? TEXTS.wallet : TEXTS.safe)
}

/** A Safe's name where it stands alone (the home's title, the address label): the member's own Safe
 * is their Winterlock Wallet; a team Safe is "Safe" with its short address, so that several of them
 * don't look alike (#69), and one given a name is "Safe: " and the name, as the bar names it, its
 * short address after it (#145). */
export function safeName(own: boolean, safe: string, name?: string): string {
  if (own) return accountName(true, name)
  const short = shortAddress(isAddress(safe, { strict: false }) ? getAddress(safe) : safe)
  return name ? TEXTS.named(name, short) : TEXTS.team(short)
}

/** A team Safe in a sentence ("Sign as …", "From …", "sees … 0x7b7198…2A37cC"): the name the member
 * gave it, else "the Safe" (#145). */
export function theSafe(name?: string): string {
  return name || TEXTS.theSafe
}
