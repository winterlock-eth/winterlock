// Whether this browser can sign for an account, which turns its Send on or off (#192). Home decides
// it from its read of the Safe (lib/admin-flows.ts, adminSafeView) and keeps the decision here for
// the session, per signer, chain and Safe, so a token's page opened from Home's rows turns its Send
// off the same way, with the same words, at once; the page reads the Safe once too, and its decision
// replaces the one kept. Only the words are kept, never the key tree.

import type { Address } from 'viem'
import type { AdminSafeView } from './admin-flows'
import type { AdminDeviceRecord } from './db'

/** Why Send is off, as the titles of Home's panels say it, in one place for the wording read. */
export const SEND_OFF = {
  notSigner: 'Ask your team to add you',
  unavailable: 'Signing unavailable here',
  noKeys: 'No one-time keys here yet',
  exhausted: 'Payment keys exhausted',
}

/** Why Send is off for an account read as `v`; null where this browser can sign: with one-time keys
 * left, or for a wallet still to be created where its chain has no problem (there the problem is
 * the reason, as Home's panel says it). */
export function whyNoSend(v: AdminSafeView): string | null {
  if (v.tree && v.left > 0) return null
  if (v.toCreate) return v.problem || null
  if (!v.isOwner) return SEND_OFF.notSigner
  if (v.problem) return SEND_OFF.unavailable
  return v.tree ? SEND_OFF.exhausted : SEND_OFF.noKeys
}

const kept = new Map<string, string | null>()
const keyOf = (dev: AdminDeviceRecord, chain: number, safe: Address) => `${dev.owner}/${dev.publicKey}/${chain}/${safe}`.toLowerCase()

/** Why Send is off for `safe` on `chain` as read in `v` (whyNoSend), kept for the session. */
export function noteSend(dev: AdminDeviceRecord, chain: number, safe: Address, v: AdminSafeView): string | null {
  return keepSend(dev, chain, safe, whyNoSend(v))
}

/** Keeps `why` Send is off for `safe` on `chain` (null: on) for the session, as noteSend does from a
 * read: the play page's way to say it for a network it reads through a stand-in and can't read the
 * Safe on (lib/account-networks.ts, NETWORKS_STAND_IN). */
export function keepSend(dev: AdminDeviceRecord, chain: number, safe: Address, why: string | null): string | null {
  kept.set(keyOf(dev, chain, safe), why)
  return why
}

/** What noteSend kept for `safe` on `chain` this session; undefined where nothing is kept. */
export const keptSend = (dev: AdminDeviceRecord, chain: number, safe: Address): string | null | undefined => kept.get(keyOf(dev, chain, safe))
