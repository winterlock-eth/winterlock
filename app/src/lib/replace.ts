// Read-only replacement planning for trees with two one-time keys per nonce.
import { type Address, zeroAddress, zeroHash } from 'viem'
import type { Hex, UseRecord } from './db'
import { Refused } from './keylog'
import { type Queues, roomAt } from './queues'
import { safeTx } from './safe'

/** The one-time keys a tree has at each nonce. */
export const KEYS_PER_NONCE = 2

/**
 * This browser's one-time keys left at `nonce` (2, 1 or 0), from the uses its key log holds for
 * `tree`; null for a nonce outside the tree.
 */
export function keysLeft(tree: { start: number; height: number }, uses: Pick<UseRecord, 'keyIndex'>[], nonce: number): number | null {
  const k = nonce - tree.start
  if (!Number.isSafeInteger(k) || k < 0 || k >= 2 ** (tree.height - 1)) return null
  const first = 2 * k
  const used = new Set(uses.map((u) => Number(u.keyIndex)).filter((i) => i === first || i === first + 1)).size
  return Math.max(0, KEYS_PER_NONCE - used)
}

export interface NonceOption {
  nonce: number
  /** the next free nonce: nothing is pending there */
  next: boolean
  /** the transactions pending there */
  pending: number
  /** this browser's one-time keys left there; null outside its key tree (or without one) */
  left: number | null
  /** why the relayer's queue would refuse another proposal of this owner there, or null */
  room: string | null
  /** the SafeTx hashes of the transactions pending there (nonceChoices sets them) */
  hashes?: Hex[]
}

export interface NonceChoices {
  /** Offline counts reflect only the signatures returned to this browser. */
  offline?: true
  /** the Safe's nonce */
  safeNonce: number
  /** the next free nonce */
  next: number
  /** the open nonces in order, then the next free one */
  options: NonceOption[]
}

/** The nonces a new transaction can take, from the Safe's nonce, the nonces of its pending
 * transactions, and this browser's tree and its uses; no queue room counted yet. */
export function choicesFrom(safeNonce: number, pendingNonces: number[], tree: { start: number; height: number } | null, uses: Pick<UseRecord, 'keyIndex'>[]): NonceChoices {
  const count = new Map<number, number>()
  for (const n of pendingNonces) if (n >= safeNonce) count.set(n, (count.get(n) ?? 0) + 1)
  const open = [...count.keys()].sort((a, b) => a - b)
  const next = Math.max(safeNonce, ...open.map((n) => n + 1))
  const options = [...open, next].map((n) => ({ nonce: n, next: n === next, pending: count.get(n) ?? 0, left: tree ? keysLeft(tree, uses, n) : null, room: null }))
  return { safeNonce, next, options }
}

/** Why the relayer's queue would refuse another proposal by `owner` at `nonce` (roomAt, with a
 * transaction it doesn't hold yet), or null. */
export async function roomFor(q: Queues, safe: Address, nonce: number, owner: Address): Promise<string | null> {
  try {
    await roomAt(q, safe, safeTx({ to: zeroAddress, value: 1n, nonce: BigInt(nonce) }), zeroHash, owner)
    return null
  } catch (e) {
    return e instanceof Error ? e.message : String(e)
  }
}

/** What a new transaction at a nonce is: a replacement (a proposal, or a 1-of-1 Safe's transfer),
 * a cancel, or a 1-of-1 Safe's queued transaction signed again to pay the relayer (resignAt), which
 * the relayer is handed at once: no room in its queue is needed for it. */
export type NewAt = 'replace' | 'cancel' | 'resign'

/** Why this browser can't put a new transaction at `nonce` (a replacement there, a cancel, or a
 * transaction signed again), or null: only an open nonce or the next free one, where it has a key
 * left. */
export function refusal(c: NonceChoices, nonce: number, what: NewAt): string | null {
  if (nonce < c.safeNonce) return `Nonce ${nonce} is used already (the Safe is at nonce ${c.safeNonce}).`
  const o = c.options.find((x) => x.nonce === nonce)
  if (!o) return `Nothing is pending at nonce ${nonce}, and it isn’t the next free one (${c.next}). A new transaction goes at a nonce where one is pending, to replace it, or at the next free one.`
  if (what !== 'replace' && o.next) return `Nothing is pending at nonce ${nonce}: there is nothing to ${what === 'cancel' ? 'cancel' : 'sign again'}.`
  if (c.offline && o.left === null) return `Nonce ${nonce} is outside the offline device’s key tree.`
  if (c.offline && o.left === 0) return `The offline device has already signed twice at nonce ${nonce}. Use a previously signed transaction or another paired device.`
  if (o.left === null) return `Nonce ${nonce} is outside this browser’s key tree for the Safe: it can’t sign there.`
  if (o.left === 0) return `This browser has used both its one-time keys for nonce ${nonce}: it can sign no other transaction there.`
  if (o.left === 1 && what !== 'cancel') return 'The last one-time key at this nonce is reserved for cancellation.'
  if (what === 'replace' && o.room) return o.room
  return null
}

/** Refuses unless `nonce` is still a choice for `what` with the keys the screen showed (`shown`). */
export function recheck(c: NonceChoices, nonce: number, shown: number, what: NewAt): void {
  const why = refusal(c, nonce, what)
  if (why) throw new Refused(why)
  const left = c.options.find((o) => o.nonce === nonce)!.left
  if (left !== shown)
    throw new Refused(`The one-time keys for nonce ${nonce} changed since the screen showed them: ${left} left now. Look at the screen again before you sign.`)
}
