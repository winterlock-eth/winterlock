import type { UseRecord } from './db'
import { keysLeft } from './replace'

/** This browser's one-time keys at a nonce, from its key log. */
export interface KeysAt {
  nonce: number
  /** the keys left there (2, 1 or 0); null for a nonce outside the tree */
  left: number | null
  /** the SafeTx hashes its keys there signed, in lower case */
  signed: string[]
}

/** How a signature at the nonce is asked for: a click, a hold (it uses the last key there), or not
 * at all (no key left there for it). */
export type SignStep = 'click' | 'hold' | 'none'

/** This browser's keys at `nonce`, from the uses its key log holds for `tree`. */
export function keysAt(tree: { start: number; height: number }, uses: Pick<UseRecord, 'keyIndex' | 'hash'>[], nonce: number): KeysAt {
  const left = keysLeft(tree, uses, nonce)
  const first = 2 * (nonce - tree.start)
  const signed = left === null ? [] : uses.filter((u) => Number(u.keyIndex) === first || Number(u.keyIndex) === first + 1).map((u) => u.hash.toLowerCase())
  return { nonce, left, signed }
}

/**
 * How the member's click signs `hash` at the nonce of `k`: a click while a key is to spare there or
 * this browser signed this same hash there before; a hold for the last key; 'none' when no key is
 * left for it. `hash` unknown (a cancel that may confirm another owner's): counted as a new one.
 * Null when it can't be told (no tree, a nonce outside it): the button stays as it is, and the
 * signing flow refuses what it must.
 */
export function signStep(k: KeysAt | null, hash?: string): SignStep | null {
  if (!k || k.left === null) return null
  if (hash && k.signed.includes(hash.toLowerCase())) return 'click'
  return k.left >= 2 ? 'click' : k.left === 1 ? 'hold' : 'none'
}
