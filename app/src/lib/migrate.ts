// Where a Safe stands on its way to Winterlock signers (screens/check.tsx, the path under a Safe's
// check), from its signers as the check read them on the chain (lib/safe-check.ts): your signer
// added, then the Safe tried here, then the old signers replaced. An old signer is any but yours,
// one the check proves hash-based, or one the wallet's read labels a Winterlock signer: a contract
// the check can't tell counts as old. No words here: the screen writes its own.

import { type Address, isAddressEqual } from 'viem'
import type { SignerKinds } from '../screens/owners'
import type { SafeSigners } from './safe-check'

export interface Migration {
  /** your Winterlock signer is one of the Safe's signers */
  added: boolean
  /** the old signers, in the Safe's order */
  old: Address[]
  /** you are a signer, and the old signers are too few to reach the threshold on their own */
  replaced: boolean
}

/** The Safe's way, or null where there is none to show: a Safe the check doesn't take for one (not
 * of Safe's official contracts, never set up), and one you don't sign for whose old signers can't
 * reach the threshold already, with nothing to replace. */
export function migration(r: SafeSigners, you: Address, kinds: SignerKinds = {}): Migration | null {
  if (r.verdict.kind === 'cannot-tell' && r.verdict.reasons.some((x) => x === 'unofficial-safe' || x === 'no-threshold')) return null
  const added = r.signers.some((s) => isAddressEqual(s.address, you))
  const old = r.signers.filter((s) => !isAddressEqual(s.address, you) && s.quantumSafe !== true && kinds[s.address.toLowerCase()]?.kind !== 'winterlock').map((s) => s.address)
  const few = old.length < r.threshold
  return !added && few ? null : { added, old, replaced: added && few }
}
