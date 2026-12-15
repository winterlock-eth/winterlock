import type { Address } from 'viem'

type Evidence = { address: Address; kind: string; quantumSafe: boolean | null }

/** Use only with verified Safe configuration and signer evidence from the same
 * chain snapshot. Unknown and nested signers count against the badge. A nested
 * Safe's "protected" verdict alone doesn't establish a verified quorum. */
export function hasVerifiedQuorum({ threshold, signers, modules, verdict }: {
  threshold: number
  signers: readonly Evidence[]
  modules: number
  verdict: { kind: string }
}): boolean {
  if (modules !== 0 || verdict.kind !== 'protected' || !Number.isSafeInteger(threshold) || threshold < 1) return false
  if (new Set(signers.map(s => s.address.toLowerCase())).size !== signers.length) return false
  const verified = signers.filter(s => s.quantumSafe === true && (s.kind === 'hash-based' || s.kind === 'lattice')).length
  return verified >= threshold && signers.length - verified < threshold
}

export const QUORUM_WORDS = 'Verified hash-based or lattice signers can meet the threshold. Other signers alone cannot.'
