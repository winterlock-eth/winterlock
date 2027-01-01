// The page's own plain sentences, beside the library's (../lib/explain.ts): what a finding means,
// the answer for a Safe whose owners are Safes, and the three ways to change who can sign. Pure
// functions of a report, no DOM.

import { type Finding } from '../lib/findings'
import type { AccountReport, SafeReport } from '../lib/types'

const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`

/** What a finding means, in one short sentence. */
export function findingMeaning(f: Finding): string {
  switch (f.id) {
    case 'private-key-known':
      return 'Anyone can already sign with it: no attack on the key is needed.'
    case 'signed-on-chain':
      return 'A public key alone signs nothing. It becomes a risk if someone can work out the private key from it.'
    case 'signed-in-public':
      return 'A signature shows its public key even when it never reached the chain.'
    case 'written-in':
      return 'The public key is there to read before the first signature.'
    case 'same-key':
      return 'Replacing the key in one Safe leaves it an owner of the others.'
    case 'another-way-in':
      if (f.items.every((i) => i.way === 'modules')) {
        const nested = f.items.every((i) => i.via.length > 0)
        return `A module can act without the owners’ signatures, within its own rules.${nested ? ' Here it belongs to a Safe among the owners.' : ''}`
      }
      return 'Something besides a plain key can act or sign here, by rules the check doesn’t read.'
  }
}

/** The answer as the page's headline says it: what it means for the reader, not the check's name
 * for it, which stands above it. Null where that name already says all the check knows. */
export function safeHeadline(r: SafeReport): string | null {
  switch (r.verdict.kind) {
    case 'exposed':
      return r.owners.some((o) => o.class === 'exposed' && 'published' in o.facts && o.facts.published)
        ? 'Some of this Safe’s private keys are public'
        : 'A quantum computer could sign for this Safe'
    case 'exposed-as-owners-sign':
      return 'Too few keys are exposed yet. Signing will change that.'
    case 'protected':
      return 'A hash-based key must always sign'
    case 'cannot-tell':
      return null
  }
}

export function accountHeadline(r: AccountReport): string | null {
  const f = r.facts
  if (f.kind !== 'key' && f.kind !== 'delegated-key') return null
  if (f.published) return 'Anyone can sign for this wallet'
  if (r.class === 'exposed') return 'A quantum computer could sign for this wallet'
  return r.class === 'not-known' ? 'We found no public key for this address here' : null
}

/** Under the headline: the numbers behind it, and that nobody is known to be able to do it. */
export function safeLine(r: SafeReport): string | null {
  const v = r.verdict
  if (v.kind !== 'exposed' || r.owners.some((o) => o.facts.kind === 'safe')) return null
  const published = r.owners.filter((o) => o.class === 'exposed' && (o.facts.kind === 'key' || o.facts.kind === 'delegated-key') && o.facts.published).length
  if (published >= v.threshold) {
    if (v.owners === 1) return 'Its only signer’s private key is public: anyone can sign for it.'
    return published === 1
      ? `It needs ${v.threshold} of its ${v.owners} signers, and 1 has a published private key: anyone can sign for it and reach the threshold.`
      : `It needs ${v.threshold} of its ${v.owners} signers, and ${published} have published private keys: anyone can sign for them and reach the threshold.`
  }
  if (published > 0) {
    const rest = v.exposed - published
    const pub = published === 1 ? '1 has a published private key, so anyone can sign for it' : `${published} have published private keys, so anyone can sign for them`
    const other = rest === 1 ? '1 more has shown its public key' : `${rest} more have shown their public key`
    return `It needs ${v.threshold} of its ${v.owners} signers. ${pub}; ${other}. A strong enough computer could work out the private ${rest === 1 ? 'key' : 'keys'} from that. None that we know of can.`
  }
  if (v.owners === 1) return 'Its only signer has already shown its public key. A strong enough computer could work out the private key from it. None that we know of can.'
  return `It needs ${v.threshold} of its ${v.owners} signers, and ${v.exposed} ${v.exposed === 1 ? 'has' : 'have'} already shown ${v.exposed === 1 ? 'its' : 'their'} public key. A strong enough computer could work out the private ${v.exposed === 1 ? 'key' : 'keys'} from that. None that we know of can.`
}

/** The same for a wallet of one key; null leaves it to the library's sentence. */
export function accountLineFor(r: AccountReport): string | null {
  const f = r.facts
  if ((f.kind !== 'key' && f.kind !== 'delegated-key') || f.published || r.class !== 'exposed') return null
  return 'Its key has already shown its public key. A strong enough computer could work out the private key from it. None that we know of can.'
}

export interface Next {
  title: string
  text: string
}

/** What to do, for a Safe whose old keys can sign alone: the one way that keeps the threshold, in
 * numbers. The other ways are folded under it. */
export function nextFor(r: SafeReport, p: Paths): Next {
  const n = p.replace
  const all = n === r.owners.length
  return {
    title: all ? (n === 1 ? 'Replace its signer' : `Replace all ${n} signers`) : `Replace ${n} of its ${r.owners.length} signers`,
    text: `Swap ${n === 1 ? (all ? 'it for a hash-based key' : 'one for a hash-based key') : `${all ? 'them' : n} for hash-based keys`}, and the old keys can’t sign on their own any more. The address, the funds and the threshold stay the same.${r.owners.some((o) => o.facts.kind === 'safe') ? ' A signer that is a Safe can change its own signers instead.' : ''}`,
  }
}

/** Beside the steps, where a module could act whatever the signers are. */
export function moduleLine(r: SafeReport): string | null {
  if (!r.modulesComplete) return 'We couldn’t read this Safe’s modules. A module can act without any signer.'
  if (r.modules.length === 0) return null
  return `Look at its ${r.modules.length === 1 ? 'module' : `${r.modules.length} modules`} too: a module can act without any signer.`
}

/** The answer in a sentence or two when a Safe among the owners is exposed: a Safe has no public
 * key of its own, its owners do. Null when the library's sentence says it all. */
export function nestedLine(r: SafeReport): string | null {
  if (r.verdict.kind !== 'exposed') return null
  const exposed = r.owners.filter((o) => o.class === 'exposed')
  const safes = exposed.flatMap((o) => (o.facts.kind === 'safe' ? [o.facts.report] : []))
  if (safes.length === 0) return null
  if (r.owners.length === 1) {
    const c = safes[0]
    const needs = c.threshold === c.owners.length ? `all ${c.owners.length} of its owners` : `${c.threshold} of its ${c.owners.length} owners`
    return `This Safe’s only owner is another Safe, which needs ${needs}. Enough of those owners are exposed to sign for both Safes.`
  }
  const keys = exposed.length - safes.length
  const which = exposed.length === r.owners.length ? `All ${exposed.length}` : `${exposed.length}`
  const parts = [keys > 0 && `${keys} by ${keys === 1 ? 'its' : 'their'} own public key${keys === 1 ? '' : 's'}`, `${safes.length} as ${safes.length === 1 ? 'a Safe' : 'Safes'} whose owners are exposed`].filter(Boolean)
  return `This Safe needs ${r.threshold} of its ${r.owners.length} owners. ${which} are exposed, ${parts.join(' and ')}: enough to reach the threshold.`
}

export interface Path {
  id: 'add' | 'add-and-raise' | 'replace'
  title: string
  /** The outcome in a few words, and its state: pending while the old keys can still sign alone. */
  outcome: string
  state: 'pending' | 'protected'
  text: string
  more: string[]
}

export interface Paths {
  /** The owners and threshold path 2 arrives at. */
  raised: { threshold: number; owners: number }
  /** How many old keys path 3 has to replace. */
  replace: number
  paths: Path[]
  modules: string
}

/** Whether a Safe among the owners, at any depth the library read, has a module enabled. */
const nestedModules = (r: SafeReport): boolean => r.owners.some((o) => o.facts.kind === 'safe' && (o.facts.report.modules.length > 0 || nestedModules(o.facts.report)))

/** The three ways to change who can sign, with this Safe's numbers; null when they don't apply: the
 * Safe's code isn't verified, or the old keys can't reach the threshold as it is. */
export function pathsFor(r: SafeReport): Paths | null {
  const n = r.owners.length
  // the owners the check can't classify count as old keys: they might be
  const old = r.verdict.vulnerable + r.verdict.unknown
  if (!r.official.proxy || !r.official.singleton || r.threshold < 1 || old < r.threshold) return null
  const owners = n + 1
  const threshold = old + 1
  const replace = old - r.threshold + 1
  const nested = r.owners.some((o) => o.facts.kind === 'safe')
  const unclassified = r.verdict.unknown > 0 ? [`This counts ${count(r.verdict.unknown, 'owner')} the check can’t classify as ${r.verdict.unknown === 1 ? 'an old key' : 'old keys'}, to be careful.`] : []
  return {
    raised: { threshold, owners },
    replace,
    paths: [
      {
        id: 'add',
        title: 'Add a key',
        outcome: 'Protects nothing on its own',
        state: 'pending',
        text: `Add a hash-based key as one more owner and leave the threshold at ${r.threshold}. The old keys can still sign without it.`,
        more: [
          `The Safe would need ${r.threshold} of ${owners} owners instead of ${r.threshold} of ${n}. That is one more key that can sign, and none that must.`,
          'It is still a useful first step: you can try the new key while everything keeps working.',
        ],
      },
      {
        id: 'add-and-raise',
        title: 'Add a key and raise the threshold',
        outcome: `Helps from ${threshold} of ${owners}`,
        state: 'protected',
        text: `This helps only once the old keys can’t reach the threshold by themselves. With one new key, that is ${threshold} of ${owners}: at least one hash-based key must then always sign.`,
        more: [
          ...(r.threshold < old ? [`At any threshold up to ${old}, the ${old} old keys can still sign alone.`] : []),
          ...(threshold === owners ? [`At ${threshold} of ${owners}, every owner must sign every time, and one lost key locks the Safe. Adding more hash-based keys, or replacing old ones, leaves room.`] : []),
          ...unclassified,
        ],
      },
      {
        id: 'replace',
        title: 'Replace a signer',
        outcome: `Helps once ${replace} ${replace === 1 ? 'is' : 'are'} replaced`,
        state: 'protected',
        text: `Swap an old key for a hash-based one. The old key can then no longer sign for this Safe. The Safe’s address and its threshold of ${r.threshold} stay the same.`,
        more: [
          replace === old
            ? `Here ${old === 1 ? 'the old key has' : `all ${old} old keys have`} to go: any one left could ${r.threshold === 1 ? 'sign alone' : 'still help reach the threshold'}.`
            : `Replacing ${replace} of the ${old} old keys is enough that the rest can’t reach ${r.threshold}. Replacing all ${old} leaves none.`,
          'The new key has to be hash-based. A new key of the ordinary kind stays hidden only until it signs.',
          'A replaced key still signs for anything else it controls.',
          ...(nested ? ['An owner that is a Safe can be replaced here, or its own owners can be replaced in that Safe.'] : []),
          ...unclassified,
        ],
      },
    ],
    modules:
      r.modules.length > 0
        ? `A module can act without the owners, whichever path you take. This Safe has ${count(r.modules.length, 'module')} enabled, so look at what ${r.modules.length === 1 ? 'it' : 'they'} may do as well.`
        : r.modulesComplete
          ? nestedModules(r)
            ? 'A module can act without the owners, whichever path you take. This Safe has none enabled, but a Safe among its owners does.'
            : 'A module can act without the owners, whichever path you take. This Safe has none enabled.'
          : 'A module can act without the owners, whichever path you take. The check couldn’t read this Safe’s module list.',
  }
}
