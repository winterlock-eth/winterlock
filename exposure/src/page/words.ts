// The page's own plain sentences, beside the library's (../lib/explain.ts): what a finding means,
// the answer for a Safe whose owners are Safes, and the three ways to change who can sign. Pure
// functions of a report, no DOM.

import { type Finding } from '../lib/findings'
import type { SafeReport } from '../lib/types'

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
