// The keys' words with a tip on Security's and Adding a Safe's screens (design system, glossary.md):
// the manager key, the payment key and one-time keys, each a term at its first mention on a screen,
// words after that (glossary.md, "Where a tip goes").

import type { ComponentChildren } from 'preact'
import { Term } from '../ui'

/** The glossary's tips, word for word. */
export const KEY_TIPS = {
  manager: 'The key that decides which devices can sign for your Winterlock signer. It comes from your recovery words and signs no payment itself.',
  payment: 'A key this browser makes for itself, never from your words. It signs payments and messages for one Safe; your manager key adds or removes it.',
  onetime: 'A hash-based key that signs only once (WOTS). Winterlock can sign a payment with a fresh one from a key tree, and tracks those used.',
}
export type KeyTerm = keyof typeof KEY_TIPS

/** The labels, in any case; split by it, a text's odd parts are the labels. */
const LABELS = /\b(manager key|payment keys?|one-time keys?)\b/i
const kindOf = (label: string): KeyTerm => (/^manager/i.test(label) ? 'manager' : /^payment/i.test(label) ? 'payment' : 'onetime')

/** A screen's tipper: `tip(text)` gives the text with each key's first mention on the screen as a
 * term and the rest as words. Call it in the screen's reading order. */
export function keyTerms(): (text: string) => ComponentChildren {
  const seen = new Set<KeyTerm>()
  return (text) => {
    const parts = text.split(new RegExp(LABELS.source, 'gi'))
    if (parts.length === 1) return text
    return parts.map((part, i) => {
      if (i % 2 === 0 || seen.has(kindOf(part))) return part
      seen.add(kindOf(part))
      return (
        <Term key={i} tip={KEY_TIPS[kindOf(part)]}>
          {part}
        </Term>
      )
    })
  }
}
