// The places where the play page shows a try of a design before one is picked
// (play/states-safe-tries.ts; what each draws is play/safe-tries.tsx), as the wallet's own screens
// have it. The wallet never fills one: each place then shows what the wallet ships.

import type { ComponentChildren } from 'preact'
import type { Address } from 'viem'
import type { GuideFacts, GuideNumbers, GuidePath } from './screens/join-guide'

export interface Tries {
  /** Add a Safe with none found, once the search has answered (screens/join.tsx): in the place of
   * "Safes you sign for" and "None yet" */
  noSafes?: () => ComponentChildren
  /** the numbers under a path's name in the guide's list (screens/join-guide.tsx) */
  pathNumbers?: (path: GuidePath, f: GuideFacts, g: GuideNumbers) => ComponentChildren
  /** the row of the account open now, in the account menu (screens/switcher.tsx): its mark in the
   * place of the check and "Open", and its class */
  openRow?: { mark: ComponentChildren; class?: string }
  /** whether this wallet signs for an account, by its name in the bar and in the account menu */
  signsFor?: (at: 'bar' | 'row', account: { chain: number; safe: string }) => ComponentChildren
  /** the same beside words that say it already: your row in a Safe's check (screens/safe-check.tsx),
   * the line on a Safe your signer isn't on (screens/join.tsx), the guide's question */
  signsHere?: (at: 'signer' | 'not-signer' | 'ask') => ComponentChildren
  /** a watched Safe's exposure on its Home (screens/safe-home.tsx): under the balance, and after the
   * round actions */
  exposure?: (at: 'poster' | 'block', account: { chain: number; safe: Address }) => ComponentChildren
}

export const TRIES: Tries = {}
