// The places where the play page shows a try of a design before one is picked
// (play/states-safe-tries.ts; what each draws is play/safe-tries.tsx), as the wallet's own screens
// have it. The wallet never fills one: each place then shows what the wallet ships.

import type { ComponentChildren } from 'preact'
import type { Address } from 'viem'

export interface Tries {
  /** Add a Safe with none found, once the search has answered (screens/join.tsx): in the place of
   * "Safes you sign for" and "None yet" (`at` 'top'), and under the address field ('foot') */
  noSafes?: (at: 'top' | 'foot') => ComponentChildren
  /** the question once a Safe is watched (screens/join-guide.tsx, ProtectModal): its words */
  watched?: { title: string; lead: string; yes: string; yesMeta: string; no: string; noMeta: string; later: string }
  /** a watched Safe's exposure on its Home, after what waits (screens/safe-home.tsx) */
  exposure?: (account: { chain: number; safe: Address }) => ComponentChildren
  /** the same as the last action of "This Safe" in the bar's menu: what stands beside its words */
  exposureInMenu?: ComponentChildren
  /** a watched Safe's Home: "View only" in one of its places, and what stands in the place of "Ask
   * your team to add you" at its end; `ask` opens what Send opens there */
  viewOnly?: (at: 'corner' | 'actions' | 'foot', ask: () => void, signer: Address) => ComponentChildren
}

export const TRIES: Tries = {}
