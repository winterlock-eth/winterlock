// The places where the play page shows a try of a design before one is picked
// (play/states-safe-tries.ts; what each draws is play/safe-tries.tsx), as the wallet's own screens
// have it. The wallet never fills one: each place then shows what the wallet ships.

import type { ComponentChildren } from 'preact'
import type { Address } from 'viem'

export interface Tries {
  /** a watched Safe's Home (screens/safe-home.tsx): "View only" in one of its places, and what stands
   * in the place of "Ask your team to add you" at its end; `ask` opens what Send opens there */
  viewOnly?: (at: 'corner' | 'actions' | 'foot', ask: () => void, signer: Address) => ComponentChildren
}

export const TRIES: Tries = {}
