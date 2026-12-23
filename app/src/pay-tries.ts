// The other options for how a site's review gives way to the submitting strip (Max, 23 Dec, Q409: "keep
// the other options for comparison"), which only the play page sets (play/states-pay-tries.ts). Unset,
// as in the wallet: the review folds up into the strip and its address's characters fly in with it.

export interface PayTries {
  /** screens/pay-motion.ts, sheetLeaves */
  sheet?: 'characters' | 'fold' | 'rise'
}

export const PAY_TRIES: PayTries = {}
