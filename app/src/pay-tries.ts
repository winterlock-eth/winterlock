// The options for how a payment's screens move (Max's notes on Q404 and Q405), which the play page
// shows before one of each is picked (play/states-pay-tries.ts). The wallet never sets one: its
// screens then change as they do today.

export interface PayTries {
  /** from Send's review to the payment's screen (screens/pay-motion.ts, reviewLeaves) */
  payIn?: 'glide' | 'characters' | 'rise'
  /** the way to a failure's cross (design/visuals/paid.js, FAILS) */
  failed?: 'fall' | 'quiet'
  /** how the submitting strip comes and goes (screens/submit-strip.tsx) */
  strip?: 'drawer' | 'characters' | 'line'
  /** from a site's review into the strip (screens/pay-motion.ts, sheetLeaves) */
  sheet?: 'characters' | 'fold' | 'rise'
}

export const PAY_TRIES: PayTries = {}
