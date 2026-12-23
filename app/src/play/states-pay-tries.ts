// The play page's options for how a payment's screens move (Max's notes of 23 Dec on Q404 and Q405;
// src/pay-tries.ts): from Send's review to the payment's screen, a failure, from a site's review into
// the submitting strip, and how the strip comes and goes. Each plays by itself from a real start:
// Send's hold, or the hold on a site's review; pick it again to see it again. Signing and sending are
// stand-ins (play/catalog-send.tsx; the site's transaction here): nothing is signed and nothing is
// sent. The same runs with today's cuts are send-paid-blocks, send-failed-blocks and try-bar-now.

import { keccak256, toHex } from 'viem'
import { PAYMENT_SAVED, PAYMENT_SENT } from '../lib/flat-owner'
import { submit } from '../lib/submit-strip'
import { PAY_TRIES, type PayTries } from '../pay-tries'
import { SIGN_MS, type StandIn } from './catalog-send'
import { SITE_ASK, type State, flatSwap, heldToPaid, heldUntil, paidSeed } from './states'
import { shown } from './states-join'
import { CHAIN, OWNER, SITE, WALLET } from './world'

/** How long the site's transaction stays at each step, once it is signed. */
const STEP_MS = 2000

const wait = (ms: number) => new Promise((r) => setTimeout(r, ms))

/** Send's review of 0.01 ETH to Bob, held to its end, then `end` of the stand-in run. */
const payment = (tries: PayTries, end?: StandIn['end']): Pick<State, 'route' | 'seed' | 'then'> => ({
  route: `/safe/${CHAIN}/${WALLET}/send/pick/native`,
  seed: async (db, w) => {
    await paidSeed(end && { end })(db, w)
    Object.assign(PAY_TRIES, tries)
  },
  then: (w) => (end === 'failed' ? heldUntil('[data-testid="done"][data-status="failed"]')() : end === 'unsent' ? heldUntil('[data-testid="error"]')() : heldToPaid(w)),
})

/** The site's Swap over Home, held to its end: signed and saved, the sheet gone and the strip under
 * the site bar, on its way, then "Swapped", and the strip gone. */
const swap = (tries: PayTries): Pick<State, 'route' | 'seed' | 'then'> => ({
  route: '/',
  seed: async (db, w) => {
    await flatSwap(db, w)
    Object.assign(PAY_TRIES, tries)
    SITE_ASK.connection = { origin: SITE, chain: CHAIN, safe: WALLET, owner: OWNER, disconnect: () => {} }
    SITE_ASK.ask = {
      ...SITE_ASK.ask!,
      approve: async () => {
        const work = async (step: (label: string) => void) => {
          await wait(SIGN_MS)
          SITE_ASK.ask = null
          step(PAYMENT_SAVED)
          await wait(STEP_MS)
          step(PAYMENT_SENT)
          await wait(STEP_MS)
          return { status: 'success', transactionHash: keccak256(toHex('strip:tx')) }
        }
        await submit('sending', CHAIN, WALLET, work, undefined, { hash: keccak256(toHex('strip:safe')), word: async () => 'swapped' }).done
      },
    }
  },
  then: async () => {
    await shown('[data-testid="balance-figure"]')
    ;(await shown('[data-testid="flat-site-approve"]:not([disabled])')).dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))
  },
})

export const PAY_TRY_STATES: State[] = [
  // from the review to the payment's screen
  { id: 'try-pay-glide', label: 'Review to payment, option 1, Glide: the amount, Bob’s picture and his name glide from the review to their places on the payment’s screen; the rest fades', ...payment({ payIn: 'glide' }) },
  { id: 'try-pay-characters', label: 'Review to payment, option 2, Characters: the characters of Bob’s address lift off the review and fly into the floating field, turning into the hash’s on the way; the rest fades', ...payment({ payIn: 'characters' }) },
  { id: 'try-pay-rise', label: 'Review to payment, option 3, Rise: the review fades, and the payment’s screen fades in with a small rise', ...payment({ payIn: 'rise' }) },
  { id: 'try-pay-unsent', label: 'Review to payment, a payment that fails while the characters still fly (option 2): the motion ends at once and the review is back, “Nothing was sent.” and why', ...payment({ payIn: 'characters' }, 'unsent') },
  // a failure
  { id: 'try-failed-fall', label: 'Failed, option 1, Fall: the floating characters fall to the ground and turn red, lie there a moment, then rise into the cross', ...payment({ payIn: 'characters', failed: 'fall' }, 'failed') },
  { id: 'try-failed-quiet', label: 'Failed, option 2, Quiet: the characters stop, turn red and go out where they are, then come on again as the cross; nothing flies', ...payment({ payIn: 'characters', failed: 'quiet' }, 'failed') },
  // how the bar comes and goes
  { id: 'try-bar-now', label: 'The bar as it is today, to compare: the site’s review is gone and the bar there in one cut; after “Swapped” it is gone in one cut', ...swap({}) },
  { id: 'try-bar-drawer', label: 'The bar, option 1, Drawer: it slides down from under the site’s row and, after “Swapped”, back up under it; Home moves along', ...swap({ strip: 'drawer' }) },
  { id: 'try-bar-characters', label: 'The bar, option 2, Characters: it opens as its characters gather; after “Swapped” the check comes apart into characters that drift off, and it closes', ...swap({ strip: 'characters' }) },
  { id: 'try-bar-line', label: 'The bar, option 3, Line: a thin line draws across and the bar opens from it; after “Swapped” it closes into an amber line, which runs out', ...swap({ strip: 'line' }) },
  // from the site's review into the bar
  { id: 'try-sheet-characters', label: 'Site’s review to bar, option 1, Characters: the button’s words turn into the transaction’s hash, whose characters fly up into the bar’s small field while the review fades', ...swap({ sheet: 'characters', strip: 'drawer' }) },
  { id: 'try-sheet-fold', label: 'Site’s review to bar, option 2, Fold: the whole review folds up from its foot until it is the bar', ...swap({ sheet: 'fold', strip: 'drawer' }) },
  { id: 'try-sheet-rise', label: 'Site’s review to bar, option 3, Fade: the review fades with a small rise while the bar slides open', ...swap({ sheet: 'rise', strip: 'drawer' }) },
]
