// How a payment's screens move, on the play page (Max's picks of 23 Dec, Q406 to Q409): from Send's
// review to the payment's screen, a failure, from a site's review into the submitting strip, and the
// strip's end; and the other ways from a site's review into the strip, kept to compare
// (src/pay-tries.ts). Each plays by itself from a real start: Send's hold, or the hold on a site's
// review; pick it again to see it again. Signing and sending are stand-ins (play/catalog-send.tsx; the
// site's transaction here): nothing is signed and nothing is sent.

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
const payment = (end?: StandIn['end']): Pick<State, 'route' | 'seed' | 'then'> => ({
  route: `/safe/${CHAIN}/${WALLET}/send/pick/native`,
  seed: (db, w) => paidSeed(end && { end })(db, w),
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
  // Send's own, as picked (Q406, Q407)
  { id: 'pay-in', label: 'Review to payment: the characters of Bob’s address lift off the review and fly into the floating field, turning into the hash’s on the way; the rest fades', ...payment() },
  { id: 'pay-unsent', label: 'Review to payment, the RPC endpoint stops it while the characters still fly: the review is back, “Nothing was sent.” and why; Try again, and Change RPC, which opens Settings’ networks', ...payment('unsent') },
  { id: 'pay-failed', label: 'Failed: the floating characters fall to the ground and turn red, lie there a moment, then rise quickly into the cross', ...payment('failed') },
  // from the site's review into the bar, as picked (Q408, Q409): the bar opens under the review
  { id: 'sheet-in', label: 'Site’s review to bar: the whole review folds up from its foot until it is the bar, while the characters of the address it deals with fly into the bar’s small field; after “Swapped” the bar slides back up under the site’s row, and Home moves along', ...swap({}) },
  // the other ways, kept to compare
  { id: 'try-sheet-characters', label: 'Site’s review to bar, option 1, Characters: the button’s words turn into the transaction’s hash, whose characters fly up into the bar’s small field while the review fades', ...swap({ sheet: 'characters' }) },
  { id: 'try-sheet-fold', label: 'Site’s review to bar, option 2 as first shown, Fold: the whole review folds up from its foot until it is the bar; the address stays with it', ...swap({ sheet: 'fold' }) },
  { id: 'try-sheet-rise', label: 'Site’s review to bar, option 3, Fade: the review fades with a small rise while the bar slides open', ...swap({ sheet: 'rise' }) },
]
