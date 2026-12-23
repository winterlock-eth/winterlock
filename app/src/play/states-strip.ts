// The flat wallet's submitting strip on the play page (screens/submit-strip.tsx; design/components.css,
// 60; Copy Option 2A, Max, 21 Dec; #364): a site's transaction or a cancellation signed and saved,
// going out, waiting for its block, what it did, and still pending, over Home with a site connected, and on
// Activity, which has no site bar. The delivery is a stand-in that never ends, or ends with a receipt and a word, or with
// the payment still pending.

import { chooseSafe } from '../lib/current'
import { keccak256, toHex } from 'viem'
import { PAYMENT_SAVED, PAYMENT_SENT } from '../lib/flat-owner'
import { addSafe } from '../lib/safe-list'
import type { DoneWord } from '../lib/site-done'
import { type SubmitKind, submit, submitClock, submitSeen } from '../lib/submit-strip'
import { SITE_ASK, type State } from './states'
import { CHAIN, OWNER, SITE, WALLET, type World, password, sampleAccount, settings } from './world'

/** How long the run to its end stays at each step. */
const RUN_MS = 2500

/** The wallet alone on Home, app.example.org connected in its site bar, and the strip showing
 * `what`: a transaction or a cancellation going out, or one sent on its way (its delivery never ends
 * here, so about 30 s on it says it is still pending); one that runs to its end, `word`, RUN_MS a
 * step; or one
 * delivered and still pending. */
const strip = (what: SubmitKind | 'sent' | 'pending' | { word: DoneWord }) => async (db: IDBDatabase, w: World) => {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await addSafe(db, CHAIN, WALLET, true)
  await chooseSafe(db, CHAIN, WALLET)
  SITE_ASK.connection = { origin: SITE, chain: CHAIN, safe: WALLET, owner: OWNER, disconnect: () => {} }
  const wait = () => new Promise((r) => setTimeout(r, RUN_MS))
  const word = typeof what === 'object' ? what.word : undefined
  const out = submit(
    what === 'cancelling' ? what : 'sending',
    CHAIN,
    WALLET,
    async (step) => {
      step(PAYMENT_SAVED)
      if (word) await wait()
      if (word || what === 'sent') step(PAYMENT_SENT)
      if (word) return wait().then(() => ({ status: 'success', transactionHash: keccak256(toHex('strip:tx')) }))
      if (what !== 'pending') await new Promise(() => {})
    },
    undefined,
    { hash: keccak256(toHex('strip:safe')), word: async () => word ?? 'done' },
  )
  if (what !== 'pending') return out.saved
  await out.done
  // the wallet read again once it was delivered, the payment still pending
  submitSeen(true, submitClock())
}

const HOME = '/'
const ACTIVITY = `/safe/${CHAIN}/${WALLET}/activity`

export const STRIP_STATES: State[] = [
  {
    id: 'flat-strip-sending',
    label: 'The submitting strip (Copy 2A; #364), a site’s transaction signed and going out: its sheet closed back to Home, app.example.org in the site bar, and directly under the bar one 44 px row on night: fourteen characters of its hash floating in a small turning field, and “Sending transaction…”; the whole row a link to Pending transfer. About 30 s on it says “Still pending · Open”',
    route: HOME,
    seed: strip('sending'),
  },
  {
    id: 'flat-strip-cancelling',
    label: 'The submitting strip, a cancellation signed on Pending transfer and going out: back on Home, under the site bar, the same small picture and “Cancelling transaction…”; the whole row a link to Pending transfer. About 30 s on it says “Still pending · Open”',
    route: HOME,
    seed: strip('cancelling'),
  },
  {
    id: 'flat-strip-sent',
    label: 'The submitting strip, a site’s transaction the relayer has put on its way: the characters turning slower and part amber, and “Waiting for its block…”. About 30 s on it says “Still pending · Open”',
    route: HOME,
    seed: strip('sent'),
  },
  {
    id: 'flat-strip-done',
    label: 'The submitting strip, a run to its end, 2.5 s a step: “Sending transaction…”, “Waiting for its block…”, then the characters meet and go as the check draws in, and check and word come together in one motion: “Done” for 3 s, what it says wherever the wallet doesn’t know better, and the strip goes. Reload to see it again',
    route: HOME,
    seed: strip({ word: 'done' }),
  },
  {
    id: 'flat-strip-swapped',
    label: 'The submitting strip, the same run of a swap the wallet reads as one, with one token gone out and another come in: “Swapped”. “Staked” and “Sent” come the same way. Reload to see it again',
    route: HOME,
    seed: strip({ word: 'swapped' }),
  },
  {
    id: 'flat-strip-pending',
    label: 'The submitting strip, still pending: under the site bar on Home, the small picture and “Still pending · Open”, Open semibold with the row’s chevron; the whole row a link to Pending transfer, tinted on a hover. It goes once the wallet reads the transfer as no longer pending',
    route: HOME,
    seed: strip('pending'),
  },
  {
    id: 'flat-strip-activity',
    label: 'The submitting strip on a screen with no site bar: Activity, the strip under the account’s row, over the back control and the title, the small picture and “Sending transaction…”, then Activity’s “Nothing yet”; the whole row a link to Pending transfer',
    route: ACTIVITY,
    seed: strip('sending'),
  },
]
