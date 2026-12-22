// The payment's end as the play page tries it (play/catalog-paid.tsx): the picture while a
// payment goes out and the check it ends on, on the Payment screen and in the transaction bar on Home. Prototypes for the open decisions; the wallet's own end is send-paid-blocks.

import { chooseSafe } from '../lib/current'
import { addSafe } from '../lib/safe-list'
import { PAID, type PaidSpec } from './catalog-paid'
import type { Phase } from './paid-art'
import { SITE_ASK, type State } from './states'
import { CHAIN, OWNER, SITE, WALLET, type World, password, sampleAccount, settings } from './world'

const seed = (set: { screen?: PaidSpec; bar?: PaidSpec }) => async (db: IDBDatabase, w: World) => {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await addSafe(db, CHAIN, WALLET, true)
  await chooseSafe(db, CHAIN, WALLET)
  if (set.bar) SITE_ASK.connection = { origin: SITE, chain: CHAIN, safe: WALLET, owner: OWNER, disconnect: () => {} }
  Object.assign(PAID, set)
}

/** The Payment screen's place on the play page (play/catalog.tsx). */
export const PAID_ROUTE = '/play/paid'
const STEPS: Phase[] = ['sending', 'sent', 'paid']

const screen = (id: string, label: string, spec: Partial<PaidSpec>): State => ({ id, label: `Payment, a try: ${label}`, route: PAID_ROUTE, seed: seed({ screen: { look: 'airy', steps: STEPS, ...spec } }) })
const bar = (id: string, label: string, spec: Partial<PaidSpec>): State => ({ id, label: `Transaction bar on Home, a try: ${label}`, route: '/', seed: seed({ bar: { look: 'bar', steps: STEPS, drawn: true, ...spec } }) })

export const PAID_STATES: State[] = [
  screen('paid-airy', 'hex floating across the width of the screen, clear of the amount; Sending, Sent, Paid, then again', {}),
  screen('paid-sparse', 'the same with half the characters, a little larger', { look: 'sparse' }),
  screen('paid-drawn', 'the same as paid-airy, ending on a drawn check', { drawn: true }),
  screen('paid-sending', 'staying at Sending', { steps: ['sending'] }),
  screen('paid-sent', 'staying at Sent, before it is in a block', { steps: ['sent'] }),
  screen('paid-paid', 'staying at Paid', { steps: ['paid'] }),
  screen('paid-still', 'with reduced motion: one still frame a step', { still: true }),
  bar('paid-bar', 'fourteen characters turning in the place of the loading bands, a drawn check at Paid; Sending, Sent, Paid, then again', {}),
  bar('paid-bar-sparse', 'the same with eight characters', { look: 'barSparse' }),
  bar('paid-bar-sent', 'staying at Sent', { steps: ['sent'] }),
]
