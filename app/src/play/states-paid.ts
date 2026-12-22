// The payment's end as the play page tries it (play/catalog-paid.tsx): three ideas for the picture
// while a payment goes out and the check it ends on, on the Payment screen and in the transaction bar
// on Home. Prototypes for the open decisions; the wallet's own end is send-paid-blocks.

import { chooseSafe } from '../lib/current'
import { addSafe } from '../lib/safe-list'
import { PAID, type PaidSpec } from './catalog-paid'
import { IDEAS, type Idea, type Phase } from './paid-art'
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
const THREE: Phase[] = ['sending', 'included', 'paid']
const TWO: Phase[] = ['sending', 'paid']

const NAMES: Record<Idea, string> = {
  d7: 'D7, the matrix window: hex turning in depth, slower and warmer in the block, then flying together into the check',
  d2: 'D2, the blob: two hex clouds drawn to one warm core in the block, then opening into the check',
  d4: 'D4, the blocks: chunks of hex, some locking in amber in the block, the rest fading as the check locks in',
}

const screen = (id: string, label: string, spec: PaidSpec): State => ({ id, label: `Payment, a try: ${label}`, route: PAID_ROUTE, seed: seed({ screen: spec }) })
const bar = (id: string, label: string, spec: PaidSpec): State => ({ id, label: `Transaction bar on Home, a try: ${label}`, route: '/', seed: seed({ bar: spec }) })

export const PAID_STATES: State[] = [
  ...IDEAS.map((idea) => screen(`paid-${idea}`, `${NAMES[idea]}. Sending, In block, Paid, then again`, { idea, steps: THREE })),
  screen('paid-d7-two', 'D7 in two steps, as the wallet now settles a payment: Sending, then Paid once it is in a block, “Final in a few minutes.”', { idea: 'd7', steps: TWO }),
  screen('paid-d7-true', 'D7 ending on the check of characters in its true proportions, as tall as it is wide', { idea: 'd7', steps: THREE, end: 'true' }),
  screen('paid-d7-drawn', 'D7 ending on a drawn check in the place of the one made of characters', { idea: 'd7', steps: THREE, end: 'drawn' }),
  screen('paid-d7-sending', 'D7 staying at Sending', { idea: 'd7', steps: ['sending'] }),
  screen('paid-d7-block', 'D7 staying at In block', { idea: 'd7', steps: ['included'] }),
  screen('paid-d7-paid', 'D7 staying at Paid', { idea: 'd7', steps: ['paid'] }),
  screen('paid-d7-still', 'D7 with reduced motion: one still frame a step', { idea: 'd7', steps: THREE, still: true }),
  ...IDEAS.map((idea) => bar(`paid-bar-${idea}`, `${idea.toUpperCase()}’s small picture in the place of the loading bands, a drawn check at Paid. Sending, In block, Paid, then again`, { idea, steps: THREE })),
  bar('paid-bar-d7-still', 'D7’s small picture with reduced motion: one still frame a step', { idea: 'd7', steps: THREE, still: true }),
]
