// The play page's options for the Safe's screens (Max's answers of 23 Dec): each try-… state fills
// one of the places src/tries.ts keeps on the wallet's own screens, drawn by play/safe-tries.tsx. The
// others are what the wallet ships of the same screens: a Safe only watched, its Home, its Send and
// the key that says so.

import { h } from 'preact'
import { type Address, getAddress, keccak256, slice, toBytes } from 'viem'
import { renameSafe } from '../lib/account-menu'
import { keepSafeNetworks } from '../lib/account-networks'
import { chooseSafe } from '../lib/current'
import { checkSafeSigners } from '../lib/safe-check'
import { addSafe } from '../lib/safe-list'
import { joinGuideRoute, joinRoute } from '../screens/join'
import { type Tries, TRIES } from '../tries'
import { Exposure, ExposureInMenu, type ExposureRun, NoSafes, ViewOnly, type ViewOnlyLook, WATCHED } from './safe-tries'
import type { State } from './states'
import { JOIN_FIND, REGULAR_FIVE_SAFE, REGULAR_ONE_SAFE, openMenu, regularOne, regularThreeOfFive, seed, shown } from './states-join'
import { CHAIN, OWNER, PROPOSER, SAFE, TEAMMATE, THIRD_OWNER, type World, proposed } from './world'

type Seed = NonNullable<State['seed']>

/** The records of `from`, with `tries` in their places. */
const tried = (tries: Tries, from: Seed = seed): Seed => async (db, w) => {
  await from(db, w)
  Object.assign(TRIES, tries)
}

const found = (as: 'none' | 'reading' | 'failed'): Seed => async (db, w) => {
  await seed(db, w)
  JOIN_FIND.as = as
}

/** Your wallet, the team Safe you sign for (open now), and “Treasury”, only watched, its signers read
 * once as adding it reads them. */
async function accounts(db: IDBDatabase, w: World) {
  await regularThreeOfFive(db, w)
  await addSafe(db, CHAIN, SAFE)
  await addSafe(db, CHAIN, REGULAR_FIVE_SAFE)
  await renameSafe(db, CHAIN, REGULAR_FIVE_SAFE, 'Treasury')
  await keepSafeNetworks(db, REGULAR_FIVE_SAFE, [CHAIN], [{ chain: CHAIN, threshold: 3, owners: w.chain.safe(REGULAR_FIVE_SAFE).owners }])
  await chooseSafe(db, CHAIN, SAFE)
}

/** A signer whose code the check doesn't know. */
const OTHER_CONTRACT = getAddress(slice(keccak256(toBytes('winterlock play: a contract of another make')), 12))

/** “Treasury” open, only watched: 3 of its five ordinary keys, or all three of `first` and two keys;
 * `pending`: a transfer waits there for its signers. */
const watched = (first?: Address, pending = false): Seed => async (db, w) => {
  await accounts(db, w)
  w.chain.setCode(OTHER_CONTRACT, '0x60806040')
  if (first) Object.assign(w.chain.safe(REGULAR_FIVE_SAFE), { owners: [first, PROPOSER.address, THIRD_OWNER] })
  if (pending) await proposed(w, REGULAR_FIVE_SAFE)
  await chooseSafe(db, CHAIN, REGULAR_FIVE_SAFE)
}

const tap = (testid: string) => async () => (await shown(`[data-testid="${testid}"]`)).click()
const DAYS_AGO = 3 * 24 * 60 * 60 * 1000

/** The exposure as a row on Home, nothing checked yet, or an answer of three days ago (`kept`). */
const row = (run: ExposureRun, from: Seed, kept = false): Seed => async (db, w) => {
  await from(db, w)
  const before = kept ? { result: await checkSafeSigners(CHAIN, REGULAR_FIVE_SAFE, { db, you: OWNER }), at: Date.now() - DAYS_AGO } : undefined
  TRIES.exposure = (s) => h(Exposure, { run, kept: before, ...s })
}
const inMenu = (first: Address | undefined | 'none', old = false): Seed => async (db, w) => {
  await watched(first === 'none' ? undefined : first)(db, w)
  TRIES.exposureInMenu = h(ExposureInMenu, { found: first === 'none' ? 'none' : { result: await checkSafeSigners(CHAIN, REGULAR_FIVE_SAFE, { db, you: OWNER }), at: Date.now() - (old ? DAYS_AGO : 0), old } })
}
const openBarMenu = async () => {
  await shown('[data-testid="token-row"]')
  ;(await shown('[data-testid="safe"] [data-testid="bar-menu-button"]')).click()
}

const none = (look: 'field' | 'watch' | 'after') => tried({ noSafes: (at) => h(NoSafes, { look, at, signer: OWNER }) }, found('none'))
const viewOnly = (look: ViewOnlyLook): Seed => tried({ viewOnly: (at, ask, signer) => h(ViewOnly, { look, at, ask, signer }) }, watched())

export const SAFE_TRY_STATES: State[] = [
  // Add a Safe, none found
  { id: 'join-find-none', label: 'Add a Safe with none found, as the wallet has it today: “Safes you sign for”, “None yet. Once a Safe adds your Winterlock signer, it shows here.”, then the field', route: '/join', seed: found('none') },
  { id: 'join-find-reading', label: 'Add a Safe while it looks for your Safes, the same in every option: the loading bands, never “None yet”', route: '/join', seed: found('reading') },
  { id: 'join-find-failed', label: 'Add a Safe where the search failed, the same in every option: why, in red, never “None yet”', route: '/join', seed: found('failed') },
  { id: 'try-none-field', label: 'None found, option 1: the address field first, no heading, and one quiet line under it', route: '/join', seed: none('field') },
  { id: 'try-none-watch', label: 'None found, option 2A: “Start by watching a Safe”, the field, and small under it “Want to sign for one?”, which opens your signer’s address to send', route: '/join', seed: none('watch') },
  { id: 'try-none-watch-open', label: 'None found, option 2A, “Want to sign for one?” opened: what to do, and your signer’s address to send', route: '/join', seed: none('watch'), then: async () => (await shown('[data-testid="try-none-later"] > summary')).click() },
  { id: 'try-none-after', label: 'None found, option 2B: “Start by watching a Safe” and the field alone; one quiet line says that adding your signer comes after', route: '/join', seed: none('after') },
  { id: 'try-watched-ask', label: 'Option 2, what follows “Watch this Safe”: “Add your signer too?”, with “No, just watch”', route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE), seed: tried({ watched: WATCHED }, regularOne) },
  // a watched Safe's exposure, only when asked
  { id: 'try-exposure-row', label: 'Exposure, option A, a row on a watched Safe’s Home: “Not checked yet” and Check; nothing is checked by itself', route: '/', seed: row('read', watched()) },
  { id: 'try-exposure-row-checking', label: 'Exposure, option A, after a tap on Check, while it reads', route: '/', seed: row('reading', watched()), then: tap('try-check') },
  { id: 'try-exposure-row-exposed', label: 'Exposure, option A, checked: “Not protected yet”, the way into the guide, the time and Check again', route: '/', seed: row('read', watched()), then: tap('try-check') },
  { id: 'try-exposure-row-protected', label: 'Exposure, option A, checked: “A hash-based signer must sign”, the time and Check again', route: '/', seed: row('read', watched(TEAMMATE)), then: tap('try-check') },
  { id: 'try-exposure-row-unknown', label: 'Exposure, option A, checked: the check can’t tell how a signer signs, and says so', route: '/', seed: row('read', watched(OTHER_CONTRACT)), then: tap('try-check') },
  { id: 'try-exposure-row-failed', label: 'Exposure, option A, the check failed: why, and Check again', route: '/', seed: row('failed', watched()), then: tap('try-check') },
  { id: 'try-exposure-row-old', label: 'Exposure, option A, an answer of three days ago: in the quiet ink, with its day, “It may have changed since.” and Check again', route: '/', seed: row('read', watched(), true) },
  { id: 'try-exposure-row-pending', label: 'Exposure, option A, with a transaction that waits too: Pending transactions first, the exposure right under it, their chips on one edge', route: '/', seed: row('read', watched(undefined, true)), then: tap('try-check') },
  { id: 'try-exposure-menu', label: 'Exposure, option B, under “This Safe” in the bar’s menu: “Exposure check” with an eye, “Not checked yet”; a tap opens the check', route: '/', seed: inMenu('none'), then: openBarMenu },
  { id: 'try-exposure-menu-exposed', label: 'Exposure, option B, checked a moment ago: a red cross, “Not protected yet” and the time', route: '/', seed: inMenu(undefined), then: openBarMenu },
  { id: 'try-exposure-menu-protected', label: 'Exposure, option B, checked a moment ago: an amber check, “A hash-based signer must sign” and the time', route: '/', seed: inMenu(TEAMMATE), then: openBarMenu },
  { id: 'try-exposure-menu-unknown', label: 'Exposure, option B, checked a moment ago: a question mark, “Can’t tell” and the time', route: '/', seed: inMenu(OTHER_CONTRACT), then: openBarMenu },
  { id: 'try-exposure-menu-old', label: 'Exposure, option B, an answer of three days ago: its mark in the quiet ink, its day, “It may have changed.”', route: '/', seed: inMenu(undefined, true), then: openBarMenu },
  // a Safe only watched, as the wallet has it
  { id: 'watched-home', label: 'A watched Safe’s Home, as the wallet has it: the crossed-out key after its name; Send stays', route: '/', seed: watched() },
  { id: 'watched-send', label: 'A watched Safe, Send tapped: “Ask your team to add you”, your signer’s picture, name and address with the copy icon beside it; it leads into no payment', route: '/', seed: watched(), then: async () => {
    // once Home has read the Safe's signers
    await shown('[data-testid="not-owner"]')
    await tap('new-transfer')()
  } },
  { id: 'watched-menu', label: 'The account menu: the account open now a filled row with a bar at its edge, every account always in its place; the crossed-out key on the Safe you only watch', route: '/', seed: accounts, then: openMenu },
  { id: 'watched-menu-open', label: 'The account menu with the watched Safe open: the order is the same', route: '/', seed: watched(), then: openMenu },
  { id: 'key-signs', label: 'The amber key, only beside “You can sign”, on your own row among a Safe’s signers', route: joinRoute(CHAIN, SAFE), seed },
  // where "View only" stands, and how the end of Home asks
  { id: 'try-view-above', label: 'View only, option A: small, right above the round buttons; at the end “Ask your team to add you” with your signer to send, as Send shows an address', route: '/', seed: viewOnly('above') },
  { id: 'try-view-corner', label: 'View only, option B: at Home’s top right; at the end one row, “Ask your team to add you”, which opens what Send opens', route: '/', seed: viewOnly('corner') },
  { id: 'try-view-row', label: 'View only, option C: one row above the round buttons, “View only” and “Ask to be added”; nothing at the end', route: '/', seed: viewOnly('row') },
]
