// The play page's states for watching a Safe (Max's answers of 23 Dec): the way from Add a Safe with
// none found to the guide, in order; the exposure check in the bar's menu; a Safe only watched, its
// Home, its Send and the key that says so. Each try-… state fills the place src/tries.ts keeps on the
// wallet's own Home, drawn by play/safe-tries.tsx.

import { h } from 'preact'
import { type Address, getAddress, keccak256, slice, toBytes } from 'viem'
import { renameSafe } from '../lib/account-menu'
import { keepSafeNetworks } from '../lib/account-networks'
import { chooseSafe } from '../lib/current'
import { checkSafeSigners } from '../lib/safe-check'
import { answerOf } from '../lib/exposure'
import { addSafe, updateSafe } from '../lib/safe-list'
import { joinGuideRoute, joinRoute } from '../screens/join'
import { TRIES } from '../tries'
import { ViewOnly, type ViewOnlyLook } from './safe-tries'
import type { State } from './states'
import { JOIN_FIND, REGULAR_FIVE_SAFE, openMenu, regularThreeOfFive, seed, shown } from './states-join'
import { CHAIN, OWNER, PROPOSER, SAFE, TEAMMATE, THIRD_OWNER, type World, proposed } from './world'

type Seed = NonNullable<State['seed']>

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

/** The menu's "Exposure check" on “Treasury”, 3 of five ordinary keys or `first` and two keys: checked
 * `ago` (null: never checked), and since then `changed`. */
const checkedSafe = (o: { first?: Address; ago: number | null; changed?: boolean }): Seed => async (db, w) => {
  await watched(o.first)(db, w)
  if (o.ago === null) return
  const result = await checkSafeSigners(CHAIN, REGULAR_FIVE_SAFE, { db, you: OWNER })
  await updateSafe(db, CHAIN, REGULAR_FIVE_SAFE, { exposure: answerOf(result, Date.now() - o.ago) })
  if (o.changed) w.chain.safe(REGULAR_FIVE_SAFE).threshold = 2
}
const openBarMenu = async () => {
  await shown('[data-testid="token-row"]')
  ;(await shown('[data-testid="safe"] [data-testid="bar-menu-button"]')).click()
}

const viewOnly = (look: ViewOnlyLook): Seed => async (db, w) => {
  await watched()(db, w)
  TRIES.viewOnly = (at, ask, signer) => h(ViewOnly, { look, at, ask, signer })
}

/** The state before, then `testids` tapped in their order. */
const after = (...steps: (() => Promise<void>)[]) => async () => {
  for (const s of steps) await s()
}
const typed = async () => {
  const el = (await shown('[data-testid="join-safe-input"]')) as HTMLInputElement
  el.value = REGULAR_FIVE_SAFE
  el.dispatchEvent(new Event('input', { bubbles: true }))
}
const nameIt = async () => {
  const el = (await shown('[data-testid="join-name"]')) as HTMLInputElement
  el.value = 'Treasury'
  el.dispatchEvent(new Event('input', { bubbles: true }))
}
const nothing: Seed = async (db, w) => {
  await regularThreeOfFive(db, w)
  JOIN_FIND.as = 'none'
}
/** Then on the person's list, as "Watch this Safe" leaves it. */
const listed: Seed = async (db, w) => {
  await nothing(db, w)
  await addSafe(db, CHAIN, REGULAR_FIVE_SAFE)
  await updateSafe(db, CHAIN, REGULAR_FIVE_SAFE, { name: 'Treasury' })
}
const guide = (path?: 'rotate', step?: 1 | 2) => joinGuideRoute(CHAIN, REGULAR_FIVE_SAFE, path, step)

/** Adding a Safe with none found, in the order a member meets it (Max, Q400). */
const PATH: State[] = [
  { id: 'watch-1', label: 'Watch a Safe, 1: none found: “Enter Safe address”, the field, Scan a QR code and Check, nothing else', route: '/join', seed: nothing },
  { id: 'watch-2', label: 'Watch a Safe, 2: the Safe’s address typed', route: '/join', seed: nothing, then: typed },
  { id: 'watch-3', label: 'Watch a Safe, 3: Check tapped: the Safe, a name for it, its signers and the quantum check; “Watch this Safe”', route: '/join', seed: nothing, then: after(typed, tap('join-check'), nameIt) },
  { id: 'watch-4', label: 'Watch a Safe, 4: “Watch this Safe” tapped, over “Watching this Safe”: “Add your signer too?”, with “No, just watch”', route: '/join', seed: nothing, then: after(typed, tap('join-check'), nameIt, tap('join-watch')) },
  { id: 'watch-5', label: 'Watch a Safe, 5: “No, just watch”: the Safe is watched; Open the Safe, or see how to protect it', route: guide(), seed: listed, then: tap('guide-later') },
  { id: 'watch-6', label: 'Watch a Safe, 6: “Ask its signers”: your signer to send to them, its copy icon beside it; Open the Safe', route: guide(), seed: listed, then: tap('guide-signer-no') },
  { id: 'watch-7', label: 'Watch a Safe, 7: “I’m one of its signers”: the three ways, the recommended one first', route: guide(), seed: listed, then: tap('guide-signer-yes') },
  { id: 'watch-8', label: 'Watch a Safe, 8: the guide, Rotate a signer, step 1 of 2: what changes', route: guide('rotate', 1), seed: listed },
  { id: 'watch-9', label: 'Watch a Safe, 9: the guide, step 2 of 2: your signer to copy, and what to do in Safe’s app', route: guide('rotate', 2), seed: listed },
]

export const SAFE_TRY_STATES: State[] = [
  // Add a Safe, none found, and the way on from it
  ...PATH,
  { id: 'join-find-reading', label: 'Add a Safe while it looks for your Safes: the field first, the search under it, so nothing typed moves as it ends', route: '/join', seed: found('reading') },
  { id: 'join-find-failed', label: 'Add a Safe where the search failed: under the field why, in red, never that there is none', route: '/join', seed: found('failed') },
  // the exposure check in the bar's menu, under “This Safe”: it checks only when tapped
  { id: 'exposure-none', label: 'The menu’s Exposure check, never checked: an eye, “Not checked yet”; a tap opens the check', route: '/', seed: checkedSafe({ ago: null }), then: openBarMenu },
  { id: 'exposure-exposed', label: 'The menu’s Exposure check, checked today: a red cross, “Not protected” and the time', route: '/', seed: checkedSafe({ ago: 0 }), then: openBarMenu },
  { id: 'exposure-protected', label: 'The menu’s Exposure check, checked today: an amber check, “Protected” and the time', route: '/', seed: checkedSafe({ first: TEAMMATE, ago: 0 }), then: openBarMenu },
  { id: 'exposure-unknown', label: 'The menu’s Exposure check, checked today: a dashed ring, “Can’t tell” and the time', route: '/', seed: checkedSafe({ first: OTHER_CONTRACT, ago: 0 }), then: openBarMenu },
  { id: 'exposure-old', label: 'The menu’s Exposure check, three days old: its cross in the quiet ink, “Not protected” and the day', route: '/', seed: checkedSafe({ ago: DAYS_AGO }), then: openBarMenu },
  { id: 'exposure-old-protected', label: 'The menu’s Exposure check, three days old: a quiet dashed ring, “Was protected” and the day, never “Protected”', route: '/', seed: checkedSafe({ first: TEAMMATE, ago: DAYS_AGO }), then: openBarMenu },
  { id: 'exposure-changed', label: 'The menu’s Exposure check, the Safe’s threshold changed since: a quiet dashed ring, “Safe changed since” and the day', route: '/', seed: checkedSafe({ first: TEAMMATE, ago: DAYS_AGO, changed: true }), then: openBarMenu },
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
  { id: 'try-view-above', label: 'View only, option 1A: small, on a line of its own right above the round buttons, which move down by it; at the end “Ask your team to add you” with your signer to send', route: '/', seed: viewOnly('above') },
  { id: 'try-view-free', label: 'View only, option 1B: the same words in the free room above the round buttons; nothing moves, every button where a normal Home has it (watched-home)', route: '/', seed: viewOnly('free') },
  { id: 'try-view-corner', label: 'View only, option 2: at Home’s top right; at the end one row, “Ask your team to add you”, which opens what Send opens', route: '/', seed: viewOnly('corner') },
]
