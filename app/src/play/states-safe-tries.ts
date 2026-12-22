// The play page's options for the Safe's screens (Max, 22 Dec, on the screens of Adding a Safe): each
// state fills one of the places src/tries.ts keeps on the wallet's own screens, drawn by
// play/safe-tries.tsx. The states before them, join-…, are what the wallet ships.

import { h } from 'preact'
import { type Address, getAddress, keccak256, slice, toBytes } from 'viem'
import { renameSafe } from '../lib/account-menu'
import { chooseSafe } from '../lib/current'
import { addSafe } from '../lib/safe-list'
import { joinGuideRoute, joinRoute } from '../screens/join'
import { type Tries, TRIES } from '../tries'
import { Exposure, type ExposureLook, type ExposureRun, Key, NoSafes, OPEN_ROWS, PathNumbers } from './safe-tries'
import type { State } from './states'
import { JOIN_FIND, REGULAR_FIVE_SAFE, REGULAR_ONE_SAFE, openMenu, regularOne, regularThreeOfFive, seed } from './states-join'
import { CHAIN, OWNER, PROPOSER, SAFE, TEAMMATE, THIRD_OWNER, type World } from './world'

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

/** Your wallet, the team Safe you sign for (open now), and “Treasury”, only watched. */
async function accounts(db: IDBDatabase, w: World) {
  await regularThreeOfFive(db, w)
  await addSafe(db, CHAIN, SAFE)
  await addSafe(db, CHAIN, REGULAR_FIVE_SAFE)
  await renameSafe(db, CHAIN, REGULAR_FIVE_SAFE, 'Treasury')
  await chooseSafe(db, CHAIN, SAFE)
}

/** A signer whose code the check doesn't know. */
const OTHER_CONTRACT = getAddress(slice(keccak256(toBytes('winterlock play: a contract of another make')), 12))

/** “Treasury” open, only watched: 3 of its five ordinary keys, or all three of `first` and two keys. */
const watched = (first?: Address): Seed => async (db, w) => {
  await accounts(db, w)
  w.chain.setCode(OTHER_CONTRACT, '0x60806040')
  if (first) Object.assign(w.chain.safe(REGULAR_FIVE_SAFE), { owners: [first, PROPOSER.address, THIRD_OWNER] })
  await chooseSafe(db, CHAIN, REGULAR_FIVE_SAFE)
}

/** The accounts of these samples this wallet doesn't sign for: “Treasury”. */
const signsFor = (safe: string) => safe.toLowerCase() !== REGULAR_FIVE_SAFE.toLowerCase()

const LOOKS: [ExposureLook, string][] = [
  ['row', 'A, a row after the round actions, as Pending transactions has'],
  ['card', 'B, a card after the round actions: the signers as bands, the answer, one sentence, a button'],
  ['balance', 'C, one line under the balance, all of it the way on'],
]
const ANSWERS: { id: string; label: string; run: ExposureRun; first?: Address }[] = [
  { id: 'exposed', label: 'exposed, “Not protected yet”, and the way into the guide', run: 'read' },
  { id: 'protected', label: 'protected, “A hash-based signer must sign”, and the way to the check', run: 'read', first: TEAMMATE },
  { id: 'unknown', label: 'the check can’t tell how a signer signs: says so, never protected, and the way to the check', run: 'read', first: OTHER_CONTRACT },
  { id: 'checking', label: 'while it checks, by itself, with nothing tapped', run: 'reading' },
  { id: 'failed', label: 'the check failed: “not checked” and Check again, no answer from before', run: 'failed' },
]
const EXPOSURE: State[] = LOOKS.flatMap(([look, what]) =>
  ANSWERS.map((a) => ({
    id: `try-exposure-${look}-${a.id}`,
    label: `Option ${what}. A watched Safe’s Home, ${a.label}`,
    route: '/',
    seed: tried({ exposure: (at, s) => (at === (look === 'balance' ? 'poster' : 'block') ? h(Exposure, { look, run: a.run, ...s }) : null) }, watched(a.first)),
  })),
)

const numbers = (look: 'arrow' | 'bands' | 'pair'): Tries => ({ pathNumbers: (path, f, g) => (f.added && path === 'add' ? null : h(PathNumbers, { look, path, f, g })) })
const choose = joinGuideRoute(CHAIN, REGULAR_FIVE_SAFE, 'choose')
const keys = (words: 'shown' | 'said', at: 'bar' | 'row'): Tries => ({ signsFor: (where, s) => (where === at ? h(Key, { signs: signsFor(s.safe), words }) : null) })

export const SAFE_TRY_STATES: State[] = [
  // Add a Safe, none found
  { id: 'join-find-none', label: 'Add a Safe with none found, as the wallet has it today: “Safes you sign for”, “None yet. Once a Safe adds your Winterlock signer, it shows here.”, then the field', route: '/join', seed: found('none') },
  { id: 'join-find-reading', label: 'Add a Safe while it looks for your Safes, the same in every option: the loading bands, never “None yet”', route: '/join', seed: found('reading') },
  { id: 'join-find-failed', label: 'Add a Safe where the search failed, the same in every option: why, in red, never “None yet”', route: '/join', seed: found('failed') },
  { id: 'try-none-field', label: 'Option A, none found: the address field first, no heading, and the list one quiet line under it', route: '/join', seed: tried({ noSafes: () => h(NoSafes, { look: 'field', owner: OWNER }) }, found('none')) },
  { id: 'try-none-ask', label: 'Option B, none found: says what to do, your signer’s address to copy and send to a Safe’s signers, then the field', route: '/join', seed: tried({ noSafes: () => h(NoSafes, { look: 'ask', owner: OWNER }) }, found('none')) },
  { id: 'try-none-row', label: 'Option C, none found: the list keeps its heading, with one empty row where a Safe will stand', route: '/join', seed: tried({ noSafes: () => h(NoSafes, { look: 'row', owner: OWNER }) }, found('none')) },
  // a watched Safe's exposure
  ...EXPOSURE,
  // the account open now
  { id: 'try-open-word', label: 'Option A, the account open now: “Open now” in the quiet ink after its name, no check, no amber', route: '/', seed: tried({ openRow: OPEN_ROWS.word }, accounts), then: openMenu },
  { id: 'try-open-edge', label: 'Option B, the account open now: its row filled, with a bar at its left edge, no word', route: '/', seed: tried({ openRow: OPEN_ROWS.edge }, accounts), then: openMenu },
  { id: 'try-open-ring', label: 'Option C, the account open now: a ring around its picture, no word', route: '/', seed: tried({ openRow: OPEN_ROWS.ring }, accounts), then: openMenu },
  // the key
  { id: 'try-key-bar', label: 'Key, place A, the top bar: the amber key after the name of a Safe you sign for; its words in the tip and for a screen reader', route: '/', seed: tried(keys('said', 'bar'), accounts) },
  { id: 'try-key-bar-watching', label: 'Key, place A, the top bar: the key struck through, in the quiet ink, after the name of a Safe you only watch', route: '/', seed: tried(keys('said', 'bar'), watched()) },
  { id: 'try-key-menu', label: 'Key, place B, the account menu: after each account’s name, amber where you sign, struck through on the one you only watch; with the open account’s option A, so the check is gone', route: '/', seed: tried({ ...keys('said', 'row'), openRow: OPEN_ROWS.word }, accounts), then: openMenu },
  { id: 'try-key-signer', label: 'Key, place C, beside words that say it: “You can sign” on your own row among a Safe’s signers', route: joinRoute(CHAIN, SAFE), seed: tried({ signsHere: (at) => (at === 'signer' ? h(Key, { signs: true, words: 'shown' }) : null) }) },
  { id: 'try-key-not-signer', label: 'Key, place C: the key struck through before “Your Winterlock signer isn’t on this Safe yet.”', route: joinRoute(CHAIN, REGULAR_ONE_SAFE), seed: tried({ signsHere: (at) => (at === 'not-signer' ? h(Key, { signs: false, words: 'none' }) : null) }, regularOne) },
  { id: 'try-key-ask', label: 'Key, place C, the question window: the key struck through before “You’re watching this Safe now.”; none beside the answers, which are about another wallet’s key', route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE), seed: tried({ signsHere: (at) => (at === 'ask' ? h(Key, { signs: false, words: 'none' }) : null) }, regularOne) },
  // the guide's before and after
  { id: 'try-numbers-arrow', label: 'Option A, the three paths’ numbers: “3/5”, an arrow, “3/6”; Rotate’s says “3 replaced” after it', route: choose, seed: tried(numbers('arrow'), regularThreeOfFive) },
  { id: 'try-numbers-bands', label: 'Option B, the three paths’ numbers: a band for each signer after the change, the hash-based ones amber, then “3/6” and how many are hash-based', route: choose, seed: tried(numbers('bands'), regularThreeOfFive) },
  { id: 'try-numbers-pair', label: 'Option C, the three paths’ numbers: two small boxes, “Now 3/5” and “After 3/6”', route: choose, seed: tried(numbers('pair'), regularThreeOfFive) },
]
