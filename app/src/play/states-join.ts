// The play page's states for adding a Safe (screens/join.tsx; design/components.css, 55), in the
// order a member meets them: the switcher's "Add a Safe"; the Safes you sign for and by address; a
// scanned code; the Safe and its check; this browser's key for it; its review, sending and end; then
// Home on the Safe and the switcher naming it. Then a Safe you aren't a signer of: watch it, or ask
// to be added. Each starts from the sample's password and records with your wallet alone in the
// list, the team Safe's two transfers waiting at the relayer.

import { chooseSafe } from '../lib/current'
import { putSetting } from '../lib/db'
import { addSafe } from '../lib/safe-list'
import { KEY_LOOK_KEY, type JoinSample, type KeyLook, joinRoute } from '../screens/join'
import type { State } from './states'
import { ALL_SIGN_SAFE, CHAIN, NOT_LISTED, SAFE, WALLET, type World, password, sampleAccount, settings, waiting } from './world'

/** Base Sepolia: the sample's second network for the team Safe. */
const BASE_SEPOLIA = 84532

/** The catalog's sample (play/catalog.tsx): the team Safe, 2 of 3 on Sepolia and Base Sepolia with
 * its two transfers waiting, and the all-sign Safe, 3 of 3 on Sepolia, as the relayer lists them;
 * a scanned code names the team Safe. */
export const JOIN_SAMPLE: JoinSample = {
  chain: CHAIN,
  found: [
    { chain: CHAIN, safe: SAFE, chains: [CHAIN, BASE_SEPOLIA], threshold: 2, signers: 3, waits: 2 },
    { chain: CHAIN, safe: ALL_SIGN_SAFE, chains: [CHAIN], threshold: 3, signers: 3, waits: 0 },
  ],
  scanned: SAFE,
}

/** The sample's password and records, your wallet alone in the list and chosen; the team Safe's
 * transfers at the relayer. */
async function seed(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await addSafe(db, CHAIN, WALLET, true)
  await chooseSafe(db, CHAIN, WALLET)
  await waiting(w)
}

/** The same, "A key for this Safe" in the look `look` (Q218). */
const keySeed = (look: KeyLook) => async (db: IDBDatabase, w: World) => {
  await seed(db, w)
  await putSetting(db, KEY_LOOK_KEY, look)
}

/** The same once the team Safe is joined: in the list beside your wallet, chosen. */
async function joined(db: IDBDatabase, w: World) {
  await seed(db, w)
  await addSafe(db, CHAIN, SAFE)
  await chooseSafe(db, CHAIN, SAFE)
}

/** Clicks the first element `selector` finds, once there is one. */
async function click(selector: string) {
  for (let i = 0; i < 300; i++) {
    const el = document.querySelector<HTMLElement>(selector)
    if (el) return el.click()
    await new Promise((r) => setTimeout(r, 50))
  }
  throw new Error(`play: ${selector} never showed`)
}

const openMenu = () => click('[data-testid="safe-switch"]')
const team = (step?: string) => joinRoute(CHAIN, SAFE, step)
const outside = (step?: string) => joinRoute(CHAIN, NOT_LISTED.threeKeys, step)

export const JOIN_STATES: State[] = [
  { id: 'join-menu', label: 'Adding a Safe, 1: the account menu from your wallet, “Add a Safe” its last row, after the Safes', route: '/', seed, then: openMenu },
  {
    id: 'join-find',
    label: 'Adding a Safe, 2: “Safes you sign for”, the two the relayer lists with your Winterlock signer (Safe, 2 of 3 on Sepolia and Base Sepolia; Safe, 3 of 3 on Sepolia), then “Add by address”: the field, Check, and Scan a QR code; no switcher on these screens',
    route: '/join',
    seed,
  },
  { id: 'join-scan', label: 'Adding a Safe, by its QR code: the camera’s stage while it looks, “Looking for a code”; the team Safe after 5 s', route: '/join/scan', seed },
  {
    id: 'join-safe',
    label: 'Adding a Safe, 3: the team Safe, its address in blocks, “On Sepolia and Base Sepolia”, a name for you, its check (2 of 3, you marked); “Use this Safe here”, step 1 of 3',
    route: team(),
    seed,
  },
  {
    id: 'join-key',
    label: 'Adding a Safe, 4, A: this browser’s key for this Safe in one sentence, a new payment key that signs for this Safe alone; “What can this key do?” folds its facts away (setting join:keyLook a); step 2 of 3',
    route: team('key'),
    seed: keySeed('a'),
  },
  {
    id: 'join-key-b',
    label: 'Adding a Safe, 4, B: a picture of the key on a ring under the Safe, then the one sentence (setting join:keyLook b); step 2 of 3',
    route: team('key'),
    seed: keySeed('b'),
  },
  {
    id: 'join-key-c',
    label: 'Adding a Safe, 4, C: the one sentence, then what the key can and can’t do, a line each (setting join:keyLook c); step 2 of 3',
    route: team('key'),
    seed: keySeed('c'),
  },
  {
    id: 'join-review',
    label: 'Adding a Safe, 5: the review, a payment key for this Safe added to your Winterlock signer, Sepolia and Base Sepolia, paid by the relayer (free on test networks), signed with your manager key; “Hold to add the key”, step 3 of 3',
    route: team('review'),
    seed,
  },
  { id: 'join-sending', label: 'Adding a Safe, 6: one transaction per network, Sepolia sent, Base Sepolia done; the end after 5 s', route: team('sending'), seed },
  { id: 'join-done', label: 'Adding a Safe, 7: “You can sign for this Safe”, both networks done, “2 transactions wait for your signature.”; Open the Safe', route: team('done'), seed },
  { id: 'join-home', label: 'Adding a Safe, 8: Home on the joined Safe, the switcher naming it, its block “2 to sign”', route: `/safe/${CHAIN}/${SAFE}`, seed: joined },
  { id: 'join-switched', label: 'Adding a Safe, 9: the account menu, your wallet, then the joined Safe under Safes, open, its 2 to sign', route: '/', seed: joined, then: openMenu },
  {
    id: 'join-not-signer',
    label: 'Adding a Safe you aren’t a signer of: a 2 of 3 Safe of three keys, its check with no “You”; “You’re not one of its signers.”, watch it or ask to be added',
    route: outside(),
    seed,
  },
  {
    id: 'join-ask',
    label: 'Asking to be added: your signer address in blocks to send, what to ask its signers (to replace a key with it, as its check finds), Copy address and Watch this Safe',
    route: outside('ask'),
    seed,
  },
]
