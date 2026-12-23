// The play page's states for adding a Safe (screens/join.tsx; design/components.css, 55), in the
// order a member meets them: the switcher's "Add a Safe"; the Safes you sign for and by address; a
// scanned code; the Safe and its check; this browser's key for it; its review, sending and end; then
// Home on the Safe and the switcher naming it. Then a Safe you aren't a signer of: watch it, or ask
// to be added; then a Safe that can't be added, each reason: as the play page's route names it, or
// as read from the chain (screens/join.tsx, setupRefusal). Each starts from the sample's password
// and records with your wallet alone in the list, the team Safe's two transfers waiting at the
// relayer. The Safe's screen in Max's order (21 Dec, #372): the name on top, the address with its
// picture, its networks, its check, a signer named from its row.

import { type Address, getAddress, keccak256, slice, toBytes } from 'viem'
import { chooseSafe } from '../lib/current'
import { DEFAULT_HANDLER } from '../lib/safe-settings'
import { addSafe } from '../lib/safe-list'
import { SAFE_141 } from '../lib/solo'
import { type JoinPort, type JoinSample, joinGuideRoute, joinRoute } from '../screens/join'
import type { State } from './states'
import { ALL_SIGN_SAFE, CHAIN, FOURTH_OWNER, NOT_LISTED, OWNER, PROPOSER, SAFE, SECOND_SIGNER, TEAMMATE, THIRD_OWNER, WALLET, type World, password, sampleAccount, settings, waiting } from './world'

/** Base Sepolia: the sample's second network for the team Safe. */
const BASE_SEPOLIA = 84532

/** Each signer of the Safes with your signer as the wallet's read labels it (screens/join.tsx,
 * JoinRead.kinds): your Winterlock signer, and the two keys. */
const LABELS = { [OWNER.toLowerCase()]: { kind: 'winterlock' as const }, [PROPOSER.address.toLowerCase()]: { kind: 'key' as const }, [THIRD_OWNER.toLowerCase()]: { kind: 'key' as const } }

/** The catalog's sample (play/catalog.tsx): the team Safe, 2 of 3 on Sepolia and Base Sepolia with
 * its two transfers waiting, and the all-sign Safe, 3 of 3 on Sepolia, as the relayer lists them;
 * a scanned code names the team Safe; their signers labelled as the wallet's read labels them. */
export const JOIN_SAMPLE: JoinSample = {
  chain: CHAIN,
  found: [
    { chain: CHAIN, safe: SAFE, chains: [CHAIN, BASE_SEPOLIA], threshold: 2, signers: 3, waits: 2 },
    { chain: CHAIN, safe: ALL_SIGN_SAFE, chains: [CHAIN], threshold: 3, signers: 3, waits: 0 },
  ],
  scanned: SAFE,
  kinds: { [SAFE.toLowerCase()]: LABELS, [ALL_SIGN_SAFE.toLowerCase()]: LABELS },
}

/** The sample's password and records, your wallet alone in the list and chosen; the team Safe's
 * transfers at the relayer. */
export async function seed(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await addSafe(db, CHAIN, WALLET, true)
  await chooseSafe(db, CHAIN, WALLET)
  await waiting(w)
}

/** Add a Safe with the wallet's grant (screens/wallet-team.tsx, walletJoin), as a state sets it:
 * /sending opened without the hold finds none (play/catalog.tsx, join). */
export const JOIN_GRANT = { on: false }

/** The same, Add a Safe with the wallet's grant (JOIN_GRANT), none started. */
async function withGrant(db: IDBDatabase, w: World) {
  JOIN_GRANT.on = true
  await seed(db, w)
}

/** What Add a Safe's search finds, where a state says (play/states-safe-tries.ts): none, or it goes
 * on, or it fails; else the sample's two Safes (play/catalog.tsx, join). */
export const JOIN_FIND: { as: 'none' | 'reading' | 'failed' | null } = { as: null }
export const joinSample = (): JoinPort =>
  JOIN_FIND.as === null
    ? JOIN_SAMPLE
    : {
        ...JOIN_SAMPLE,
        found: undefined,
        find: () => (JOIN_FIND.as === 'none' ? Promise.resolve([]) : JOIN_FIND.as === 'failed' ? Promise.reject(new Error('Your RPC endpoint didn’t answer.')) : new Promise(() => {})),
      }

/** A module, enabled on the team Safe for the refusal's state and the guide's module state. */
export const MODULE = getAddress(slice(keccak256(toBytes('winterlock play: team safe module')), 12))

/** Safes with ordinary signers only (no Winterlock signer yet) for the watch and protection guide states. */
export const REGULAR_ONE_SAFE = getAddress(slice(keccak256(toBytes('winterlock play: regular 1 of 1 safe')), 12))
export const REGULAR_FIVE_SAFE = getAddress(slice(keccak256(toBytes('winterlock play: regular 3 of 5 safe')), 12))
const FIFTH_OWNER = getAddress(slice(keccak256(toBytes('winterlock play: fifth owner')), 12))
const SIXTH_OWNER = getAddress(slice(keccak256(toBytes('winterlock play: sixth owner')), 12))

/** A 1 of 1 Safe (one ordinary key) on the chain. */
export async function regularOne(db: IDBDatabase, w: World) {
  await seed(db, w)
  w.chain.addSafe({ address: REGULAR_ONE_SAFE, owners: [PROPOSER.address], threshold: 1 })
  w.chain.setStorage(REGULAR_ONE_SAFE, 0n, SAFE_141.singletonL2)
}

/** The same 1 of 1 Safe with a module enabled. */
async function regularOneModule(db: IDBDatabase, w: World) {
  await regularOne(db, w)
  w.chain.safe(REGULAR_ONE_SAFE).modules = [MODULE]
}

/** A 3 of 5 Safe (five ordinary keys) on the chain. */
export async function regularThreeOfFive(db: IDBDatabase, w: World) {
  await seed(db, w)
  w.chain.addSafe({
    address: REGULAR_FIVE_SAFE,
    owners: [PROPOSER.address, THIRD_OWNER, FOURTH_OWNER, FIFTH_OWNER, SIXTH_OWNER],
    threshold: 3,
  })
  w.chain.setStorage(REGULAR_FIVE_SAFE, 0n, SAFE_141.singletonL2)
}

/** A 3 of 5 Safe with three old signers and two hash-based ones, none yours, on the chain. */
export const MIXED_FIVE_SAFE = getAddress(slice(keccak256(toBytes('winterlock play: mixed 3 of 5 safe')), 12))
async function mixedThreeOfFive(db: IDBDatabase, w: World) {
  await seed(db, w)
  w.chain.addSafe({ address: MIXED_FIVE_SAFE, owners: [PROPOSER.address, THIRD_OWNER, FOURTH_OWNER, TEAMMATE, SECOND_SIGNER], threshold: 3 })
  w.chain.setStorage(MIXED_FIVE_SAFE, 0n, SAFE_141.singletonL2)
}

/** The same, the team Safe with a module on the chain, so its check says so too. */
async function withModule(db: IDBDatabase, w: World) {
  w.chain.safe(SAFE).modules = [MODULE]
  await seed(db, w)
}

/** The same, the team Safe with a module guard on the chain (Safe 1.5.0's slot), no fallback
 * handler, or Safe's 1.3.0 handler, so its screen reads why it can't be added. */
const withSetup = (set: { moduleGuard?: Address; fallbackHandler?: Address }) => async (db: IDBDatabase, w: World) => {
  Object.assign(w.chain.safe(SAFE), set)
  await seed(db, w)
}

/** The same once the team Safe is joined: in the list beside your wallet, chosen. */
async function joined(db: IDBDatabase, w: World) {
  await seed(db, w)
  await addSafe(db, CHAIN, SAFE)
  await chooseSafe(db, CHAIN, SAFE)
}

/** The same with a module on the chain. */
async function withModuleJoined(db: IDBDatabase, w: World) {
  w.chain.safe(SAFE).modules = [MODULE]
  await joined(db, w)
}

/** The first element `selector` finds, once there is one. */
export async function shown(selector: string): Promise<HTMLElement> {
  for (let i = 0; i < 300; i++) {
    const el = document.querySelector<HTMLElement>(selector)
    if (el) return el
    await new Promise((r) => setTimeout(r, 50))
  }
  throw new Error(`play: ${selector} never showed`)
}

export const openMenu = async () => {
  // once Home shows its tokens: its bar is made anew as the chosen account is read
  await shown('[data-testid="token-row"]')
  ;(await shown('[data-testid="safe-switch"]')).click()
}

/** Taps "Add this Safe" once the name's field shows, after the check, with no name typed. */
async function useUnnamed() {
  await shown('[data-testid="join-name"]')
  ;(await shown('[data-testid="join-use"]')).click()
}

/** Types `text` as the Safe's address and taps Check. */
async function checkTyped(text: string) {
  const el = (await shown('[data-testid="join-safe-input"]')) as HTMLInputElement
  el.value = text
  el.dispatchEvent(new Event('input', { bubbles: true }))
  ;(await shown('[data-testid="join-check"]')).click()
}

/** Types the Safe's name once its field shows, after the check, as a person does. */
async function typeName() {
  const el = (await shown('[data-testid="join-name"]')) as HTMLInputElement
  el.value = 'Treasury'
  el.dispatchEvent(new Event('input', { bubbles: true }))
}

/** Taps "Add to address book" on the first signer nothing names, once the check has read. */
const nameSigner = async () => (await shown('[data-testid="safe-check-book-hint"]')).click()

/** The same, then types "Alice" for it and saves, as a person does. */
async function namedSigner() {
  await nameSigner()
  const el = (await shown('[data-testid="to-book-name"]')) as HTMLInputElement
  el.value = 'Alice'
  el.dispatchEvent(new Event('input', { bubbles: true }))
  ;(await shown('[data-testid="to-book-save"]:not([disabled])')).click()
  // saved: the second row, the first key's, names it
  await shown('[data-testid="safe-check-signer"]:nth-child(2) [data-testid="safe-check-name"]')
}
const team = (step?: string) => joinRoute(CHAIN, SAFE, step)
const allSign = () => joinRoute(CHAIN, ALL_SIGN_SAFE)
const outside = (step?: string) => joinRoute(CHAIN, NOT_LISTED.threeKeys, step)
/** The team Safe refused for `why`, a module where none is given (screens/join.tsx, routeRefusal). */
const refused = (why?: string) => team(`refused${why ? `/${why}` : ''}`)

export const JOIN_STATES: State[] = [
  { id: 'join-menu', label: 'Adding a Safe, 1: the account menu from your wallet, “Add a Safe” its last row, after the Safes', route: '/', seed, then: openMenu },
  {
    id: 'join-find',
    label: 'Adding a Safe, 2: “Safes you sign for”, the two found with your Winterlock signer (Safe, 2 of 3 on Sepolia and Base Sepolia; Safe, 3 of 3 on Sepolia), under one line, “Your wallet here is one of their signers.”; then “Enter Safe address” over the field, or Scan a QR code; no switcher on these screens',
    route: '/join',
    seed,
  },
  {
    id: 'join-find-empty',
    label: 'Adding a Safe, 2: Check tapped with no address typed (#315): the field’s edge red, “Enter Safe address” in red, focus in it, after one shake (tap Check again to see it); typing takes the red away',
    route: '/join',
    seed,
    then: () => checkTyped(''),
  },
  {
    id: 'join-find-wrong',
    label: 'Adding a Safe, 2: Check tapped with half an address: the same, “Not an address: 0x and 40 hex digits” in red in the label’s place',
    route: '/join',
    seed,
    then: () => checkTyped(SAFE.slice(0, 20)),
  },
  { id: 'join-scan', label: 'Adding a Safe, by its QR code: the camera’s stage while it looks, “Looking for a code”; the team Safe after 5 s', route: '/join/scan', seed },
  {
    id: 'join-name-empty',
    label: 'Adding a Safe, 3: the team Safe in Max’s order (#372): once the check has read, “Name” on top, empty; its address in blocks beside its picture; “On Sepolia and Base Sepolia”; its check, 2 of 3: “You” and your short address, “You can sign” with the amber key, “Your Winterlock signer” (the wallet’s label, its band dashed, never amber), the two keys each with “Add to address book” under its line; “Add this Safe” goes on only with a name, step 1 of 3',
    route: team(),
    seed,
  },
  {
    id: 'join-name-missing',
    label: 'Adding a Safe, 3: the same after a tap on “Add this Safe” with no name (Q243): at the top, the field’s edge red, “Enter Name” in red, focus in it, after one shake (tap Add this Safe again to see it); typing a name takes the red away',
    route: team(),
    seed,
    then: useUnnamed,
  },
  { id: 'join-name-filled', label: 'Adding a Safe, 3: the same, named “Treasury”, the title too; “Add this Safe” goes on', route: team(), seed, then: typeName },
  {
    id: 'join-yours',
    label: 'Adding a Safe you already sign for: the all-sign Safe, 3 of 3 on Sepolia, your Winterlock signer one of its three; your row first, “You” and your short address, “Your Winterlock signer” (a label, never a check, so its band stays dashed); the two keys offered to the address book',
    route: allSign(),
    seed,
  },
  {
    id: 'join-signer-naming',
    label: 'Adding a Safe, naming a signer from its row: “Add to address book” tapped on the first key, Send’s naming step in its place, for that key’s address (the name field, Save, the cross)',
    route: team(),
    seed,
    then: nameSigner,
  },
  {
    id: 'join-signer-named',
    label: 'Adding a Safe, a signer just named: the first key saved as “Alice”, its row “Alice” and its short address, muted, the hint gone; in the address book, as in Send’s',
    route: team(),
    seed,
    then: namedSigner,
  },
  {
    id: 'join-key',
    label: 'Adding a Safe, 4: this browser’s key for this Safe in one sentence, a new payment key that signs for this Safe alone, then a line each: ✓ “This key can sign this Safe’s transactions.”, ✗ “This key can’t sign for your wallet or any other Safe.”; step 2 of 3',
    route: team('key'),
    seed,
  },
  {
    id: 'join-review',
    label: 'Adding a Safe, 5: the review, a payment key for this Safe added to your Winterlock signer, Sepolia and Base Sepolia, paid by the relayer (free on test networks), signed with your manager key; “Hold to add the key”, step 3 of 3',
    route: team('review'),
    seed,
  },
  { id: 'join-sending', label: 'Adding a Safe, 6: one transaction per network, Sepolia sent, Base Sepolia done; the end after 5 s', route: team('sending'), seed },
  {
    id: 'join-sending-unheld',
    label: 'Adding a Safe, 6, as the wallet has it (its grant, screens/join.tsx), opened without the hold (a reload, another window): “Adding the key starts with the hold on its review.” and the way back to the review; nothing runs',
    route: team('sending'),
    seed: withGrant,
  },
  { id: 'join-done', label: 'Adding a Safe, 7: “You can sign for this Safe”, both networks done, “2 transactions wait for your signature.”; Open the Safe, plus “See how to protect it” when old signers can still sign', route: team('done'), seed },
  { id: 'join-home', label: 'Adding a Safe, 8: Home on the joined Safe, the switcher naming it, its block “2 to sign”', route: `/safe/${CHAIN}/${SAFE}`, seed: joined },
  { id: 'join-switched', label: 'Adding a Safe, 9: the account menu, your wallet, then the joined Safe under Safes, open now: its row filled, a bar at its edge; each address and its icon a button of its own that copies it, only as wide as they are, the rest of the row opens the account', route: '/', seed: joined, then: openMenu },
  {
    id: 'join-switched-menu',
    label: 'Adding a Safe, 9: the Safe’s three dots open in the account menu: Rename, Exposure check (the Check screen for this Safe), View on the explorer, Hide from this list',
    route: '/',
    seed: joined,
    then: async () => {
      await openMenu()
      ;(await shown('[data-testid="safe-more"]')).click()
    },
  },
  {
    id: 'join-not-signer',
    label: 'Adding a Safe your Winterlock signer isn’t on yet: 2 of 3 Safe of three keys; Name on top, each signer offered to the address book, and “Watch this Safe” which adds it and opens the one-time next-steps modal',
    route: outside(),
    seed,
  },
  {
    id: 'join-one-key',
    label: 'Adding a 1 of 1 Safe your Winterlock signer isn’t on yet: Name on top, its check with signer naming, and “Watch this Safe”',
    route: joinRoute(CHAIN, REGULAR_ONE_SAFE),
    seed: regularOne,
  },
  {
    id: 'join-guide-ask',
    label: 'Next steps modal, 1 (one-time modal): “Add your signer too?”: “I’m one of its signers” opens the 3 paths; “Ask its signers” opens Ask to be added; “No, just watch” closes it',
    route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE),
    seed: regularOne,
  },
  {
    id: 'join-guide',
    label: 'Next steps modal, 2 (path chooser, 1 of 1): one sentence on where this Safe stands, then 3 choices, the recommended one first (Rotate a signer · Recommended, Add a key, Add a key and raise the threshold); picking a path opens it full screen',
    route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'choose'),
    seed: regularOne,
  },
  {
    id: 'join-guide-add-1',
    label: 'Full screen · Add a key, Step 1 of 2: 1 of 1 to 1 of 2; old signer can still sign alone, way to try your new signer first; step bar at bottom over sticky Next',
    route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'add', 1),
    seed: regularOne,
  },
  {
    id: 'join-guide-add-2',
    label: 'Full screen · Add a key, Step 2 of 2 (Option B checklist): 1. Copy your Winterlock signer -> 2. Add it in Safe’s app; Open this Safe in Safe’s app, See this Safe’s exposure and Done in sticky bottom foot over step bar',
    route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'add', 2),
    seed: regularOne,
  },
  {
    id: 'join-guide-raise-1',
    label: 'Full screen · Add a key and raise the threshold, Step 1 of 2: 1 of 1 to 2 of 2; helps only above old signers, lock-out risk when every signer must sign',
    route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'raise', 1),
    seed: regularOne,
  },
  {
    id: 'join-guide-raise-2',
    label: 'Full screen · Add a key and raise the threshold, Step 2 of 2 (Option B checklist): 1. Copy your Winterlock signer -> 2. Add and raise in Safe’s app, with Open in Safe’s app and See exposure',
    route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'raise', 2),
    seed: regularOne,
  },
  {
    id: 'join-guide-rotate-1',
    label: 'Full screen · Rotate a signer (recommended), Step 1 of 2: Winterlock signer takes the old one’s place, 1 of 1 stays 1 of 1',
    route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'rotate', 1),
    seed: regularOne,
  },
  {
    id: 'join-guide-rotate-2',
    label: 'Full screen · Rotate a signer, Step 2 of 2 (Option B checklist): 1. Copy your Winterlock signer -> 2. Replace in Safe’s app, and what it means for the old signer in a block of its own; with Open in Safe’s app and See exposure',
    route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'rotate', 2),
    seed: regularOne,
  },
  {
    id: 'join-guide-3of5',
    label: 'Path chooser modal · 3 of 5 Safe, three old signers and two hash-based: the numbers under each path, 3/5 to 3/5 with 1 replaced, 3/5 to 3/6, and 3/5 to 4/6 with the threshold raised',
    route: joinGuideRoute(CHAIN, MIXED_FIVE_SAFE, 'choose'),
    seed: mixedThreeOfFive,
  },
  {
    id: 'join-guide-raise-3of5',
    label: 'Full screen · Add a key and raise the threshold, Step 1 of 2, the same Safe: 3/5 to 4/6, one more than its three old signers',
    route: joinGuideRoute(CHAIN, MIXED_FIVE_SAFE, 'raise', 1),
    seed: mixedThreeOfFive,
  },
  {
    id: 'join-guide-5old',
    label: 'Path chooser modal · 3 of 5 Safe, all five signers old: 3/5 to 3/5 with 3 replaced, 3/5 to 3/6, and 3/5 to 6/6: at 4 of 6 the five old ones could still sign alone',
    route: joinGuideRoute(CHAIN, REGULAR_FIVE_SAFE, 'choose'),
    seed: regularThreeOfFive,
  },
  {
    id: 'join-guide-raise-5old',
    label: 'Full screen · Add a key and raise the threshold, Step 1 of 2, five old signers: 3/5 to 6/6, and the risk that losing one key locks the Safe',
    route: joinGuideRoute(CHAIN, REGULAR_FIVE_SAFE, 'raise', 1),
    seed: regularThreeOfFive,
  },
  {
    id: 'join-guide-added',
    label: 'Path chooser modal · Winterlock signer already in (2 of 3 Safe): skips the signer question and marks “Add a key” Done',
    route: joinGuideRoute(CHAIN, SAFE),
    seed,
  },
  {
    id: 'join-guide-module',
    label: 'Path chooser modal · module enabled (1 of 1 Safe with a module): warns “A module can act without the signers.”',
    route: joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'choose'),
    seed: regularOneModule,
  },
  {
    id: 'join-ask',
    label: 'Asking to be added (full screen, from “Ask its signers”): your signer address in blocks to send, what to ask its signers, Copy address and Watch this Safe',
    route: outside('ask'),
    seed,
  },
  {
    id: 'join-refused',
    label: 'A Safe that can’t be added: the team Safe with a module; once its check has read, above its 2 of 3, “Can’t add: this Safe has a module.” and “Why?”, its tip; no name, no step bar, nothing to go on with',
    route: refused(),
    seed: withModule,
  },
  { id: 'join-refused-guard', label: 'A Safe that can’t be added: “…has a guard.” (the guard a stand-in, not on the chain)', route: refused('guard'), seed },
  { id: 'join-refused-handler', label: 'A Safe that can’t be added: “…has its own handler.” (a stand-in, not on the chain)', route: refused('handler'), seed },
  { id: 'join-refused-version', label: 'A Safe that can’t be added: “Can’t add: the wallet doesn’t sign for this Safe’s version yet.” (a stand-in: the chain’s is 1.4.1)', route: refused('version'), seed },
  { id: 'join-refused-module-guard', label: 'A Safe that can’t be added: “…has a module guard.”, read from the chain (the team Safe with one)', route: team(), seed: withSetup({ moduleGuard: MODULE }) },
  { id: 'join-refused-no-handler', label: 'A Safe that can’t be added: “…has no fallback handler.”, read from the chain (the team Safe with none)', route: team(), seed: withSetup({ fallbackHandler: '0x0000000000000000000000000000000000000000' }) },
  {
    id: 'join-refused-handler-version',
    label: 'A Safe that can’t be added: “Can’t add: the wallet doesn’t sign with this Safe’s handler yet.”, read from the chain (the team Safe on Safe’s 1.3.0 handler)',
    route: team(),
    seed: withSetup({ fallbackHandler: DEFAULT_HANDLER['1.3.0'].address }),
  },
  { id: 'watched-module', label: 'The team Safe in the list with a module: under its tokens what the module can do, and its address whole with the copy icon', route: `/safe/${CHAIN}/${SAFE}`, seed: withModuleJoined },
]
