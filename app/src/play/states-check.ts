// The play page's states for Check (screens/check.tsx; design/components.css, 63; Max, 21 Dec,
// #373), in the order a member meets them: the account menu, "Check" its second row; the field,
// and what isn't an address; an address of each kind the check can say something of; then an old
// Safe of one key on its way to Winterlock, step by step as the chain has it; then a Safe of three
// keys, one with nothing to replace, and one the wallet can't add. Each starts from the sample's
// password and records with your wallet alone in the list, as adding a Safe's do.

import { type Address, getAddress, keccak256, slice, toBytes } from 'viem'
import { addSafe } from '../lib/safe-list'
import { checkRoute } from '../screens/check'
import type { State } from './states'
import { openMenu, seed, shown } from './states-join'
import { CHAIN, NOT_LISTED, OWNER, PROPOSER, SAFE, TEAMMATE, THIRD_OWNER, type World } from './world'

/** The team Safe on the chain as an old Safe of `owners`, `threshold` of them to sign. */
const oldSafe = (owners: Address[], threshold = 1) => async (db: IDBDatabase, w: World) => {
  // after the sample's transfers waiting at the relayer, which its own signers proposed
  await seed(db, w)
  Object.assign(w.chain.safe(SAFE), { owners, threshold })
}

/** The same with the old key gone, the Safe added here. */
async function replaced(db: IDBDatabase, w: World) {
  await oldSafe([OWNER])(db, w)
  await addSafe(db, CHAIN, SAFE)
}

/** The team Safe with a module on the chain, which the wallet can't add. */
async function withModule(db: IDBDatabase, w: World) {
  w.chain.safe(SAFE).modules = [getAddress(slice(keccak256(toBytes('winterlock play: team safe module')), 12))]
  await seed(db, w)
}

/** Types what isn't an address and taps Check. */
async function nonsense() {
  const el = (await shown('[data-testid="join-safe-input"]')) as HTMLInputElement
  el.value = 'my old safe'
  el.dispatchEvent(new Event('input', { bubbles: true }))
  ;(await shown('[data-testid="join-check"]')).click()
}

/** The way to move a Safe scrolled into view, once the check has read. */
const toMove = async () => (await shown('[data-testid="check-move"]')).scrollIntoView()

const on = (address: Address) => checkRoute(CHAIN, address)

export const CHECK_STATES: State[] = [
  { id: 'check-menu', label: 'Check, 1: the account menu from your wallet: your wallet, “Check” second, a rule, then Safes and “Add a Safe”', route: '/', seed, then: openMenu },
  { id: 'check-ask', label: 'Check, 2: one field for an address or a Safe, Check, and Scan a QR code; no switcher on these screens', route: '/check', seed },
  { id: 'check-ask-nonsense', label: 'Check, 2: “my old safe” typed and Check tapped: the field’s edge red, “Not an address: 0x and 40 hex digits” in red in its label’s place, focus in it, after one shake; nothing read', route: '/check', seed, then: nonsense },
  { id: 'check-scan', label: 'Check by QR code: the camera’s stage while it looks; the team Safe’s check after 5 s', route: '/check/scan', seed },
  { id: 'check-address-signed', label: 'Check, an address: a key that has sent 4 transactions, “Key · has signed” and why', route: on(PROPOSER.address), seed },
  { id: 'check-address-unseen', label: 'Check, an address: no code and no transaction, “No signature seen” and why that isn’t “never signed”', route: on(THIRD_OWNER), seed },
  { id: 'check-address-hash', label: 'Check, an address: a standard owner whose verifier the check knows, “Hash-based signer”', route: on(TEAMMATE), seed },
  { id: 'check-address-yours', label: 'Check, an address: your own signer, “Your Winterlock signer”, a label and no check', route: on(OWNER), seed },
  { id: 'check-safe-old', label: 'Check, an old Safe of one key, 1 of 1, that you don’t sign for: its check, the way to move it under it', route: on(SAFE), seed: oldSafe([PROPOSER.address]) },
  {
    id: 'check-safe-old-steps',
    label: 'Check, the same scrolled to “Move this Safe to Winterlock”: step 1 “Next”, your signer’s address to add, and that adding it alone (1 of 2) doesn’t protect the Safe; steps 2 and 3 to come',
    route: on(SAFE),
    seed: oldSafe([PROPOSER.address]),
    then: toMove,
  },
  {
    id: 'check-safe-added',
    label: 'Check, the old Safe with your signer added, 1 of 2: step 1 “Done”, step 2 “Next” with “Add this Safe”, step 3 says that it locks the signers, then names the old key to replace',
    route: on(SAFE),
    seed: oldSafe([OWNER, PROPOSER.address]),
    then: toMove,
  },
  {
    id: 'check-safe-replaced',
    label: 'Check, the old Safe with the old key gone, 1 of 1, and added here: steps 1 and 3 “Done”, step 2 opens the Safe and is never “Done”',
    route: on(SAFE),
    seed: replaced,
    then: toMove,
  },
  { id: 'check-safe-three', label: 'Check, a Safe of three keys, 2 of 3, that you don’t sign for: step 1 keeps the threshold at 2, step 3 until fewer than 2 old signers are left', route: on(NOT_LISTED.threeKeys), seed, then: toMove },
  { id: 'check-safe-nothing', label: 'Check, someone else’s Safe with two hash-based signers of three, 2 of 3: “A hash-based signer must sign”; no steps, nothing to replace', route: on(NOT_LISTED.quorum), seed },
  { id: 'check-safe-refused', label: 'Check, the team Safe with a module: “Can’t add: this Safe has a module.” and “Why?” in place of the steps', route: on(SAFE), seed: withModule, then: toMove },
]
