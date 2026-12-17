// The play page's looks for two open decisions about shared Safes (17 Dec), to remove with the
// options not chosen:
//   - Q235, a shared Safe's signers without the quorum badge (screens/owners.tsx, OwnersLook): the
//     Team Safe, 2 of 4 on Sepolia: you, Bob (another Winterlock signer), Carol (a key) and a
//     contract, each signer's kind a stand-in; A, B, and today's screen for comparison;
//   - Q233, why a Safe can't be added (screens/join.tsx, Refusal): the team Safe's screen while
//     adding it, the refusal in place of "Use this Safe here"; A, B and C for a module, then B for a
//     guard, a handler and an old Safe. In the module's, the Safe has a module on the stand-in chain,
//     so its check says so too.

import { getAddress, keccak256, slice, toBytes } from 'viem'
import { renameSafe } from '../lib/account-menu'
import { chooseSafe } from '../lib/current'
import { addSafe } from '../lib/safe-list'
import { SAFE_141 } from '../lib/solo'
import type { OwnersLook } from '../screens/owners'
import { joinRoute } from '../screens/join'
import type { State } from './states'
import { BOB, CAROL, CHAIN, OWNER, SAFE, WALLET, type World, book, password, sampleAccount, settings } from './world'

const address = (label: string) => getAddress(slice(keccak256(toBytes(`winterlock play: ${label}`)), 12))

/** The Team Safe, shared with Bob, Carol and a contract; the contract; the team Safe's module. */
export const TEAM = address('shared team safe')
const TEAM_CONTRACT = address('team safe contract signer')
const MODULE = address('team safe module')

/** Each signer's name and kind, as the wallet would say them (S4). */
export const TEAM_SIGNERS: OwnersLook['signers'] = {
  [OWNER.toLowerCase()]: { name: 'You', kind: 'winterlock', yours: true },
  [BOB.toLowerCase()]: { name: 'Bob', kind: 'winterlock' },
  [CAROL.toLowerCase()]: { name: 'Carol', kind: 'key' },
  [TEAM_CONTRACT.toLowerCase()]: { kind: 'contract' },
}

/** The sample's password and account, the Team Safe on the chain and in the list, named and chosen;
 * Bob and Carol in the address book. */
async function team(db: IDBDatabase, w: World) {
  w.chain.addSafe({ address: TEAM, owners: [OWNER, BOB, CAROL, TEAM_CONTRACT], threshold: 2 })
  w.chain.setStorage(TEAM, 0n, SAFE_141.singletonL2)
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await addSafe(db, CHAIN, WALLET, true)
  await addSafe(db, CHAIN, TEAM)
  await renameSafe(db, CHAIN, TEAM, 'Team Safe')
  await chooseSafe(db, CHAIN, TEAM)
  await book(db)
}

/** Adding a Safe's start (states-join.ts): your wallet alone in the list, chosen; `module`, the team
 * Safe with a module. */
const adding =
  (module = false) =>
  async (db: IDBDatabase, w: World) => {
    if (module) w.chain.safe(SAFE).modules = [MODULE]
    await password(db)
    await settings(db, w)
    await sampleAccount(db)
    await addSafe(db, CHAIN, WALLET, true)
    await chooseSafe(db, CHAIN, WALLET)
  }

const owners = `/safe/${CHAIN}/${TEAM}/owners`
const refused = (look: string, why?: string) => joinRoute(CHAIN, SAFE, `refused/${look}${why ? `/${why}` : ''}`)

export const TEAM_LOOK_STATES: State[] = [
  {
    id: 'team-owners-a',
    label: 'Q235, A: the Team Safe’s signers, 2 of 4; each row its picture, the name over the short address, and a muted line: “Winterlock signer” (you, your picture with the #; Bob, without), “Key” (Carol), “Contract” (no name); the Safe’s picture in the bar without the #',
    route: `${owners}/a`,
    seed: team,
  },
  {
    id: 'team-owners-b',
    label: 'Q235, B: the same rows in the Safe check’s bands: you amber with ✓; Bob’s “Winterlock signer” and the contract dashed, no ✓; Carol’s “Key” violet',
    route: `${owners}/b`,
    seed: team,
  },
  { id: 'team-owners-now', label: 'Q235, today: the Team Safe’s signers as bare addresses, for comparison', route: owners, seed: team },
  {
    id: 'join-refused-a',
    label: 'Q233, A: adding the team Safe, which has a module; after its check, in place of “Use this Safe here”, one line',
    route: refused('a'),
    seed: adding(true),
  },
  { id: 'join-refused-b', label: 'Q233, B: the same, a title, why, and what to do', route: refused('b'), seed: adding(true) },
  { id: 'join-refused-c', label: 'Q233, C: the same, one short line and “Why?”, its tip', route: refused('c'), seed: adding(true) },
  { id: 'join-refused-b-guard', label: 'Q233, B for a guard (the Safe’s guard a stand-in, not on the chain)', route: refused('b', 'guard'), seed: adding() },
  { id: 'join-refused-b-handler', label: 'Q233, B for a handler of its own (a stand-in, not on the chain)', route: refused('b', 'handler'), seed: adding() },
  { id: 'join-refused-b-version', label: 'Q233, B for a Safe older than 1.4 (a stand-in: the chain’s is 1.4.1)', route: refused('b', 'version'), seed: adding() },
]
