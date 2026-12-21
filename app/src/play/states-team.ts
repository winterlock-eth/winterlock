// The play page's shared Safe: the Team Safe, 2 of 4 on Sepolia: you, Bob (another Winterlock
// signer), Carol (a key) and a contract; its signers each with their kind (screens/owners.tsx,
// SignerKinds; Max, 17 Dec, Q235), stand-ins until the wallet reads them (S4).

import { getAddress, keccak256, slice, toBytes } from 'viem'
import { renameSafe } from '../lib/account-menu'
import { chooseSafe } from '../lib/current'
import { addSafe } from '../lib/safe-list'
import { SAFE_141 } from '../lib/solo'
import type { SignerKinds } from '../screens/owners'
import type { State } from './states'
import { BOB, CAROL, CHAIN, OWNER, WALLET, type World, book, password, sampleAccount, settings } from './world'

const address = (label: string) => getAddress(slice(keccak256(toBytes(`winterlock play: ${label}`)), 12))

/** The Team Safe, shared with Bob, Carol and a contract; the contract. */
export const TEAM = address('shared team safe')
const TEAM_CONTRACT = address('team safe contract signer')

/** Each signer's name and kind, as the wallet would say them (S4). */
export const TEAM_SIGNERS: SignerKinds = {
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

export const TEAM_LOOK_STATES: State[] = [
  {
    id: 'team-owners',
    label: 'A shared Safe’s signers: the Team Safe, 2 of 4; each row its picture, the name over the short address, and a muted line: “Winterlock signer” (you, your picture with the #; Bob, without), “An ordinary key, or a Winterlock signer not created here yet” (Carol, no code), “Contract” (no name); the Safe’s picture in the bar without the #',
    route: `/safe/${CHAIN}/${TEAM}/owners`,
    seed: team,
  },
]
