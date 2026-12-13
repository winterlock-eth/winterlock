// A browser set up with Winterlock 0.2 holds an owner of AdminOwner's first version: its address
// doesn't follow from its first admin key under the code this version knows (the core's OWNER_CODE).
// This version can't manage that owner; it says so on the home screen and in place of the admin
// screens' forms, so that nothing is signed that the relayer then refuses.

import { Panel, Screen, Term } from '../ui'

export function EarlierOwnerNotice() {
  return (
    <Panel tone="warn" title="A signer from an earlier version" testid="first-version-owner">
      <p>
        This browser was set up with Winterlock 0.2, for a Winterlock signer that{' '}
        <Term tip="Winterlock 0.3 and later work with the second version of the signer’s contract, AdminOwner: another contract, at another address.">this version can’t manage</Term>: it can’t add or
        take out its keys, move its admin key, or join a Safe with it.
      </p>
      <p>To use this version, set Winterlock up again with new words in a new browser profile. That makes a new signer and a new Winterlock Wallet.</p>
      <p>Your Safes with the earlier signer keep it, on Sepolia: this version doesn’t change them.</p>
    </Panel>
  )
}

/** In place of an admin screen's form. */
export function EarlierOwnerScreen(props: { title: string }) {
  return (
    <Screen title={props.title} back="/" testid="first-version-owner-screen">
      <EarlierOwnerNotice />
    </Screen>
  )
}
