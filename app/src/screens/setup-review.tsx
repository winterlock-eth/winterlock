// The last screen before a new wallet is made: what is made, on which network, that there is no
// backup, and the hold that makes it (screens/browser-wallet.tsx). `children`: other words in the
// place of the wallet's own, where the play page shows an option (play/setup-tries.tsx).

import type { ComponentChildren } from 'preact'
import type { Address } from 'viem'
import { Addr, ErrorLine, HoldButton, Progress, Screen, ScreenFoot, type useAction } from '../ui'

export const SETUP_TITLE = 'Create a new wallet'

export function SetupReview(props: {
  network: { chain: number; name: string }
  safe: Address
  owner: Address
  passkey: boolean
  act: Pick<ReturnType<typeof useAction>, 'busy' | 'step' | 'started' | 'error'>
  onConfirm: () => unknown
  /** the relayer's terms, on the test networks */
  terms?: ComponentChildren
  children?: ComponentChildren
}) {
  const { act } = props
  return (
    <Screen title={SETUP_TITLE} testid="wallet-setup">
      {props.children ?? <>
        <p class="note note--pending" data-testid="setup-network" data-chain={props.network.chain}>{props.network.name} · Test funds only</p>
        {props.terms}
        <p>This creates a Safe with one owner. This browser holds the manager key and a reusable device key that can sign transactions and messages for this Safe.</p>
        <Addr value={props.safe} label="Safe" testid="wallet-safe" full />
        <Addr value={props.owner} label="Winterlock owner" testid="wallet-owner" full />
        <p>No backup. Losing {props.passkey ? 'the passkey' : 'the password'} or deleting this browser’s data loses access to this wallet.</p>
      </>}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      <ScreenFoot testid="wallet-setup-foot">
        <HoldButton label="Hold to create wallet" testid="wallet-confirm" signs disabled={act.busy} onDone={props.onConfirm} />
      </ScreenFoot>
    </Screen>
  )
}
