// The last screen before a new wallet is made, its words written down and checked
// (screens/own-words.tsx): the wallet's address with its picture, what alone restores it, and Start,
// one press, which makes it (screens/browser-wallet.tsx). Making it spends nothing and signs
// nothing of the person's, so nothing is held and no passkey is asked for (Max, Q399).

import type { Address } from 'viem'
import { TEXTS as ACCOUNT } from '../lib/account-menu'
import { AddrBlocks, AddrPic, ErrorLine, Progress, Screen, ScreenFoot, type useAction } from '../ui'
import { type WordCount, setupSteps } from './recovery-words'
import { SetupClosed } from './setup-network'

export const REVIEW_TEXTS = {
  title: 'Your Winterlock Wallet',
  address: 'This will be your wallet’s address.',
  only: (n: WordCount) => `Only your ${n} words can restore this wallet.`,
  lose: 'Lose them and this browser’s data, and it’s gone.',
  start: 'Start',
}

/** A wallet's address with its picture, as Receive shows it. */
export function WalletAddress(props: { safe: Address }) {
  return (
    <div class="addr-pic-row">
      <AddrPic address={props.safe} size={32} />
      <div class="to-recipient__main">
        <p class="to-recipient__name">{ACCOUNT.wallet}</p>
        <AddrBlocks value={props.safe} testid="wallet-safe" whole />
      </div>
    </div>
  )
}

/** `closed`: why no wallet can be made on its network today (screens/setup-network.tsx). */
export function SetupReview(props: {
  safe: Address
  words: WordCount
  closed: string[] | null
  act: Pick<ReturnType<typeof useAction>, 'busy' | 'step' | 'started' | 'error'>
  onStart: () => unknown
}) {
  const { act } = props
  return (
    <Screen title={REVIEW_TEXTS.title} steps={setupSteps(props.words, 3)} testid="wallet-setup">
      <p>{REVIEW_TEXTS.address}</p>
      <WalletAddress safe={props.safe} />
      <div class="note note--danger" data-testid="setup-words-only">
        <p class="note__title">{REVIEW_TEXTS.only(props.words)}</p>
        <p>{REVIEW_TEXTS.lose}</p>
      </div>
      <SetupClosed lines={props.closed} />
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      <ScreenFoot testid="wallet-setup-foot">
        <button type="button" class="btn btn--primary" data-testid="wallet-confirm" disabled={act.busy} onClick={props.onStart}>
          {REVIEW_TEXTS.start}
        </button>
      </ScreenFoot>
    </Screen>
  )
}
