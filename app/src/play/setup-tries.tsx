// The options for the last screen before a wallet is made (play/states-setup-tries.ts; Max, 22 Dec:
// “Be more simpler here”): the wallet's own screen (screens/setup-review.tsx) with other words.
// Nothing is made here: the hold, or the passkey, leads to the sample wallet's Home. What an option
// leaves out is in the wallet's Details, from the menu on Home (screens/safe-home.tsx).

import type { ComponentChildren } from 'preact'
import { parseEther } from 'viem'
import { TEXTS as ACCOUNT } from '../lib/account-menu'
import { termsText } from '../lib/flat-refusals'
import { vaultView } from '../lib/vault'
import { SetupReview } from '../screens/setup-review'
import { useWallet } from '../wallet-context'
import { Addr, AddrBlocks, AddrPic, go, useAction } from '../ui'
import { READY_OVER } from './states-welcome'
import { CHAIN, OWNER, WALLET } from './world'

/** `shipped`: as the wallet has it; `address`: your address alone; `none`: no address; `details`:
 * your address, and the technical part in a fold. */
export type SetupLook = 'shipped' | 'address' | 'none' | 'details'
export const SETUP_TRY: { look: SetupLook | null } = { look: null }
export const SETUP_TRY_ROUTE = '/setup/review'

const NETWORK = 'Ethereum Sepolia'
/** What the relayer offers a setup, as the test networks' build says it: a sample. */
const TERMS = termsText({ served: true, setups: { perDay: 20, leftToday: 18, resetsAt: '' }, grant: { eth: { amount: parseEther('0.002'), perDay: 20, leftToday: 18 } } }, NETWORK).lines

export const SETUP_TRY_TEXTS = {
  address: 'This will be your wallet’s address.',
  none: 'Your new wallet is made in this browser, and only this browser can sign for it.',
  noBackup: 'There is no backup',
  lose: (passkey: boolean) => `If you lose your ${passkey ? 'passkey' : 'password'} or delete this browser’s data, you lose this wallet and everything in it.`,
  details: 'Details',
  safe: 'Your wallet is a Safe, a smart contract, with one signer: yours.',
  signer: 'Your Winterlock signer',
  keys: 'This browser holds the signer’s two keys: one signs what you send and the messages you sign, the other decides which keys may sign.',
}
const T = SETUP_TRY_TEXTS

function Address() {
  return (
    <>
      <p>{T.address}</p>
      <div class="addr-pic-row">
        <AddrPic address={WALLET} size={32} />
        <div class="to-recipient__main">
          <p class="to-recipient__name">{ACCOUNT.wallet}</p>
          <AddrBlocks value={WALLET} testid="wallet-safe" whole />
        </div>
      </div>
    </>
  )
}

const WORDS: Record<Exclude<SetupLook, 'shipped'>, () => ComponentChildren> = {
  address: () => <Address />,
  none: () => <p>{T.none}</p>,
  details: () => <Address />,
}

/** Option 3's fold, under the warning, which so stays in view on the shortest panel. */
function Technical() {
  return (
    <details class="disclosure" data-testid="setup-details">
      <summary class="disclosure__summary">{T.details}</summary>
      <div class="disclosure__body">
        <p class="t-small">{T.safe}</p>
        <Addr value={OWNER} label={T.signer} testid="wallet-owner" full />
        <p class="t-small">{T.keys}</p>
      </div>
    </details>
  )
}

export function SetupTry({ look }: { look: SetupLook }) {
  const passkey = !!vaultView(useWallet().env.db).passkey
  const act = useAction()
  const terms = TERMS.map((line) => (
    <p key={line} class="t-small">
      {line}
    </p>
  ))
  return (
    <SetupReview
      network={{ chain: CHAIN, name: NETWORK }}
      safe={WALLET}
      owner={OWNER}
      passkey={passkey}
      act={act}
      onConfirm={() => {
        READY_OVER.at = 'create'
        go('/')
      }}
      terms={<div class="note">{terms}</div>}
    >
      {look === 'shipped' ? null : (
        <>
          <div class="note note--pending">
            <p data-testid="setup-network">{NETWORK} · Test funds only</p>
            {terms}
          </div>
          {WORDS[look]()}
          <div class="note note--danger" data-testid="setup-no-backup">
            <p class="note__title">{T.noBackup}</p>
            <p>{T.lose(passkey)}</p>
          </div>
          {look === 'details' && <Technical />}
        </>
      )}
    </SetupReview>
  )
}
