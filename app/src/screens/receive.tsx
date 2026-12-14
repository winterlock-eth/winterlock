// Receive: a Safe's address, to copy or to scan, and the one network it is on. `move`: the last
// step of a setup that came from the welcome's "I have a wallet": the new Winterlock Wallet's
// address, for the funds of the member's other wallet, whose key stays as it is.

import { type Address, getAddress } from 'viem'
import { useApp } from '../app'
import { chainById } from '../lib/chains'
import { isSoloSafe } from '../lib/solo'
import { AddrBlocks, AddrPic, CopyButton, HASH_WORDS, Qr, Screen, go } from '../ui'
import { setupSteps } from './setup'

export function Receive(props: { chain: number; safe: Address; move?: boolean }) {
  const app = useApp()
  const c = chainById(props.chain)
  const dev = app.adminDevice
  const wallet = !!dev && isSoloSafe(props.safe, getAddress(dev.owner))
  const name = wallet ? 'Your Winterlock Wallet' : 'Safe'
  const home = `/safe/${props.chain}/${props.safe}`
  const move = !!props.move && wallet
  return (
    <Screen
      title={move ? 'Move your funds in' : 'Receive'}
      back={home}
      testid="receive"
      steps={move ? setupSteps('last', { intent: 'wallet', newWords: dev?.adminDevice === 'browser' && !dev.wordsMovedIn, companion: dev?.txDevice === 'phone' }) : null}
    >
      {/* the step in one short line, why the address works already in a fold */}
      {move && (
        <>
          <p data-testid="receive-move">Send your funds here from your other wallet.</p>
          <details class="disclosure" data-testid="receive-move-why">
            <summary class="disclosure__summary">Why it can receive them already</summary>
            <div class="disclosure__body">
              <p class="t-small">Your Winterlock Wallet’s address is fixed already, so it can receive them on {c.name} now, before it exists.</p>
            </div>
          </details>
        </>
      )}
      {/* the network first, large, with its warning (design/components.css, "Receive"); then the
          code on its stage over the alpenglow strata, small on the move step so the step's line
          and button share the screen; then the address whole beside its picture, and Copy, the
          one primary unless the move step's button is */}
      <section class="receive" aria-label={`${name}’s address`}>
        <div class="note note--pending receive__network">
          <p class="receive__network-name">{c.name}</p>
          <p class="receive__network-line" data-testid="receive-network">Send only on {c.name}.</p>
        </div>
        <div class="receive__poster">
          <Qr text={props.safe} label={`${name}’s address as a QR code`} small={move} />
          <div class="receive__strata stratum--bleed" aria-hidden="true" />
        </div>
        <div class="receive__address">
          <div class="addr-pic-row">
            {/* the member's own wallet: its badge, as its signer signs with hash-based keys (design/components.css, 40) */}
            <AddrPic address={props.safe} size={32} hash={wallet} />
            <AddrBlocks value={props.safe} testid="receive-address" />
            {wallet && <span class="sr-only">{HASH_WORDS}</span>}
          </div>
          <CopyButton text={props.safe} primary={!move} />
        </div>
      </section>
      {move && (
        <div class="actions">
          <button class="btn btn--primary" type="button" data-testid="receive-done" onClick={() => go(home)}>
            Go to your wallet
          </button>
        </div>
      )}
    </Screen>
  )
}
