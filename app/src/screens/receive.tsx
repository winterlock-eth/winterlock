// Receive: a Safe's address, to copy or to scan, and the one network it is on. `move`: the last
// step of a setup that came from the welcome's "I have a wallet": the new Winterlock Wallet's
// address, for the funds of the member's other wallet, whose key stays as it is.

import { type Address, getAddress } from 'viem'
import { useApp } from '../app'
import { chainById } from '../lib/chains'
import { isSoloSafe } from '../lib/solo'
import { Addr, Qr, Screen, go } from '../ui'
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
      {/* the poster: the code and the address whole, a step larger, on the night; on the move
          step the code on the small stage, so the step's line and button share the screen */}
      <section class="receive-band" aria-label={`${name}’s address`}>
        <Qr text={props.safe} label={`${name}’s address as a QR code`} small={move} />
        <Addr value={props.safe} testid="receive-address" full />
      </section>
      <div class="note note--pending">
        <p data-testid="receive-network">Send only on {c.name}.</p>
      </div>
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
