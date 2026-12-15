// Receive: a Safe's address, to copy or to scan, and the networks it works on (#195, Max's Q64),
// each with its logo and name. The member's own Winterlock Wallet has one address on every network
// the build uses, and can receive on one before its first transfer out there creates it; a team
// Safe is named only on the networks where it was seen standing (lib/account-networks.ts,
// networksOf). `move`: the last step of a setup that came from the welcome's "I have a wallet": the
// new Winterlock Wallet's address, for the funds of the member's other wallet, whose key stays as it
// is.

import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { useApp } from '../app'
import { buildNetworks, namesOf, networksOf, shownName } from '../lib/account-networks'
import { joinedSafes } from '../lib/admin-join'
import { isSoloSafe } from '../lib/solo'
import { AddrBlocks, AddrPic, CopyButton, HASH_WORDS, NetworkMark, Qr, Screen, go } from '../ui'
import { setupSteps } from './setup'

/** The sentences of this screen, in one place for the wording read. */
export const TEXTS = {
  /** under the networks' names: one network, or several */
  only: (name: string) => `Send only on ${name}.`,
  onlyThese: 'Send only on these networks.',
  /** the move step's line, and its fold */
  move: 'Send your funds here from your other wallet.',
  why: 'Why it can receive them already',
  whyLine: (names: string) => `Your Winterlock Wallet’s address is fixed already, so it can receive them on ${names} now, before it exists.`,
}

/** The networks Receive names (design/components.css, 42 and 49), in the note that leads the
 * screen: on one network its logo and its name at 32 px, the largest words on the screen; on
 * several, each its logo and its name in a list that wraps as words do; then the warning in the
 * violet text. */
export function ReceiveNetworks(props: { chains: number[] }) {
  const one = props.chains.length === 1
  return (
    <div class="note note--pending receive__network" data-testid="receive-networks" data-chains={props.chains.join(' ')}>
      {one ? (
        <p class="receive__network-name">
          <NetworkMark chain={props.chains[0]} size={24} />
          {shownName(props.chains[0])}
        </p>
      ) : (
        <ul class="receive__networks" role="list">
          {props.chains.map((c) => (
            <li key={c} data-chain={c}>
              <NetworkMark chain={c} />
              {shownName(c)}
            </li>
          ))}
        </ul>
      )}
      <p class="receive__network-line" data-testid="receive-network">
        {one ? TEXTS.only(shownName(props.chains[0])) : TEXTS.onlyThese}
      </p>
    </div>
  )
}

export function Receive(props: { chain: number; safe: Address; move?: boolean }) {
  const app = useApp()
  const dev = app.adminDevice
  const owner = dev ? getAddress(dev.owner) : null
  const wallet = !!owner && isSoloSafe(props.safe, owner)
  const name = wallet ? 'Your Winterlock Wallet' : 'Safe'
  const home = `/safe/${props.chain}/${props.safe}`
  const move = !!props.move && wallet
  // the networks it works on: the wallet's at once, a team Safe's once the list is read
  const [chains, setChains] = useState<number[] | null>(() => (wallet ? buildNetworks() : null))
  useEffect(() => {
    if (wallet) return
    let live = true
    joinedSafes(app.env.db)
      .then((l) => networksOf(app.env.db, props.safe, owner, [props.chain, ...l.filter((e) => e.safe.toLowerCase() === props.safe.toLowerCase()).map((e) => e.chain)]))
      .then(
        (c) => live && setChains(c),
        () => live && setChains([props.chain]),
      )
    return () => {
      live = false
    }
  }, [])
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
          <p data-testid="receive-move">{TEXTS.move}</p>
          <details class="disclosure" data-testid="receive-move-why">
            <summary class="disclosure__summary">{TEXTS.why}</summary>
            <div class="disclosure__body">
              <p class="t-small">{TEXTS.whyLine(namesOf(chains ?? [props.chain]))}</p>
            </div>
          </details>
        </>
      )}
      {/* the networks first, with their warning (design/components.css, 42 and 49); then the code
          on its stage over the alpenglow strata, small on the move step so the step's line and
          button share the screen; then the address whole beside its picture, and Copy, the one
          primary unless the move step's button is */}
      <section class="receive" aria-label={`${name}’s address`}>
        {chains && <ReceiveNetworks chains={chains} />}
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
