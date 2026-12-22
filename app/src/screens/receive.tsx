// Receive: a Safe's address, to copy or to scan, and the networks it works on (#195, Max's Q64),
// each with its logo and name, as option D (Max, Q301, Q302): the code, the address as Send shows a
// named recipient's with the copy icon beside it, then the networks in a row of grey logos and
// names (receive-address.tsx). The member's own Winterlock Wallet has one address on every network
// the build uses, and can receive on one before its first transfer out there creates it; a team
// Safe is named only on the networks where it was seen standing (lib/account-networks.ts,
// networksOf). `move`: the last step of a setup that came from the welcome's "I have a wallet": the
// new Winterlock Wallet's address, for the funds of the member's other wallet, whose key stays as it
// is.

import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { useApp } from '../app'
import { buildNetworks, namesOf, networksOf, shownName } from '../lib/account-networks'
import { joinedSafes } from '../lib/safe-list'
import { isSoloSafe } from '../lib/solo'
import { accountName } from '../lib/wallet-view'
import { NetworkMark, Screen, ScreenFoot, go } from '../ui'
import { ReceiveAddress } from './receive-address'
import { useSafeNames } from './switcher'

/** The sentences of this screen, in one place for the wording read. */
export const TEXTS = {
  /** under the networks' names: one network, or several */
  only: (name: string) => `Send only on ${name}.`,
  onlyThese: 'Same address. Send only on these networks.',
  /** the move step's line, and its fold */
  move: 'Send your funds here from your other wallet.',
  why: 'Why it can receive them already',
  whyLine: (names: string) => `Your Winterlock Wallet’s address is fixed already, so it can receive them on ${names} now, before it exists.`,
}

/** The networks Receive names, under the address (design/components.css, 42, D, and 49): a row of
 * grey logos and names in the build's order that wraps, a name never broken, then the line under
 * it, muted: "Same address. Send only on these networks.", on one network "Send only on Sepolia.". */
export function ReceiveNetworks(props: { chains: number[] }) {
  return (
    <div class="receive__on" data-testid="receive-networks" data-chains={props.chains.join(' ')}>
      <ul class="receive__networks receive__networks--quiet" role="list">
        {props.chains.map((c) => (
          <li key={c} data-chain={c}>
            <NetworkMark chain={c} />
            {shownName(c)}
          </li>
        ))}
      </ul>
      <p class="t-small t-muted" data-testid="receive-network">
        {props.chains.length === 1 ? TEXTS.only(shownName(props.chains[0])) : TEXTS.onlyThese}
      </p>
    </div>
  )
}

export function Receive(props: { chain: number; safe: Address; move?: boolean }) {
  const app = useApp()
  const dev = app.safeAccount
  const owner = dev ? getAddress(dev.owner) : null
  const wallet = !!owner && isSoloSafe(props.safe, owner)
  // the name over the address, as Send names the account (the name the member gave it, else its own)
  const given = useSafeNames()(props.chain, props.safe)
  const label = wallet ? 'Your Winterlock Wallet' : (given ?? 'Safe')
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
      {/* the code on its stage on the night ground, small on the move step so the step's line and
          button share the screen; the address with its name and the copy icon, the # badge on the
          member's own wallet as on Send; then the networks, once read (receive-address.tsx) */}
      <ReceiveAddress safe={props.safe} label={label} name={accountName(wallet, given)} hash={wallet} move={move} networks={chains && <ReceiveNetworks chains={chains} />} />
      {move && (
        <ScreenFoot testid="receive-foot">
          <button class="btn btn--primary" type="button" data-testid="receive-done" onClick={() => go(home)}>
            Go to your wallet
          </button>
        </ScreenFoot>
      )}
    </Screen>
  )
}
