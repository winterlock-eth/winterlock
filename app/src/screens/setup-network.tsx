// The network a new wallet, or one brought back from its words, works on (test networks only), and
// what the relayer says where no setup can be made there today.
import { useEffect, useState } from 'preact/hooks'
import { termsText } from '../lib/flat-refusals'
import { DEFAULT_FLAT_TESTNET, FLAT_TESTNETS, flatNetworkName, flatTestnets } from '../lib/flat-networks'
import { flatRelayerTerms } from '../lib/flat-relay'
import { Screen, ScreenFoot } from '../ui'

/** Why no wallet can be made on `chain` today, in short lines; null while one can, while it is
 * read, or where the terms can't be read: the setup itself then says what is wrong. */
export function useSetupClosed(chain: number | undefined): string[] | null {
  const [closed, setClosed] = useState<{ chain: number; lines: string[] } | null>(null)
  useEffect(() => {
    if (!flatTestnets() || chain === undefined) return
    let live = true
    setClosed(null)
    flatRelayerTerms(chain).then(
      (t) => {
        const { open, lines } = termsText(t, flatNetworkName(chain))
        if (live && !open) setClosed({ chain, lines })
      },
      () => {},
    )
    return () => {
      live = false
    }
  }, [chain])
  return closed && closed.chain === chain ? closed.lines : null
}

export function SetupClosed(props: { lines: string[] | null }) {
  const { lines } = props
  if (!lines) return null
  return (
    <div class="note note--pending" data-testid="setup-closed">
      {lines.map((line) => (
        <p key={line} class="t-small">
          {line}
        </p>
      ))}
    </div>
  )
}

/** The network's choice. The wallet's address is the same on each. `restore`: for a wallet brought
 * back, which the relayer's setups don't limit. */
export function ChooseNetwork(props: { restore?: boolean; back?: string; onBack?: () => void; onChoose: (chain: number) => void }) {
  const [chain, setChain] = useState(DEFAULT_FLAT_TESTNET)
  const closed = useSetupClosed(props.restore ? undefined : chain)
  return (
    <Screen title={props.restore ? 'Which network?' : 'Choose a network'} back={props.back ?? '/'} onBack={props.onBack} testid="network-choice">
      <fieldset class="choice-group" data-testid="network-options">
        <legend class="field__label">Network</legend>
        {FLAT_TESTNETS.map((id) => (
          <label key={id} class="choice">
            <input type="radio" name="flat-network" data-testid="network-option" data-chain={id} checked={chain === id} onChange={() => setChain(id)} />
            <span>{flatNetworkName(id)}</span>
          </label>
        ))}
      </fieldset>
      <p class="t-small">{props.restore ? 'The network your wallet is on.' : 'This wallet works on this network only.'}</p>
      <SetupClosed lines={closed} />
      <ScreenFoot testid="network-foot">
        <button class="btn btn--primary" type="button" data-testid="network-continue" onClick={() => props.onChoose(chain)}>
          Continue
        </button>
      </ScreenFoot>
    </Screen>
  )
}
