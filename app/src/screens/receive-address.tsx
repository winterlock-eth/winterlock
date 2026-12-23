import type { ComponentChildren } from 'preact'
import type { Address } from 'viem'
import { AddrFull, Qr } from '../ui'

/** Receive's address (design/components.css, 42, D; Max, Q302): the code on the middle stage, or
 * the small one on the move step, whose line and button share the screen; then the address whole
 * under the account's name (AddrFull); then `networks`, the networks it works on (receive.tsx,
 * ReceiveNetworks), or where none has a logo, `network`'s line alone. `label`: whose address it is,
 * in the section's and the code's names ("Your Winterlock Wallet"); `name`: the name over the
 * address ("Winterlock Wallet", a Safe's); `hash`: the # badge on the picture and its words. */
export function ReceiveAddress(props: { safe: Address; label: string; name: string; hash?: boolean; move?: boolean; networks?: ComponentChildren; network?: string }) {
  const { safe, hash = false, move = false } = props
  return (
    <section class="receive receive--d" aria-label={`${props.label}’s address`}>
      {/* the code on the night ground alone: no bands of colour under it (Max, 18 Dec, Q289) */}
      <div class="receive__poster">
        <Qr text={safe} label={`${props.label}’s address as a QR code`} small={move} medium={!move} />
      </div>
      <AddrFull value={safe} name={<span data-testid="receive-name">{props.name}</span>} hash={hash} testid="receive-address" copyTestid="receive-copy" />
      {props.networks ??
        (props.network && (
          <div class="receive__on">
            <p class="t-small t-muted" data-testid="receive-network">
              Send only on {props.network}.
            </p>
          </div>
        ))}
    </section>
  )
}
