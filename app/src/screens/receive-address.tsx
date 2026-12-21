import type { ComponentChildren } from 'preact'
import type { Address } from 'viem'
import { AddrBlocks, AddrPic, CopyIconButton, HASH_WORDS, Qr } from '../ui'

/** Receive's address (design/components.css, 42, D; Max, Q302): the code on the middle stage, or
 * the small one on the move step, whose line and button share the screen; then the address as Send
 * shows a named recipient's, its 32 px picture beside the account's name over its blocks, with the
 * copy icon beside them (31), the one thing that copies by itself, the blocks selected whole on a
 * double-click (AddrBlocks' `whole`); then `networks`, the networks it works on (receive.tsx,
 * ReceiveNetworks), or where none has a logo, `network`'s line alone. `label`: whose address it is,
 * in the section's and the code's names ("Your Winterlock Wallet"); `name`: the name over the
 * address ("Winterlock Wallet", a Safe's); `hash`: the # badge on the picture, its words said after
 * the name. */
export function ReceiveAddress(props: { safe: Address; label: string; name: string; hash?: boolean; move?: boolean; networks?: ComponentChildren; network?: string }) {
  const { safe, hash = false, move = false } = props
  return (
    <section class="receive receive--d" aria-label={`${props.label}’s address`}>
      {/* the code on the night ground alone: no bands of colour under it (Max, 18 Dec, Q289) */}
      <div class="receive__poster">
        <Qr text={safe} label={`${props.label}’s address as a QR code`} small={move} medium={!move} />
      </div>
      <div class="addr-copy-row">
        <div class="addr-pic-row">
          <AddrPic address={safe} size={32} hash={hash} />
          <div class="to-recipient__main">
            <p class="to-recipient__name" data-testid="receive-name">
              {props.name}
              {hash && <span class="sr-only">, {HASH_WORDS}</span>}
            </p>
            <AddrBlocks value={safe} testid="receive-address" whole />
          </div>
        </div>
        <CopyIconButton text={safe} class="menu-button addr-copy" iconClass="menu-button__icon" testid="receive-copy" />
      </div>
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
