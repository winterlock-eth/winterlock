import type { ComponentChildren } from 'preact'
import type { Address } from 'viem'
import { AddrBlocks, AddrPic, HASH_WORDS, Qr, icon, useCopy } from '../ui'

/** The copy icon's name, for a screen reader and in its tip, and what it says once copied. */
export const COPY_TEXTS = { copy: 'Copy address', copied: 'Copied' } as const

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
  const [done, copy] = useCopy(safe)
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
        <button type="button" class={`menu-button addr-copy${done ? ' is-done' : ''}`} aria-label={COPY_TEXTS.copy} title={COPY_TEXTS.copy} data-testid="receive-copy" data-value={safe} onClick={copy}>
          <svg class="menu-button__icon" aria-hidden="true" focusable="false">
            <use href={icon(done ? 'state-yes' : 'addr-copy')} />
          </svg>
        </button>
        <span class="sr-only" aria-live="polite">
          {done ? COPY_TEXTS.copied : ''}
        </span>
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
