// Shared amount, recipient and review for a single transfer.
import type { ComponentChildren } from 'preact'
import { useId } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { amountAttrs, exactUnits, outUnits } from '../lib/amounts'
import { AddrBlocks, AddrPic, ShortAddr, posterFigureClass, summaryClass } from '../ui'

export function TransferAmount({ amount, setAmount, unit, reviewing, children }: {
  amount: string; setAmount(value: string): void; unit: string; reviewing: boolean; children?: ComponentChildren
}) {
  const amountId = useId()
  const holdsId = useId()
  return (
    <div class="field">
      <label class="field__label" for={amountId}>
        Amount{unit && <span class="sr-only"> in {unit}</span>}
      </label>
      <div class={`amount-field ${posterFigureClass(amount)}`}>
        <input
          id={amountId}
          class="amount-field__input"
          data-testid="amount-input"
          disabled={reviewing}
          inputMode="decimal"
          autocomplete="off"
          aria-describedby={children ? holdsId : undefined}
          value={amount}
          onInput={(e) => setAmount((e.target as HTMLInputElement).value)}
          placeholder="0.01"
        />
        {unit && (
          <span class="poster__unit" aria-hidden="true" data-testid="amount-unit">
            {unit}
          </span>
        )}
      </div>
      {children && <p class="field__hint" id={holdsId} data-testid="send-holds">{children}</p>}
    </div>
  )
}

/** A transfer's recipient under the address field, its picture beside it: grouped as the look-alike
 * warning speaks of it. */
function RecipientAddress(props: { address: string; testid?: string }) {
  const a = getAddress(props.address)
  return (
    <div class="addr-pic-row">
      <AddrPic address={a} size={32} />
      <AddrBlocks value={a} testid={props.testid} />
    </div>
  )
}

export function TransferRecipient({ to, setTo, reviewing, toAddress, list }: {
  to: string; setTo(value: string): void; reviewing: boolean; toAddress?: string | null; list?: string
}) {
  return (
    <>
      <label>
        To
        <input class="input" data-testid="to-input" disabled={reviewing} list={list} autocomplete="off" spellcheck={false} value={to} onInput={(e) => setTo((e.target as HTMLInputElement).value)} placeholder="0x…" />
      </label>
      {toAddress && <RecipientAddress address={toAddress} testid="to-address" />}
    </>
  )
}

/** A single amount that leads a signing screen's summary, as the poster figure (design/components.css,
 * "A transaction's summary", the poster amount): rounded up, as what leaves is, or `exact`, as
 * typed on Send's review; every digit in the figure's ink, the unit after it at half its size;
 * exact in its title and data-value, as Amount's. */
export function PosterAmount(props: { value: bigint; decimals: number; unit: string; exact?: boolean }) {
  const text = (props.exact ? exactUnits : outUnits)(props.value, props.decimals)
  return (
    <strong class={posterFigureClass(text)} {...amountAttrs(props.value, props.decimals, props.unit)}>
      {text} <span class="poster__unit">{props.unit}</span>
    </strong>
  )
}

export function TransferSummary(review: { amount: bigint; decimals: number; unit: string; to: Address; token?: Address }) {
  return (
    <div class={summaryClass(true)} data-testid="review-summary">
      <p class="tx-summary__poster">
        Send <PosterAmount value={review.amount} decimals={review.decimals} unit={review.unit} exact /> to
      </p>
      <div class="addr-pic-row">
        <AddrPic address={review.to} size={32} />
        <AddrBlocks value={review.to} />
      </div>
      {review.token && (
        <p class="t-small">Token contract <ShortAddr value={review.token} /></p>
      )}
    </div>
  )
}
