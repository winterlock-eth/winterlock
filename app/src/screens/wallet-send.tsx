import { useState } from 'preact/hooks'
import { type Address, isAddress, zeroAddress } from 'viem'
import { useWallet } from '../wallet-context'
import { exactUnits } from '../lib/amounts'
import {
  type FlatAccount, connectFlat, flatPayment, readFlat, readPendingFlat, requireNoPayment,
  requireReviewedAccount, resolveFlatPayment, resumeFlatPayment,
} from '../lib/flat-owner'
import type { FlatOutcome } from '../lib/flat-receipt'
import { type TransferReview, reviewTransfer } from '../lib/flat-transfer'
import { recordRecipient } from '../lib/recipient-book'
import { Addr, ErrorLine, HoldButton, Panel, Progress, Screen, ScreenFoot, useAction } from '../ui'
import { TransferAmount, TransferRecipient, TransferSummary } from './transfer-fields'

export type PendingTransfer = NonNullable<Awaited<ReturnType<typeof readPendingFlat>>>

type Props = { wallet: FlatAccount; chain: number; pending?: PendingTransfer; reopen(): void }

const eth = (value: bigint) => exactUnits(value, 18) + ' ETH'

function Terms({ wallet, chain, nonce, value, total, receiver }: Pick<Props, 'wallet' | 'chain'> & {
  nonce: bigint; value: bigint; total: bigint; receiver?: Address
}) {
  return (
    <>
      <p>Local Anvil · chain {chain} · Safe nonce {String(nonce)}</p>
      <Addr label="From" value={wallet.safe} full />
      <p data-testid="relayer-cost">Maximum fee {eth(total)}. Total at most {eth(value + total)}.</p>
      {receiver && receiver !== zeroAddress && <Addr label="Fee recipient" value={receiver} full />}
    </>
  )
}

/** A signed transfer takes precedence over any new payment. Its only write
 * is resubmission of the original bytes following another explicit review. */
export function WalletSend(props: Props) {
  const { wallet, pending, chain, reopen } = props
  const { env } = useWallet()
  const act = useAction()
  const [to, setTo] = useState('')
  const [amount, setAmount] = useState('')
  const [review, setReview] = useState<TransferReview>()

  function preview(e: Event) {
    e.preventDefault()
    if (act.busy || pending || review) return
    void act.run(async step => {
      step('Checking the recipient, available balance and fee')
      const local = await connectFlat()
      await requireNoPayment(env.db)
      const current = await readFlat(env, local)
      requireReviewedAccount(wallet, current)
      setReview(await reviewTransfer(env.db, local, current, to, amount))
    })
  }
  async function paid(address: Address) {
    // A history write failure cannot make a verified payment payable again.
    await recordRecipient(env.db, chain, wallet.safe, address).catch(() => {})
    reopen()
  }
  function send() {
    if (act.busy || !review || pending) return
    void act.run(async step => {
      const local = await connectFlat()
      try {
        await flatPayment(env, local, review.tx, step, review.quote, review.tree, review.wallet)
      } catch (e) {
        if (await readPendingFlat(env, local)) return reopen()
        throw e
      }
      await paid(review.tx.to)
    })
  }
  function check(resubmit: boolean) {
    if (!pending || act.busy) return
    void act.run(async step => {
      const local = await connectFlat()
      if (resubmit) {
        await resumeFlatPayment(env, local, step, pending.hash)
        return paid(pending.to)
      }
      const result = await resolveFlatPayment(env, local, pending.hash, step)
      if (result.status === 'paid') return paid(pending.to)
      reopen()
    })
  }
  const status = <>
    <Progress step={act.step} started={act.started} />
    <ErrorLine error={act.error} />
  </>
  if (pending) return (
    <Screen title="Pending transfer" testid="send-pending">
      <Panel title="Already signed">
        <p>This payment may still execute. Check its receipt before sending again.</p>
        <TransferSummary amount={pending.value} to={pending.to} decimals={18} unit="ETH" />
        <Terms {...props} nonce={pending.nonce} value={pending.value} total={pending.total} receiver={pending.receiver} />
        <Addr value={pending.hash} label="Safe transaction hash" testid="pending-hash" />
        {status}
        <button class="btn btn--secondary" type="button" disabled={act.busy} data-testid="check-receipt" onClick={() => check(false)}>Check receipt</button>
        {wallet.nonce === pending.nonce &&
          <HoldButton label="Hold to resend the same signed payment" disabled={act.busy} testid="retry-payment" onDone={() => check(true)} />}
      </Panel>
    </Screen>
  )
  return (
    <Screen title="New transfer" back="/" testid="send">
      {!review ? (
        <form class="panel" onSubmit={preview}>
          <TransferAmount amount={amount} setAmount={setAmount} reviewing={act.busy} unit="ETH">
            Your wallet holds {eth(wallet.balance)}.
          </TransferAmount>
          <TransferRecipient to={to} setTo={setTo} reviewing={act.busy} toAddress={isAddress(to.trim()) ? to.trim() : null} />
          <p class="t-small">Local Anvil · chain {chain} · Test funds only</p>
          {status}
          <ScreenFoot testid="send-form-foot">
            <button type="submit" class="btn btn--primary" disabled={act.busy} data-testid="review">Review</button>
          </ScreenFoot>
        </form>
      ) : (
        <Panel title="Check before you sign" testid="send-review">
          <TransferSummary amount={review.tx.value} to={review.tx.to} decimals={18} unit="ETH" />
          {!review.known && <p class="t-small">New recipient. Compare every character with the address you intended to pay.</p>}
          {review.similar.map(address => (
            <div class="note note--pending" key={address} data-testid="look-alike">
              <p>This is a different address from one this browser knows. Check for a copying mistake.</p>
              <Addr label="Similar address" value={address} full />
            </div>
          ))}
          <Terms {...props} nonce={review.tx.nonce} value={review.tx.value} total={review.quote?.total ?? 0n} receiver={review.quote?.receiver} />
          <p class="t-small">{review.tree ? 'This payment uses a D6 one-time key.' : 'This payment uses the reusable device key.'}</p>
          {status}
          <ScreenFoot testid="send-foot">
            <button type="button" class="btn btn--secondary" disabled={act.busy} data-testid="edit-payment" onClick={() => { act.setError(null); setReview(undefined) }}>Edit</button>
            {!act.error && <HoldButton label="Hold to sign and send" testid="hold-send" disabled={act.busy} onDone={send} />}
          </ScreenFoot>
        </Panel>
      )}
    </Screen>
  )
}

const descriptions = {
  paid: 'The payment executed.',
  cancelled: 'The cancellation executed.',
  failed: 'The payment failed and used the nonce. Check the fee before paying again.',
  retired: 'The signing keys were retired. This payment can no longer execute.',
  superseded: 'A different transaction used this nonce. Check what executed before paying again.',
}

export function TransferResult({ result }: { result: FlatOutcome }) {
  return (
    <Panel title="Last transfer" testid="send-result">
      <p data-testid="done" data-status={result.status} data-hash={result.transaction}>{descriptions[result.status]}</p>
      {result.status === 'paid' && result.payment && <Addr value={result.payment.to} label={`Paid ${eth(BigInt(result.payment.value))} to`} testid="paid-to" full />}
      <p>Safe nonce {result.nonce}{result.refund != null && ` · Fee ${eth(BigInt(result.refund))}`}</p>
      {result.transaction && <Addr value={result.transaction} label="Transaction hash" />}
      <Addr value={result.hash} label="Safe transaction hash" />
    </Panel>
  )
}
