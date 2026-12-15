import { useEffect, useState } from 'preact/hooks'
import { type Address, isAddress, zeroAddress } from 'viem'
import { useWallet } from '../wallet-context'
import { exactUnits } from '../lib/amounts'
import type { FlatIntent } from '../lib/flat-intent'
import {
  type FlatAccount, connectFlat, flatPayment, readFlat, readPendingFlat, requireNoPayment,
  requireReviewedAccount, resolveFlatPayment, resumeFlatPayment,
} from '../lib/flat-owner'
import type { FlatOutcome } from '../lib/flat-receipt'
import { type FlatToken, flatTokenBalances } from '../lib/flat-tokens'
import { type TransferReview, reviewTransfer } from '../lib/flat-transfer'
import { recordRecipient } from '../lib/recipient-book'
import { Addr, ErrorLine, HoldButton, Panel, Progress, Screen, ScreenFoot, useAction } from '../ui'
import { TransferAmount, TransferRecipient, TransferSummary } from './transfer-fields'

export type PendingTransfer = NonNullable<Awaited<ReturnType<typeof readPendingFlat>>>

type Props = { wallet: FlatAccount; chain: number; pending?: PendingTransfer; reopen(): void }

const eth = (value: bigint) => exactUnits(value, 18) + ' ETH'
const units = (value: bigint, token?: Pick<FlatToken, 'symbol' | 'decimals'>) =>
  token ? `${exactUnits(value, token.decimals)} ${token.symbol}` : eth(value)

/** What a transfer sends, as its summary shows it: ETH, or a listed token to its recipient. */
function sent(intent: FlatIntent, to: Address, value: bigint) {
  return intent.kind === 'erc20'
    ? { amount: intent.amount, decimals: intent.token.decimals, unit: intent.token.symbol, to: intent.to, token: intent.token.address }
    : { amount: value, decimals: 18, unit: 'ETH', to }
}

function Terms({ wallet, chain, nonce, value, total, receiver, token }: Pick<Props, 'wallet' | 'chain'> & {
  nonce: bigint; value: bigint; total: bigint; receiver?: Address; token?: boolean
}) {
  return (
    <>
      <p>Local Anvil · chain {chain} · Safe nonce {String(nonce)}</p>
      <Addr label="From" value={wallet.safe} full />
      <p data-testid="relayer-cost">Maximum fee {eth(total)}.{!token && ` Total at most ${eth(value + total)}.`}</p>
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
  // The listed tokens with code here, and the Safe's balance of each. Empty: ETH only.
  const [assets, setAssets] = useState<{ token: FlatToken; balance: bigint }[]>([])
  const [asset, setAsset] = useState('')
  const chosen = assets.find(a => a.token.address === asset)

  useEffect(() => {
    if (pending) return
    let active = true
    connectFlat().then(local => flatTokenBalances(local, wallet.safe)).then(list => { if (active) setAssets(list) }, () => {})
    return () => { active = false }
  }, [wallet.safe, pending])

  function preview(e: Event) {
    e.preventDefault()
    if (act.busy || pending || review) return
    void act.run(async step => {
      step('Checking the recipient, available balance and fee')
      const local = await connectFlat()
      await requireNoPayment(env.db)
      const current = await readFlat(env, local)
      requireReviewedAccount(wallet, current)
      setReview(await reviewTransfer(env.db, local, current, to, amount, chosen?.token))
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
        await flatPayment(env, local, review.intent, step, review.quote, review.tree, review.wallet)
      } catch (e) {
        if (await readPendingFlat(env, local)) return reopen()
        throw e
      }
      await paid(sent(review.intent, review.tx.to, review.tx.value).to)
    })
  }
  function check(resubmit: boolean) {
    if (!pending || act.busy) return
    void act.run(async step => {
      const local = await connectFlat()
      const payee = sent(pending.intent, pending.to, pending.value).to
      if (resubmit) {
        await resumeFlatPayment(env, local, step, pending.hash)
        return paid(payee)
      }
      const result = await resolveFlatPayment(env, local, pending.hash, step)
      if (result.status === 'paid') return paid(payee)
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
        <TransferSummary {...sent(pending.intent, pending.to, pending.value)} />
        <Terms {...props} nonce={pending.nonce} value={pending.value} total={pending.total} receiver={pending.receiver} token={pending.intent.kind === 'erc20'} />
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
          {assets.length > 0 && (
            <label>
              Asset
              <select class="input" data-testid="asset-select" disabled={act.busy} value={asset}
                onChange={e => setAsset((e.target as HTMLSelectElement).value)}>
                <option value="">ETH</option>
                {assets.map(a => <option key={a.token.address} value={a.token.address}>{a.token.symbol}</option>)}
              </select>
            </label>
          )}
          <TransferAmount amount={amount} setAmount={setAmount} reviewing={act.busy} unit={chosen?.token.symbol ?? 'ETH'}>
            Your wallet holds {chosen ? units(chosen.balance, chosen.token) : eth(wallet.balance)}.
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
          <TransferSummary {...sent(review.intent, review.tx.to, review.tx.value)} />
          {!review.known && <p class="t-small">New recipient. Compare every character with the address you intended to pay.</p>}
          {review.similar.map(address => (
            <div class="note note--pending" key={address} data-testid="look-alike">
              <p>This is a different address from one this browser knows. Check for a copying mistake.</p>
              <Addr label="Similar address" value={address} full />
            </div>
          ))}
          <Terms {...props} nonce={review.tx.nonce} value={review.tx.value} total={review.quote?.total ?? 0n} receiver={review.quote?.receiver} token={review.intent.kind === 'erc20'} />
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
      {result.status === 'paid' && result.payment && <Addr value={result.payment.to} testid="paid-to" full
        label={result.payment.kind === 'call' ? 'Called' : `Paid ${units(BigInt(result.payment.value), result.payment.token)} to`} />}
      <p>Safe nonce {result.nonce}{result.refund != null && ` · Fee ${eth(BigInt(result.refund))}`}</p>
      {result.transaction && <Addr value={result.transaction} label="Transaction hash" />}
      <Addr value={result.hash} label="Safe transaction hash" />
    </Panel>
  )
}
