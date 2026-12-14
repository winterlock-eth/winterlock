import { useState } from 'preact/hooks'
import { type Hex, formatEther, getAddress, hashMessage, isAddress, parseEther } from 'viem'
import { useApp } from '../app'
import { memberSession } from '../core/client'
import { type FlatAccount, connectFlat, flatMessage, flatPayment, readFlat, readPendingFlat, replaceFlatDevice, resumeFlatPayment, setupFlat } from '../lib/flat-owner'
import { type FlatQuote, quoteFlat } from '../lib/flat-relay'
import { type SafeTx, safeTx } from '../lib/safe'
import { Addr, ErrorLine, Panel, Progress, Screen, useAction } from '../ui'

/** Only direct development mode uses an unlocked RPC account. */
export default function FlatWallet() {
  const { env } = useApp()
  const sponsored = !!import.meta.env.VITE_FLAT_RELAYER
  const act = useAction()
  const [wallet, setWallet] = useState<FlatAccount>()
  const [recipient, setRecipient] = useState('')
  const [amount, setAmount] = useState('')
  const [review, setReview] = useState<{ tx: SafeTx; quote?: FlatQuote }>()
  const [pending, setPending] = useState<Awaited<ReturnType<typeof readPendingFlat>>>()
  const [receipt, setReceipt] = useState<Hex>()
  const [text, setText] = useState('')
  const [signed, setSigned] = useState(false)

  const [confirming, setConfirming] = useState(false)
  const [replaced, setReplaced] = useState(false)

  function replace() {
    if (!wallet) return
    void act.run(async step => {
      const local = await connectFlat()
      const manager = memberSession()
      try {
        setWallet(await replaceFlatDevice(env, manager, local, wallet, step))
        setReplaced(true)
        setSigned(false)
      } catch (e) {
        setWallet(undefined)
        throw e
      } finally {
        setConfirming(false)
        manager.end()
      }
    })
  }
  function open() {
    void act.run(async step => {
      step('Connecting to local Anvil')
      const local = await connectFlat()
      const manager = memberSession()
      try {
        const account = await setupFlat(env, manager, local, step)
        setPending(await readPendingFlat(env, local))
        setWallet(account)
      } finally {
        manager.end()
      }
    })
  }
  function topUp() {
    if (!wallet) return
    void act.run(async step => {
      step('Sending local test ETH to your Safe')
      const local = await connectFlat()
      await local.send(wallet.safe, '0x', parseEther('1'))
      setWallet(await readFlat(env, local))
    })
  }
  function preview(e: Event) {
    e.preventDefault()
    if (!wallet) return
    act.setError(null)
    if (!isAddress(recipient)) return act.setError('Enter an Ethereum address.')
    if (!/^\d+(\.\d{1,18})?$/.test(amount)) return act.setError('Enter an ETH amount with at most 18 decimal places.')
    const value = parseEther(amount)
    if (value <= 0n || value > wallet.balance) return act.setError('Enter a positive amount within your Safe balance.')
    const tx = safeTx({ to: getAddress(recipient), nonce: wallet.nonce, value })
    setReceipt(undefined)
    if (!import.meta.env.VITE_FLAT_RELAYER) return setReview({ tx })
    void act.run(async step => {
      step('Checking the local relayer’s quote')
      const local = await connectFlat()
      const quote = await quoteFlat(local.chain, wallet, tx)
      setReview({ tx, quote })
    })
  }
  function send() {
    if (!review && !pending) return
    void act.run(async step => {
      const local = await connectFlat()
      try {
        const result = pending
          ? await resumeFlatPayment(env, local, step)
          : await flatPayment(env, local, review!.tx, step, review!.quote)
        setReceipt(result.transactionHash)
        setReview(undefined)
        setPending(undefined)
        setAmount('')
        setWallet(await readFlat(env, local))
      } catch (error) {
        const saved = await readPendingFlat(env, local)
        if (saved) {
          setReview(undefined)
          setPending(saved)
        }
        throw error
      }
    })
  }
  function signMessage() {
    void act.run(async step => {
      step('Checking the message signature with the Safe')
      await flatMessage(env, await connectFlat(), hashMessage(text))
      setSigned(true)
    })
  }

  return (
    <Screen title="Flat owner" back="/" testid="flat-wallet">
      <Panel title="Local Anvil only" tone="warn">
        <p>Use disposable test funds. Both keys live in this browser, encrypted by your password. There is no backup.</p>
        {sponsored && <p class="t-small" data-testid="flat-sponsored">The local relayer pays for setup and device replacement. A new wallet receives 1 test ETH. Review the refund before each payment.</p>}
        {!sponsored && !wallet && <p class="t-small">Start <code>npm run flat:local</code> in the app folder. Anvil pays for setup.</p>}
      </Panel>
      {!wallet ? (
        <Panel title="One signer, one Safe">
          <p>Open your local wallet or create a fresh one. The manager gives this device payment and message rights for this Safe only.</p>
          <button type="button" class="btn btn--primary" disabled={act.busy} onClick={open} data-testid="flat-open">Open local wallet</button>
        </Panel>
      ) : (
        <>
          <Panel title="Safe balance">
            <p class="t-h1" data-testid="flat-balance">{formatEther(wallet.balance)} ETH</p>
            <Addr value={wallet.safe} label="Safe" testid="flat-safe" />
            <Addr value={wallet.owner} label="Signing identity" testid="flat-owner" />
            <p class="t-muted t-small">Safe nonce {wallet.nonce.toString()} · Reusable device key</p>
            {!sponsored && !pending && !review && !confirming && <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={topUp} data-testid="flat-fund">Add 1 test ETH</button>}
          </Panel>
          {pending ? (
            <Panel title="Check a signed payment" testid="flat-pending">
              <p>You signed a payment of <strong>{formatEther(pending.value)} ETH</strong>. Its receipt is still unconfirmed.</p>
              <Addr label="Recipient" value={pending.to} full />
              <p>Safe nonce {pending.nonce.toString()} · Estimated refund {formatEther(pending.total)} ETH</p>
              <Addr label="Safe transaction hash" value={pending.hash} testid="flat-pending-hash" />
              <p class="t-small">Check the receipt. If the relayer has no record and the payment is still valid, the wallet will resend the same signed payment. No new signature is needed.</p>
              <button type="button" class="btn btn--primary" disabled={act.busy} onClick={send} data-testid="flat-resume">Check and retry if needed</button>
            </Panel>
          ) : confirming ? (
            <Panel title="Replace this device key?">
              <p>Your manager will replace the payment and message key for this Safe. Pending signatures from the old key will stop working. Your Safe and signing identity stay the same.</p>
              <button class="btn btn--primary" type="button" disabled={act.busy} onClick={replace} data-testid="flat-replace-confirm">Replace key</button>
              <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={() => setConfirming(false)}>Cancel</button>
            </Panel>
          ) : review ? (
            <Panel title="Review payment">
              <p>Send <strong>{formatEther(review.tx.value)} ETH</strong> on local Anvil.</p>
              <Addr value={review.tx.to} label="Recipient" full />
              {review.quote ? (
                <>
                  <p data-testid="flat-relayer">Local relayer at {review.quote.url}</p>
                  <Addr value={review.quote.receiver} label="Refund recipient" full />
                  <p data-testid="flat-fee" data-value={review.quote.total.toString()}>Estimated refund including fees {formatEther(review.quote.total)} ETH</p>
                  <p>Total estimated debit {formatEther(review.tx.value + review.quote.total)} ETH</p>
                  <p class="t-small">The Safe pays 1 wei per gas unit plus a base refund of {formatEther(review.quote.baseGas)} ETH. The final amount depends on gas used. A failed transfer can still cost the refund and use the nonce.</p>
                </>
              ) : <p class="t-small">Anvil pays for execution. No refund is charged.</p>}
              <button class="btn btn--primary" type="button" disabled={act.busy} onClick={send} data-testid="flat-send">Sign and send</button>
              <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={() => setReview(undefined)}>Back</button>
            </Panel>
          ) : (
            <>
              {receipt && <Panel title="Payment confirmed" tone="ok" testid="flat-done"><Addr label="Transaction" value={receipt} testid="flat-tx" /></Panel>}
              <form class="panel" onSubmit={preview}>
                <label class="field">Recipient<input class="input" placeholder="0x…" value={recipient} disabled={act.busy} onInput={e => setRecipient(e.currentTarget.value)} data-testid="flat-to" /></label>
                <label class="field">Amount in ETH<input class="input" inputMode="decimal" value={amount} disabled={act.busy} onInput={e => setAmount(e.currentTarget.value)} data-testid="flat-amount" /></label>
                <button class="btn btn--primary" type="submit" disabled={act.busy} data-testid="flat-review">Review payment</button>
              </form>
              <Panel title="Test a message">
                <label class="field">Message<input class="input" disabled={act.busy} value={text} onInput={e => { setText(e.currentTarget.value); setSigned(false) }} data-testid="flat-message" /></label>
                <button class="btn btn--secondary" type="button" disabled={act.busy || !text} onClick={signMessage} data-testid="flat-sign">Sign and verify</button>
                {signed && <p class="okline" data-testid="flat-verified">The Safe accepted the signature.</p>}
              </Panel>
              <Panel title="Device key">
                <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={() => { setConfirming(true); setReplaced(false) }} data-testid="flat-replace">Replace device key</button>
                {replaced && <p class="okline" data-testid="flat-replaced">The Safe now accepts your new device key.</p>}
              </Panel>
            </>
          )}
        </>
      )}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
    </Screen>
  )
}
