import { useState } from 'preact/hooks'
import { type Hex, formatEther, getAddress, hashMessage, isAddress, parseEther } from 'viem'
import { useApp } from '../app'
import { memberSession } from '../core/client'
import { enrollFlatTree } from '../lib/flat-d6'
import {
  type FlatAccount, connectFlat, flatMessage, flatPayment, holdFlatPayment, readFlat, readPendingFlat,
  replaceFlatDevice, resumeFlatPayment, sendHeldFlatPayment, setupFlat,
} from '../lib/flat-owner'
import { type FlatQuote, quoteFlat } from '../lib/flat-relay'
import { type SafeTx, cancelTx, safeTx } from '../lib/safe'
import { Addr, ErrorLine, Panel, Progress, Screen, useAction } from '../ui'

interface Review {
  tx: SafeTx
  quote?: FlatQuote
  tree?: FlatAccount['tree']
  cancel: boolean
}

const scheme = (tree?: FlatAccount['tree']) => tree ? 'D6 one-time key' : 'Reusable device key'

/** Only direct development mode uses an unlocked RPC account. */
export default function FlatWallet() {
  const { env } = useApp()
  const sponsored = !!import.meta.env.VITE_FLAT_RELAYER
  const act = useAction()
  const [wallet, setWallet] = useState<FlatAccount>()
  const [recipient, setRecipient] = useState('')
  const [amount, setAmount] = useState('')
  const [review, setReview] = useState<Review>()
  const [pending, setPending] = useState<Awaited<ReturnType<typeof readPendingFlat>>>()
  const [receipt, setReceipt] = useState<{ hash: Hex; cancel: boolean }>()
  const [text, setText] = useState('')
  const [signed, setSigned] = useState(false)

  const [confirming, setConfirming] = useState(false)
  const [replaced, setReplaced] = useState(false)

  const beforeTree = !!wallet?.tree && wallet.nonce < BigInt(wallet.tree.start)
  const tree = wallet?.tree && !beforeTree && wallet.nonce < BigInt(wallet.tree.start) + 2n
    ? wallet.tree : undefined
  const held = wallet?.held
  const pendingCancel = pending?.value === 0n && pending.to === wallet?.safe

  function changeDevice(enroll: boolean) {
    if (!wallet) return
    void act.run(async step => {
      const local = await connectFlat()
      const manager = memberSession()
      try {
        const change = enroll ? enrollFlatTree : replaceFlatDevice
        setWallet(await change(env, manager, local, wallet, step))
        setReceipt(undefined)
        setReplaced(!enroll)
        if (!enroll) setSigned(false)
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
    prepare(safeTx({ to: getAddress(recipient), nonce: wallet.nonce, value }), false)
  }
  function prepare(tx: SafeTx, cancel: boolean) {
    if (!wallet || beforeTree || (cancel && !tree)) return
    act.setError(null)
    setReceipt(undefined)
    // Keep the reviewed tree with this transaction, including during a quote.
    const payment = { tx, cancel, tree }
    if (!sponsored) return setReview(payment)
    void act.run(async step => {
      step('Checking the local relayer’s quote')
      const local = await connectFlat()
      const quote = await quoteFlat(local.chain, wallet, tx)
      setReview({ ...payment, quote })
    })
  }
  function hold() {
    if (!review?.tree || review.cancel) return
    const reviewedTree = review.tree
    void act.run(async step => {
      const local = await connectFlat()
      await holdFlatPayment(env, local, review.tx, step, review.quote, reviewedTree)
      setWallet(await readFlat(env, local))
      setReview(undefined)
    })
  }
  function send() {
    if (!wallet || (!review && !pending && !held)) return
    void act.run(async step => {
      const local = await connectFlat()
      try {
        const result = pending
          ? await resumeFlatPayment(env, local, step)
          : review
            ? await flatPayment(env, local, review.tx, step, review.quote, review.tree)
            : await sendHeldFlatPayment(env, local, wallet, step)
        setReceipt({ hash: result.transactionHash, cancel: pending ? pendingCancel : !!review?.cancel })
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
        <p>Use disposable test funds. Your password encrypts the keys in this browser. There is no backup.</p>
        {sponsored && <p class="t-small" data-testid="flat-sponsored">The local relayer pays for setup, tree enrollment and device replacement. A new wallet receives 1 test ETH. Review the refund before each payment.</p>}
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
            <p class="t-muted t-small">Safe nonce {wallet.nonce.toString()} · <span data-testid="flat-scheme">{beforeTree ? 'Payments paused' : scheme(tree)}</span></p>
            {!sponsored && !pending && !review && !confirming && <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={topUp} data-testid="flat-fund">Add 1 test ETH</button>}
          </Panel>
          {pending ? (
            <Panel title={pendingCancel ? 'Check a signed cancellation' : 'Check a signed payment'} testid="flat-pending">
              <p>{pendingCancel ? 'You signed a cancellation.' : <>You signed a payment of <strong>{formatEther(pending.value)} ETH</strong>.</>} Its receipt is still unconfirmed.</p>
              <Addr label={pendingCancel ? 'Safe' : 'Recipient'} value={pending.to} full />
              <p>Safe nonce {pending.nonce.toString()} · Estimated refund {formatEther(pending.total)} ETH</p>
              <Addr label="Safe transaction hash" value={pending.hash} testid="flat-pending-hash" />
              <p class="t-small">Check the receipt. If the relayer has no record and the transaction is still valid, the wallet will resend the same signed transaction. No new signature is needed.</p>
              <button type="button" class="btn btn--primary" disabled={act.busy} onClick={send} data-testid="flat-resume">Check and retry if needed</button>
            </Panel>
          ) : confirming ? (
            <Panel title="Replace this device key?">
              <p>Your manager will replace the payment and message key for this Safe. Pending signatures from the old key will stop working. Your Safe and signing identity stay the same.</p>
              {wallet.tree && <p>Replacement retires the whole device group, including the D6 tree. All outstanding tree signatures stop working once replacement executes. You can then enroll a fresh tree.</p>}
              <button class="btn btn--primary" type="button" disabled={act.busy} onClick={() => changeDevice(false)} data-testid="flat-replace-confirm">Replace key</button>
              <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={() => setConfirming(false)}>Cancel</button>
            </Panel>
          ) : review ? (
            <Panel title={review.cancel ? 'Review cancellation' : 'Review payment'}>
              <p>Safe nonce {review.tx.nonce.toString()} · <strong data-testid="flat-review-scheme">{scheme(review.tree)}</strong></p>
              {review.cancel ? (
                <>
                  <p>Send 0 ETH from the Safe to itself to use this nonce.</p>
                  <p><strong>Cancellation only works if it executes first.</strong> It cannot reverse an executed payment.</p>
                </>
              ) : (
                <>
                  <p>Send <strong>{formatEther(review.tx.value)} ETH</strong> on local Anvil.</p>
                  {review.tree && <p class="t-small">Signing reserves this nonce’s payment key for these exact details, including any refund. This applies even if you sign without sending.</p>}
                </>
              )}
              <Addr value={review.tx.to} label={review.cancel ? 'Safe' : 'Recipient'} full />
              {review.quote ? (
                <>
                  <p data-testid="flat-relayer">Local relayer at {review.quote.url}</p>
                  <Addr value={review.quote.receiver} label="Refund recipient" full />
                  <p data-testid="flat-fee" data-value={review.quote.total.toString()}>Estimated refund including fees {formatEther(review.quote.total)} ETH</p>
                  {review.tree && <p class="t-small">The local relayer estimates D6 fees using the reusable device key’s gas cost.</p>}
                  <p>Total estimated debit {formatEther(review.tx.value + review.quote.total)} ETH</p>
                  <p class="t-small">The Safe pays 1 wei per gas unit plus a base refund of {formatEther(review.quote.baseGas)} ETH. The final amount depends on gas used. A failed transfer can still cost the refund and use the nonce.</p>
                </>
              ) : <p class="t-small">Anvil pays for execution. No refund is charged.</p>}
              <button class="btn btn--primary" type="button" disabled={act.busy} onClick={send} data-testid="flat-send">{review.cancel ? 'Sign and send cancellation' : 'Sign and send'}</button>
              {review.tree && !review.cancel && <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={hold} data-testid="flat-hold">Sign without sending</button>}
              <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={() => setReview(undefined)}>Back</button>
            </Panel>
          ) : (
            <>
              {receipt && <Panel title={receipt.cancel ? 'Cancellation confirmed' : 'Payment confirmed'} tone="ok" testid="flat-done"><Addr label="Transaction" value={receipt.hash} testid="flat-tx" /></Panel>}
              {held && (
                <Panel title="Signed without sending" tone="warn" testid="flat-held">
                  <p>You signed <strong>{formatEther(held.value)} ETH</strong> at Safe nonce {wallet.nonce.toString()}. This D6 payment key is spent. Send the original signature or review a cancellation using the reserved key.</p>
                  <Addr label="Recipient" value={held.to} full testid="flat-held-to" />
                  <Addr label="Safe transaction hash" value={held.hash} testid="flat-held-hash" />
                  {held.total > 0n ? (
                    <>
                      <Addr label="Refund recipient" value={held.receiver} full testid="flat-held-receiver" />
                      <p data-testid="flat-held-fee" data-value={held.total.toString()}>Estimated refund including fees {formatEther(held.total)} ETH</p>
                      <p>Total estimated debit {formatEther(held.value + held.total)} ETH</p>
                      <p class="t-small">The local relayer estimates D6 fees using the reusable device key’s gas cost. The final refund depends on gas used.</p>
                    </>
                  ) : <p class="t-small" data-testid="flat-held-fee" data-value="0">Anvil pays for execution. No refund is charged.</p>}
                  <button type="button" class="btn btn--primary" disabled={act.busy} onClick={send} data-testid="flat-send-held">Send signed payment</button>
                </Panel>
              )}
              {tree && (
                <Panel title="D6 one-time keys">
                  <p data-testid="flat-tree" data-value={tree.material}>This tree covers Safe nonces {tree.start} and {tree.start + 1}. Each has a payment key and a separate cancellation key.</p>
                  <p class="t-small">Keep this tree on one device. Never copy or restore it. A cancellation must execute before the payment.</p>
                  <button type="button" class="btn btn--secondary" disabled={act.busy} onClick={() => prepare(cancelTx(wallet.safe, wallet.nonce), true)} data-testid="flat-cancel">Review cancellation</button>
                </Panel>
              )}
              {beforeTree && (
                <Panel title="Check the Safe nonce" tone="warn">
                  <p>The reported nonce is earlier than the first nonce of this tree. Check your local chain and reopen the wallet before signing a payment.</p>
                </Panel>
              )}
              {wallet.tree && !tree && !beforeTree && (
                <Panel title="D6 tree used up" testid="flat-tree-expired">
                  <p>Payments now use the reusable device key. Replace the device key to enroll a fresh tree.</p>
                </Panel>
              )}
              {!held && !beforeTree && (
                <form class="panel" onSubmit={preview}>
                  <label class="field">Recipient<input class="input" placeholder="0x…" value={recipient} disabled={act.busy} onInput={e => setRecipient(e.currentTarget.value)} data-testid="flat-to" /></label>
                  <label class="field">Amount in ETH<input class="input" inputMode="decimal" value={amount} disabled={act.busy} onInput={e => setAmount(e.currentTarget.value)} data-testid="flat-amount" /></label>
                  <button class="btn btn--primary" type="submit" disabled={act.busy} data-testid="flat-review">Review payment</button>
                </form>
              )}
              <Panel title="Test a message">
                <p class="t-small">Messages always use the reusable device key.</p>
                <label class="field">Message<input class="input" disabled={act.busy} value={text} onInput={e => { setText(e.currentTarget.value); setSigned(false) }} data-testid="flat-message" /></label>
                <button class="btn btn--secondary" type="button" disabled={act.busy || !text} onClick={signMessage} data-testid="flat-sign">Sign and verify</button>
                {signed && <p class="okline" data-testid="flat-verified">The Safe accepted the signature.</p>}
              </Panel>
              {!wallet.tree && (
                <Panel title="Enroll D6 one-time keys">
                  <p>Use a WOTS tree for the next two Safe nonces. Each nonce gets one payment key and one reserved cancellation key.</p>
                  <p><strong>Use one device only. Never copy or restore the tree.</strong> Restoring old signing records can cause one-time key reuse.</p>
                  <button type="button" class="btn btn--secondary" disabled={act.busy} onClick={() => changeDevice(true)} data-testid="flat-enroll-tree">Enroll D6 tree</button>
                </Panel>
              )}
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
