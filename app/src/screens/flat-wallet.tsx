import { useState } from 'preact/hooks'
import { type Hex, formatEther, getAddress, hashMessage, isAddress, parseEther } from 'viem'
import { useWallet } from '../wallet-context'
import { FlatSites } from './flat-sites'
import { SignerTest } from './signer-test'
import { flatManagerSession } from '../core/flat-manager-client'
import { enrollFlatTree } from '../lib/flat-d6'
import {
  type FlatAccount, type FlatRequest, cancelPendingFlat, connectFlat, flatMessage, flatPayment, holdFlatPayment,
  lastFlatOutcome, readFlat, readPendingFlat, replaceFlatDevice, resolveFlatPayment, resumeFlatPayment,
  retirePendingFlat, reviewFlatRequest, sendFlatRequest, sendHeldFlatPayment, setupFlat,
} from '../lib/flat-owner'
import type { FlatOutcome } from '../lib/flat-receipt'
import { type FlatQuote, quoteFlat } from '../lib/flat-relay'
import { type SafeTx, cancelTx, safeTx } from '../lib/safe'
import { Addr, ErrorLine, Panel, Progress, Screen, useAction } from '../ui'

interface Review {
  request?: FlatRequest
  tx: SafeTx
  quote?: FlatQuote
  tree?: FlatAccount['tree']
  cancel: boolean
}

const scheme = (tree?: FlatAccount['tree']) => tree ? 'D6 one-time key' : 'Reusable device key'
/** The reusable device key's type, by name. */
const reusable = (wallet: FlatAccount) => wallet.keyType === 'leanSphincs160' ? 'leanSPHINCS:160-v1' : 'leanSphincsF'

const outcomes = {
  paid: 'The payment executed. Do not send it again.',
  cancelled: 'The cancellation executed before any other transaction at this nonce.',
  failed: 'The signed call failed. The nonce was consumed and a refund may have been paid.',
  superseded: 'Another transaction used this nonce. Verify its recipient and amount before paying again.',
  retired: 'The payment nonce is still open, but every signing registration for this approval has been retired.',
}

/** Only direct development mode uses an unlocked RPC account. */
export default function FlatWallet() {
  const { env } = useWallet()
  const sponsored = !!import.meta.env.VITE_FLAT_RELAYER
  const act = useAction()
  const [wallet, setWallet] = useState<FlatAccount>()
  const [recipient, setRecipient] = useState('')
  const [amount, setAmount] = useState('')
  const [review, setReview] = useState<Review>()
  const [pending, setPending] = useState<Awaited<ReturnType<typeof readPendingFlat>>>()
  const [outcome, setOutcome] = useState<FlatOutcome>()
  const [receipt, setReceipt] = useState<{ hash: Hex; cancel: boolean }>()
  const [text, setText] = useState('')
  const [signed, setSigned] = useState(false)
  const [raw, setRaw] = useState('')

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
      const manager = flatManagerSession()
      try {
        const change = enroll ? enrollFlatTree : replaceFlatDevice
        if (pending) {
          const next = await retirePendingFlat(env, manager, local, wallet, pending.hash, step)
          setWallet(next)
          setOutcome(await resolveFlatPayment(env, local, pending.hash, step))
          setPending(undefined)
          setAmount('')
        } else setWallet(await change(env, manager, local, wallet, step))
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
      const manager = flatManagerSession()
      try {
        const saved = await readPendingFlat(env, local)
        setPending(saved)
        const account = saved?.cosigner ? await readFlat(env, local, saved.cosigner) : await setupFlat(env, manager, local, step)
        setOutcome(await lastFlatOutcome(env.db, local.chain, account.safe))
        setWallet(account)
      } finally {
        manager.end()
      }
    })
  }
  function checkChain() {
    if (!pending) return
    void act.run(async step => {
      const local = await connectFlat()
      const result = await resolveFlatPayment(env, local, pending.hash, step)
      setOutcome(result)
      setPending(undefined)
      setReview(undefined)
      setAmount('')
      if (wallet) {
        setWallet(undefined)
        setWallet(await readFlat(env, local, wallet.cosigner))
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
  function importPayment() {
    void act.run(async step => {
      step('Checking the Safe, payment and any co-signature')
      const local = await connectFlat()
      const request = await reviewFlatRequest(env, local, raw)
      setWallet(request.state)
      setReview({ request, tx: request.tx, cancel: false })
      setReceipt(undefined)
      setOutcome(undefined)
      setRaw('')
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
    if (!wallet || beforeTree || (cancel && !tree && !pending)) return
    act.setError(null)
    setReceipt(undefined)
    setOutcome(undefined)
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
          ? review?.cancel
            ? await cancelPendingFlat(env, local, pending.hash, step, review.quote, review.tree)
            : await resumeFlatPayment(env, local, step, pending.hash)
          : review?.request
            ? await sendFlatRequest(env, local, review.request, step)
            : review
              ? await flatPayment(env, local, review.tx, step, review.quote, review.tree, wallet.registration)
              : await sendHeldFlatPayment(env, local, wallet, step)
        setOutcome(undefined)
        setReceipt({ hash: result.transactionHash, cancel: pendingCancel || !!review?.cancel })
        setReview(undefined)
        setPending(undefined)
        setAmount('')
        setWallet(await readFlat(env, local, wallet.cosigner))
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
  /** A site's transaction was paid or is pending: read the Safe and its pending approval again. */
  function siteSettled() {
    void (async () => {
      const local = await connectFlat()
      const saved = await readPendingFlat(env, local)
      const account = await readFlat(env, local)
      setPending(saved)
      setOutcome(await lastFlatOutcome(env.db, local.chain, account.safe))
      setReceipt(undefined)
      setWallet(account)
    })().catch(() => {})
  }
  function signMessage() {
    void act.run(async step => {
      step('Checking the message signature with the Safe')
      await flatMessage(env, await connectFlat(), hashMessage(text), wallet)
      setSigned(true)
    })
  }

  return (
    <Screen title="Flat owner" back="/" testid="flat-wallet">
      <Panel title="Test network · Anvil" tone="warn">
        <p>Use test ETH only. Your password encrypts the keys in this browser. There is no backup.</p>
        {sponsored && <p class="t-small" data-testid="flat-sponsored">The local relayer pays for setup, tree enrollment and device replacement. A new wallet receives 1 test ETH. Review the refund before each payment.</p>}
        {!sponsored && !wallet && <p class="t-small">Start <code>npm run flat:local</code> in the app folder. Anvil pays for setup.</p>}
      </Panel>
      {wallet && !wallet.cosigner && !act.busy && !pending && !review && !confirming && (
        <FlatSites key={wallet.registration} wallet={wallet} settled={siteSettled} />
      )}
      {outcome && !review && !pending && !receipt && (
        <Panel title={'Last signed transaction · nonce ' + outcome.nonce} tone={outcome.status === 'paid' || outcome.status === 'cancelled' ? 'ok' : 'warn'} testid="flat-outcome">
          <p>{outcomes[outcome.status]}</p>
          <Addr value={outcome.hash} label="Signed Safe transaction hash" />
          {outcome.winner && outcome.winner !== outcome.hash && <Addr value={outcome.winner} label="Executed Safe transaction hash" />}
          {outcome.transaction && <Addr value={outcome.transaction} label="Transaction" />}
          {outcome.refund && <p>Refund paid · {formatEther(BigInt(outcome.refund))} ETH</p>}
        </Panel>
      )}
      {!wallet ? (
        <Panel title="One signer, one Safe">
          <p>Open your local wallet or create a fresh one. The manager gives this device payment and message rights for this Safe only.</p>
          {pending && !act.busy && <>
            <Addr value={pending.hash} label="Pending Safe transaction hash" />
            <button type="button" class="btn btn--secondary" onClick={checkChain}>Check the chain without retrying</button>
          </>}
          <button type="button" class="btn btn--primary" disabled={act.busy} onClick={open} data-testid="flat-open">Open local wallet</button>
        </Panel>
      ) : (
        <>
          <Panel title="Safe balance">
            <p class="t-h1" data-testid="flat-balance">{formatEther(wallet.balance)} ETH</p>
            <Addr value={wallet.safe} label="Safe" testid="flat-safe" />
            <Addr value={wallet.owner} label="Signing identity" testid="flat-owner" />
            <p class="t-muted t-small">Safe nonce {wallet.nonce.toString()} · <span data-testid="flat-scheme">{beforeTree ? 'Payments paused' : scheme(tree)}</span></p>
            {wallet.cosigner && <>
              <p>2 of 2 · This payment also requires an EOA co-signature.</p>
              <Addr value={wallet.cosigner} full label="Second Safe owner" testid="flat-cosigner" />
            </>}
            {!wallet.cosigner && !sponsored && !pending && !review && !confirming && <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={topUp} data-testid="flat-fund">Add 1 test ETH</button>}
          </Panel>
          {pending && !review && !confirming ? (
            <Panel title={pendingCancel ? 'Check a signed cancellation' : 'Check a signed payment'} testid="flat-pending">
              <p>{pendingCancel ? 'You signed a cancellation.' : <>You signed a payment of <strong>{formatEther(pending.value)} ETH</strong>.</>} Its receipt is still unconfirmed.</p>
              <Addr label={pendingCancel ? 'Safe' : 'Recipient'} value={pending.to} full />
              <p>Safe nonce {pending.nonce.toString()} · Estimated refund {formatEther(pending.total)} ETH</p>
              <Addr label="Safe transaction hash" value={pending.hash} testid="flat-pending-hash" />
              {pending.original && <>
                <p>The original payment of {formatEther(pending.original.value)} ETH can still win the race.</p>
                <Addr label="Original recipient" value={pending.original.to} full />
                <Addr label="Original payment hash" value={pending.original.hash} />
              </>}
              <p class="t-small">A refusal or lost response leaves the signature valid. Check which transaction used the nonce, even if the relayer has no record.</p>
              <button type="button" class="btn btn--secondary" disabled={act.busy} onClick={checkChain} data-testid="flat-check">Check the chain without retrying</button>
              <p class="t-small">A retry sends only the same signed bytes after checking the nonce and simulating again.{sponsored && ' The relayer must first report a missing transaction.'}</p>
              <button type="button" class="btn btn--primary" disabled={act.busy} onClick={send} data-testid="flat-resume">Check and retry if needed</button>
              {!wallet.cosigner && wallet.nonce === pending.nonce && <>
                {!pendingCancel && <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={() => prepare(cancelTx(wallet.safe, wallet.nonce), true)} data-testid="flat-pending-cancel">Review cancellation</button>}
                <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={() => setConfirming(true)} data-testid="flat-pending-retire">Review device retirement</button>
              </>}
            </Panel>
          ) : confirming ? (
            <Panel title="Replace this device key?">
              {pending && <p>The pending transaction can still execute before the retirement lands. The wallet checks which took effect and keeps the original signature encrypted.</p>}
              <p>Your manager will replace the payment and message key for this Safe. Pending signatures from the old key will stop working. Your Safe and signing identity stay the same.</p>
              {wallet.tree && <p>Replacement retires the whole device group, including the D6 tree. All outstanding tree signatures stop working once replacement executes. You can then enroll a fresh tree.</p>}
              <button class="btn btn--primary" type="button" disabled={act.busy} onClick={() => changeDevice(false)} data-testid="flat-replace-confirm">Replace key</button>
              <button class="btn btn--secondary" type="button" disabled={act.busy} onClick={() => setConfirming(false)}>Cancel</button>
            </Panel>
          ) : review ? (
            <Panel title={review.cancel ? 'Review cancellation' : 'Review payment'}>
              <p>Safe nonce {review.tx.nonce.toString()} · <strong data-testid="flat-review-scheme">{scheme(review.tree)}</strong></p>
              <p>Verifier · {review.tree ? 'WOTS D6' : reusable(wallet)} · {review.tree ? 'Transactions only' : 'Transactions and messages'}</p>
              <Addr label="Authorized Safe only" value={wallet.safe} />
              {review.request && <>
                <p>Imported eth_sendTransaction · Chain {review.request.chain} · {wallet.cosigner ? '2 of 2' : '1 of 1'}</p>
                <Addr value={review.request.hash} label="Safe transaction hash" testid="flat-request-hash" />
                <Addr value={wallet.registration} label="Device registration" />
                {wallet.cosigner && <Addr value={wallet.cosigner} label="Verified co-signature from" full />}
              </>}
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
              {!wallet.cosigner && !held && !beforeTree && (
                <form class="panel" onSubmit={preview}>
                  <label class="field">Recipient<input class="input" placeholder="0x…" value={recipient} disabled={act.busy} onInput={e => setRecipient(e.currentTarget.value)} data-testid="flat-to" /></label>
                  <label class="field">Amount in ETH<input class="input" inputMode="decimal" value={amount} disabled={act.busy} onInput={e => setAmount(e.currentTarget.value)} data-testid="flat-amount" /></label>
                  <button class="btn btn--primary" type="submit" disabled={act.busy} data-testid="flat-review">Review payment</button>
                </form>
              )}
              {!wallet.cosigner && <>
                <Panel title="Test a message">
                  <p class="t-small">Messages always use the reusable {reusable(wallet)} device key for this Safe only. Signing a message pays no refund.</p>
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
              </>}
            </>
          )}
        </>
      )}
      {!sponsored && !pending && !review && !confirming && !wallet?.tree && (
        <Panel title="Import a local payment request">
          <p>Paste a single eth_sendTransaction request for this Safe. Pasted requests have no verified site origin. Check the recipient and amount yourself.</p>
          <p class="t-small">Use a reusable device without a tree. A 2-of-2 Safe also requires the other owner’s signature on this exact transaction.</p>
          <label class="field">Request JSON<textarea class="input" rows={3} value={raw} disabled={act.busy}
            onInput={e => setRaw(e.currentTarget.value)} data-testid="flat-request" /></label>
          <button class="btn btn--secondary" type="button" disabled={act.busy || !raw} onClick={importPayment} data-testid="flat-import">Review imported payment</button>
        </Panel>
      )}
      <SignerTest />
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
    </Screen>
  )
}
