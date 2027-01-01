import { useEffect, useRef, useState } from 'preact/hooks'
import { type Address, isAddress, zeroAddress } from 'viem'
import { useWallet } from '../wallet-context'
import { exactUnits, feeCeiling } from '../lib/amounts'
import { short } from '../lib/chain'
import type { FlatIntent } from '../lib/flat-intent'
import { flatNetworkName } from '../lib/flat-networks'
import {
  type FlatAccount, cancelPendingFlat, checkPhoneVote, connectFlat, flatPayment, readFlat, readPendingFlat, requireNoPayment,
  requireReviewedAccount, resolveFlatPayment, resumeFlatPayment, signOwnCancel,
} from '../lib/flat-owner'
import { type FlatOutcome, FlatWaitingError } from '../lib/flat-receipt'
import { type FlatQuote, quoteFlat, withFlatRefund } from '../lib/flat-relay'
import { OWN_TEXTS, relayerConfigured } from '../lib/own-send'
import { cancelTx, decode, safeTx } from '../lib/safe'
import { PHONE_CLOSED, PhoneCancelled } from '../lib/signer-exchange'
import { type FlatToken, flatTokenBalances } from '../lib/flat-tokens'
import { type TransferReview, reviewTransfer } from '../lib/flat-transfer'
import type { Env } from '../lib/flows'
import { recordRecipient } from '../lib/recipient-book'
import { submit } from '../lib/submit-strip'
import { Addr, Amount, ErrorLine, HoldButton, Panel, Progress, Screen, ScreenFoot, useAction } from '../ui'
import { CallLine } from './flat-site-review'
import { OwnSend, OwnSentHash } from './own-send'
import { useSubmitStrip } from './submit-strip'
import { TransferAmount, TransferRecipient, TransferSummary } from './transfer-fields'

export type PendingTransfer = NonNullable<Awaited<ReturnType<typeof readPendingFlat>>>

/** `back`: the pending screen's way back, where it has one (screens/wallet-shell.tsx). A site's
 * request opens over it from its screen bar, as over every screen (screens/flat-sites.tsx). */
type Props = { wallet: FlatAccount; chain: number; pending?: PendingTransfer; reopen(): void; reload(): void; back?: string }

const eth = (value: bigint) => exactUnits(value, 18) + ' ETH'
const units = (value: bigint, token?: Pick<FlatToken, 'symbol' | 'decimals'>) =>
  token ? `${exactUnits(value, token.decimals)} ${token.symbol}` : eth(value)
/** A fee, or the most one can be: rounded up to a few digits (lib/amounts.ts, feeUnits), exact in
 * its title. A total at most is the amount and the fee as shown (feeCeiling), so the figures add up. */
const Fee = ({ value }: { value: bigint }) => <Amount value={value} decimals={18} unit="ETH" round="fee" />

/** How often a payment that waits is checked again by itself, here and in the shell
 * (screens/wallet-shell.tsx), while its block isn't final. */
export const RECHECK_MS = 20_000
/** The checks by itself that may fail in a row, each wait twice the last: with these, about 20
 * minutes. Then the wallet stops, and Check receipt is the way on. */
export const RECHECK_FAILURES = 6

/** Whether a payment that waits may be settled on chain: its transaction was seen in a block, or
 * the Safe's nonce, as read, moved past it. Then it is checked by itself. */
export const maySettle = (wallet: Pick<FlatAccount, 'nonce'>, pending: PendingTransfer) => !!pending.included || wallet.nonce > pending.nonce

/** The signed payments that wait, the earlier nonce first, each with the other one as its `other`:
 * at most two (lib/flat-owner.ts, savedPayments). */
export function waitingPayments(pending: PendingTransfer | undefined): PendingTransfer[] {
  if (!pending) return []
  const { other, ...own } = pending
  return other ? [pending, { ...other, other: own }].sort((a, b) => Number(a.nonce - b.nonce)) : [pending]
}

/** What a check can change of a payment that waits and the one beside it, short of an outcome:
 * which are saved, and whether each is in a block. */
export const standing = (p: PendingTransfer) => [p, p.other].map(x => x && `${x.hash}:${!!x.included}`).join()

/** What a check did: `recorded`, the payment's outcome is; `changed`, the payment or the one beside
 * it isn't as it was read, so the wallet is to be read again. */
export type Checked = 'recorded' | 'changed'

/** Checks the payment that waits (`pending`) as Check receipt does, without its steps: read-only on
 * the network, never a resend or a signature. `recorded` once its outcome is, here or in another
 * window, a paid transfer's recipient learnt as Send learns it; `changed` where a block came or
 * went, or the other payment's outcome was recorded; false while its block isn't final. A check
 * that fails throws. */
export async function checkWaiting(env: Env, w: { chain: number; account: FlatAccount }, pending: PendingTransfer): Promise<Checked | false> {
  const local = await connectFlat()
  let result: FlatOutcome
  try {
    result = await resolveFlatPayment(env, local, pending.hash)
  } catch (e) {
    const now = await readPendingFlat(env, local, pending.hash).catch(() => pending)
    if (!now) return 'recorded'
    if (standing(now) !== standing(pending)) return 'changed'
    if (e instanceof FlatWaitingError) return false
    throw e
  }
  const { intent } = pending
  if (result.status === 'paid' && !pending.original && (intent.kind === 'eth' || intent.kind === 'erc20'))
    await recordRecipient(env.db, w.chain, w.account.safe, sent(intent, pending.to, pending.value).to).catch(() => {})
  return 'recorded'
}

/** Runs `check` after `first` ms and then every RECHECK_MS until it isn't false (`done`). After a
 * failure the wait doubles; after RECHECK_FAILURES in a row it stops, with the last error
 * (`stopped`). Returns the way to end it. */
export function keepChecking<T>(check: () => Promise<T | false>, first: number, done: (r: T) => void, stopped?: (e: unknown) => void) {
  let live = true
  let failed = 0
  let timer: ReturnType<typeof setTimeout> | undefined
  const run = () => void check().then(
    settled => {
      failed = 0
      if (live) settled === false ? next(RECHECK_MS) : done(settled)
    },
    e => {
      if (!live) return
      if (++failed < RECHECK_FAILURES) next(RECHECK_MS * 2 ** failed)
      else stopped?.(e)
    },
  )
  const next = (ms: number) => { timer = setTimeout(run, ms) }
  if (first) next(first)
  else run()
  return () => {
    live = false
    clearTimeout(timer)
  }
}

/** Checks each signed payment of `pending` that may settle by itself (keepChecking): one timer for
 * the earlier one and one for the later, each with its own waits and its own stop, begun again once
 * the wallet as read shows that one of the two changed. `w`, the wallet read; none, no checks. */
export function useWaitingChecks(env: Env, w: { chain: number; account: FlatAccount } | undefined, pending: PendingTransfer | undefined, first: number,
  done: (p: PendingTransfer, how: Checked) => void, stopped?: (p: PendingTransfer, e: unknown) => void) {
  const all = waitingPayments(pending)
  const start = (p: PendingTransfer | undefined) => {
    const on = !!w && !!p && maySettle(w.account, p)
    useEffect(() => {
      if (!on) return
      return keepChecking(() => checkWaiting(env, w, p), first, how => done(p, how), e => stopped?.(p, e))
    }, [env, on, p && standing(p)])
  }
  start(all[0])
  start(all[1])
}

/** The review's step while it checks a payment. */
export const CHECKING = 'Checking the recipient, available balance and fee'

/** The pending screen's one sentence for a transaction on chain whose block isn't final yet: what
 * it did, as the wallet will record it (`status`, missing in older records), and the wait. `kind`:
 * what the approval shown does. */
export function includedText(kind: FlatIntent['kind'], included: NonNullable<PendingTransfer['included']>) {
  const at = `in block ${included.block}`
  const did = included.status === 'paid' ? `${kind === 'call' ? 'Executed' : 'Paid'} ${at}`
    : included.status === 'cancelled' ? `Cancelled ${at}`
    : included.status === 'failed' ? `Failed ${at}, and its nonce is used`
    : included.status === 'superseded' ? `Another transaction used this nonce ${at}`
    : `A transaction used this nonce ${at}`
  return `${did}. Waiting for the network to confirm it, usually within 15 minutes.`
}

/** The second signed payment, on the pending screen of the first or the next: in a block, as
 * includedText; else the later one, once a reorganization took the earlier one's block away. */
export function otherText(other: NonNullable<PendingTransfer['other']>) {
  const { intent } = other.original ?? other
  return other.included ? `Safe nonce ${other.nonce}: ${includedText(intent.kind, other.included)}`
    : `Your payment at Safe nonce ${other.nonce} stays signed. It can execute only after this one.`
}

/** What a transfer sends, as its summary shows it: ETH, or a listed token to its recipient. */
function sent(intent: FlatIntent, to: Address, value: bigint) {
  return intent.kind === 'erc20'
    ? { amount: intent.amount, decimals: intent.token.decimals, unit: intent.token.symbol, to: intent.to, token: intent.token.address }
    : { amount: value, decimals: 18, unit: 'ETH', to }
}

/** `own`: signed for the person's own account to send (lib/flat-owner.ts, signOwnPayment), so the
 * wallet pays no fee. */
function Terms({ wallet, chain, nonce, value, total, receiver, token, own }: Pick<Props, 'wallet' | 'chain'> & {
  nonce: bigint; value: bigint; total: bigint; receiver?: Address; token?: boolean; own?: boolean
}) {
  return (
    <>
      <p data-testid="send-network">{flatNetworkName(chain)} · Safe nonce {String(nonce)}</p>
      <Addr label="From" value={wallet.safe} full iconCopy />
      {own
        ? <p data-testid="relayer-cost" data-own="true">{OWN_FEE}</p>
        : <p data-testid="relayer-cost">Maximum fee <Fee value={total} />.{!token && <> Total at most <Amount value={value + feeCeiling(total, 18)} decimals={18} unit="ETH" round="exact" />.</>}</p>}
      {receiver && receiver !== zeroAddress && <Addr label="Fee recipient" value={receiver} full iconCopy />}
    </>
  )
}

/** The fee line of a transaction signed for the own account. */
export const OWN_FEE = 'Your wallet pays no fee for it. The account that sends it pays the network fee.'

/** What a pending approval does: a payment as its summary, or a site's call (#271). */
function PendingSummary({ chain, safe, intent, to, value }: { chain: number; safe: Address; intent: FlatIntent; to: Address; value: bigint }) {
  if (intent.kind !== 'call') return <TransferSummary {...sent(intent, to, value)} />
  return (
    <div data-testid="pending-call">
      <Addr label="Calls" value={intent.to} full testid="pending-call-to" iconCopy />
      <CallLine chain={chain} d={decode(safeTx({ to: intent.to, value: intent.value, data: intent.data, nonce: intent.nonce }), safe).decoded} />
      <p>Sends {eth(intent.value)} with the call · {(intent.data.length - 2) / 2} bytes of call data</p>
      <details class="disclosure">
        <summary class="disclosure__summary"><span>Call data</span></summary>
        <div class="disclosure__body"><code class="t-small">{intent.data}</code></div>
      </details>
    </div>
  )
}

/** The one-time key that signs at `nonce`, if the wallet's tree covers it (flat-transfer.ts). */
const treeAt = (wallet: FlatAccount, nonce: bigint) =>
  wallet.tree && nonce >= BigInt(wallet.tree.start) && nonce < BigInt(wallet.tree.start + 2) ? wallet.tree : undefined

/** A signed transfer takes precedence over any new payment. Its writes are resubmission of the
 * original bytes, or a cancellation at its nonce, each after another explicit review. */
export function WalletSend(props: Props) {
  const { wallet, pending, chain, reopen, reload } = props
  const { env } = useWallet()
  const act = useAction()
  const [to, setTo] = useState('')
  const [amount, setAmount] = useState('')
  const [review, setReview] = useState<TransferReview>()
  // `own`: a cancellation for the person's own account to send, with no quote
  const [cancel, setCancel] = useState<{ wallet: FlatAccount; quote?: FlatQuote; tree?: FlatAccount['tree']; own?: true }>()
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

  // While a payment may be settled on chain, the screen checks it by itself, as Home does (the
  // shell's checks pause here, screens/wallet-shell.tsx): the same read-only check as Check
  // receipt. It never resends or signs. The payment shown leads Home once its outcome is recorded;
  // the other one, or a block that came or went, only has the wallet read again. Once a check
  // stops, the foot shows why, by the nonce where two payments are saved.
  useWaitingChecks(env, { chain, account: wallet }, pending, RECHECK_MS,
    (p, how) => (how === 'recorded' && p.hash === pending?.hash ? reopen() : reload()),
    (p, e) => act.setError((p.other ? `Safe nonce ${p.nonce}: ` : '') + short(e)))
  // a cancellation's review is of the payment shown
  useEffect(() => setCancel(undefined), [pending?.hash])

  // The cancellation to review comes into view, with the focus, under the screen bar.
  const reviewAt = useRef<HTMLDivElement>(null)
  useEffect(() => {
    if (!cancel) return
    reviewAt.current?.focus({ preventScroll: true })
    // smoothly, or at once with reduced motion (design/base.css)
    reviewAt.current?.scrollIntoView({ block: 'start' })
  }, [cancel])
  // While the pending screen's foot is pinned, what takes focus scrolls into view above it.
  const footAt = useRef<HTMLDivElement>(null)
  useEffect(() => {
    const foot = footAt.current?.parentElement
    if (!foot || typeof ResizeObserver === 'undefined') return
    const page = document.documentElement.style
    const watch = new ResizeObserver(() => { page.scrollPaddingBottom = `${foot.offsetHeight}px` })
    watch.observe(foot)
    return () => {
      watch.disconnect()
      page.scrollPaddingBottom = ''
    }
  }, [!!pending])
  // while the submitting strip's transaction or cancellation is delivered, nothing here writes:
  // a resend, a check or a cancellation would wait for it (lib/submit-strip.ts)
  const delivering = !!useSubmitStrip()?.delivering

  function preview(e: Event) {
    e.preventDefault()
    if (act.busy || pending || review) return
    void act.run(async step => {
      step(CHECKING)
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
        // a read that fails (locked) leaves the payment's own error
        if (await readPendingFlat(env, local).catch(() => undefined)) return reopen()
        throw e
      }
      await paid(sent(review.intent, review.tx.to, review.tx.value).to)
    })
  }
  // A call's target is not a recipient the address book learns.
  const payee = (intent: FlatIntent, to: Address, value: bigint) =>
    intent.kind === 'eth' || intent.kind === 'erc20' ? paid(sent(intent, to, value).to) : reopen()
  /** `resubmit`: send the same signed bytes again (held by the member only); else read the receipt. */
  function check(resubmit: boolean) {
    if (!pending || act.busy) return
    void act.run(async step => {
      const local = await connectFlat()
      if (resubmit) {
        await resumeFlatPayment(env, local, step, pending.hash)
        return pending.original ? reopen() : payee(pending.intent, pending.to, pending.value)
      }
      const result = await resolveFlatPayment(env, local, pending.hash, step).catch(async e => {
        // Found in a block that isn't final yet, where no block was known (the person's own account
        // sent it, say): read again, the screen then names the block and checks by itself.
        if (!(e instanceof FlatWaitingError)) throw e
        const now = await readPendingFlat(env, local, pending.hash).catch(() => undefined)
        if (!now || standing(now) === standing(pending)) throw e
      })
      if (!result) return reload()
      if (result.status === 'paid' && !pending.original) return payee(pending.intent, pending.to, pending.value)
      reopen()
    })
  }
  /** `own`: a cancellation for the person's own account to send, which asks no relayer. */
  function reviewCancel(own = false) {
    if (!pending || act.busy) return
    void act.run(async step => {
      step(own ? 'Checking the Safe for a cancellation' : 'Checking the Safe and the fee for a cancellation')
      const local = await connectFlat()
      const current = await readFlat(env, local)
      requireReviewedAccount(wallet, current)
      if (current.nonce < pending.nonce) throw new Error('The chain moved backwards. The transaction is still pending.')
      if (current.nonce !== pending.nonce) throw new Error('The nonce is used already. Check the receipt.')
      const tx = cancelTx(current.safe, pending.nonce)
      const quote = own ? undefined : await quoteFlat(local.chain, current, tx)
      await checkPhoneVote(env.db, local.chain, current, quote ? withFlatRefund(tx, quote) : tx)
      setCancel({ wallet: current, quote, tree: treeAt(current, pending.nonce), ...(own ? { own: true as const } : {}) })
    })
  }
  function sendCancel() {
    if (!pending || cancel?.wallet.nonce !== pending.nonce || act.busy) return
    void act.run(async step => {
      const local = await connectFlat()
      if (cancel.own) {
        // Signed and saved, it waits like the payment it cancels: nothing delivers it, so no strip.
        try {
          await signOwnCancel(env, local, pending.hash, step, cancel.tree)
        } catch (e) {
          if (e instanceof PhoneCancelled) throw e
          const now = await readPendingFlat(env, local, pending.hash).catch(() => undefined)
          setCancel(undefined)
          if (now && now.hash !== pending.hash) return reopen()
          throw e
        }
        setCancel(undefined)
        return reopen()
      }
      // Once the signed cancellation is saved in this browser, its review closes and the wallet
      // goes back to Home (reopen), the strip saying it goes out while its delivery goes on
      // (lib/submit-strip.ts).
      const out = submit('cancelling', chain, wallet.safe, s => cancelPendingFlat(env, local, pending.hash, s, cancel.quote, cancel.tree), step)
      try {
        await out.saved
      } catch (e) {
        // The phone's request was closed: the same review can ask again.
        if (e instanceof PhoneCancelled) throw e
        // A signed cancellation that is pending now shows as such.
        const now = await readPendingFlat(env, local, pending.hash).catch(() => undefined)
        setCancel(undefined)
        if (now && now.hash !== pending.hash) return reopen()
        throw e
      }
      setCancel(undefined)
      reopen()
    })
  }
  const status = <>
    <Progress step={act.step} started={act.started} />
    <ErrorLine error={act.error} />
  </>
  if (pending) {
    const cancelling = pending.intent.kind === 'cancel'
    // A pending cancellation keeps the payment it cancels: that one can still win the nonce.
    const shown = cancelling && pending.original ? pending.original : pending
    const open = wallet.nonce === pending.nonce
    const reviewing = open && !cancelling && cancel?.wallet.nonce === pending.nonce && cancel
    // the relayer decides whether it sends again: one it saw in a block, it does not (flat-owner.ts)
    const relayed = !!pending.receiver && pending.receiver !== zeroAddress
    // where this build has a relayer, a transaction that names none was signed for the person's own
    // account to send (lib/flat-owner.ts, signOwnPayment): nothing here sends it, and any waiting
    // one can go out the same way (screens/own-send.tsx)
    const sponsored = relayerConfigured()
    const ownSigned = sponsored && !relayed
    // what a resend submits again, as the release's hold said it
    const resent = cancelling ? 'cancellation' : pending.intent.kind === 'call' ? 'transaction' : 'payment'
    // signed for the own account and its nonce still open: it waits for the person, and the head says so
    const waitsForOwn = ownSigned && open && !cancelling
    // signed for a relayer that this build doesn't name: no resend and no relayer's cancellation from
    // here, and the fold is the way
    const elsewhere = sponsored && !!pending.elsewhere && open
    // its nonce is used and no block is known for it: the wallet looks for the transaction that
    // used it, which can take many checks where the person's own account sent it long ago. The
    // person can name that transaction (screens/own-send.tsx, OwnSentHash).
    const lookedFor = sponsored && wallet.nonce > pending.nonce && !pending.included
    return (
      <Screen title="Pending transfer" back={props.back} testid="send-pending">
        <Panel title={cancelling ? 'Cancellation signed' : waitsForOwn ? OWN_TEXTS.waitsTitle : 'Already signed'} testid="pending-panel" >
          {pending.included
            ? <p data-testid="pending-included" data-kind={pending.intent.kind} data-status={pending.included.status}>{includedText(shown.intent.kind, pending.included)}</p>
            : <p data-testid="pending-kind" data-kind={pending.intent.kind}>{cancelling
              ? 'You signed a cancellation of this transaction. Either can still execute at this nonce, not both. Check the receipt before paying again.'
              : waitsForOwn ? OWN_TEXTS.waits(resent)
              : `This ${pending.intent.kind === 'call' ? 'transaction' : 'payment'} may still execute. Check its receipt before sending again.`}</p>}
          {pending.other && <p class="t-small" data-testid="pending-other" data-nonce={String(pending.other.nonce)}>{otherText(pending.other)}</p>}
          <PendingSummary chain={chain} safe={wallet.safe} intent={shown.intent} to={shown.to} value={shown.value} />
          <Terms {...props} nonce={pending.nonce} value={cancelling ? 0n : pending.value} total={pending.total} receiver={pending.receiver} token={pending.intent.kind === 'erc20'} own={ownSigned} />
          <Addr value={pending.hash} label={cancelling ? 'Cancellation hash' : 'Safe transaction hash'} testid="pending-hash" iconCopy />
          {pending.original && <Addr value={pending.original.hash} label="Original Safe transaction hash" testid="pending-original-hash" iconCopy />}
          {elsewhere && !reviewing && <p class="note note--pending" data-testid="pending-elsewhere">{OWN_TEXTS.elsewhere(resent, !cancelling)}</p>}
          {open && !reviewing && !ownSigned && !elsewhere && <p class="t-small t-muted" data-testid="pending-resend-note">Holding resend {relayed ? 'asks the relayer to send' : 'submits'} the same signed {resent} again without a new signature.</p>}
          {open && !reviewing && sponsored && (
            <OwnSend key={pending.hash} env={env} pending={pending} what={resent} open={ownSigned || elsewhere} disabled={act.busy || delivering}
              onCancel={!cancelling ? () => reviewCancel(true) : undefined} onFound={() => check(false)} />
          )}
          {lookedFor && <OwnSentHash key={pending.hash} env={env} hash={pending.hash} used={pending.nonce} disabled={act.busy || delivering} onFound={() => check(false)} />}
        </Panel>
        {reviewing && (
          <div ref={reviewAt} tabIndex={-1} role="group" aria-label="Cancel at this nonce">
            <Panel title="Cancel at this nonce" tone="warn" testid="cancel-review">
              <p>Send 0 ETH from the Safe to itself at Safe nonce {String(pending.nonce)}. It works only if it executes before the signed transaction above. It cannot undo one that executed.</p>
              {pending.other && pending.other.nonce > pending.nonce && (
                <p data-testid="cancel-later">It does not cancel your {pending.other.intent.kind === 'call' ? 'transaction' : 'payment'} at Safe nonce {String(pending.other.nonce)}: that one stays signed and can still execute after the cancellation.</p>
              )}
              <p data-testid="cancel-fee">{reviewing.quote ? <>Maximum fee <Fee value={reviewing.quote.total} />.</> : reviewing.own ? OWN_TEXTS.cancelOwn : 'Anvil pays for execution. No fee is charged.'}</p>
              {reviewing.quote && <Addr label="Fee recipient" value={reviewing.quote.receiver} full iconCopy />}
              <p class="t-small">{reviewing.tree ? 'The cancellation uses this nonce’s reserved D6 cancellation key.' : reviewing.wallet.holder ? 'The cancellation uses the payment key on your phone.' : 'The cancellation uses the reusable device key.'}</p>
              <button type="button" class="btn btn--secondary" disabled={act.busy} onClick={() => setCancel(undefined)}>Keep the transaction</button>
            </Panel>
          </div>
        )}
        {/* what a button did shows above the buttons, in view wherever the details are scrolled. One
            hold at a time: while a cancellation is reviewed its hold is here, and the resend is not.
            A hold begun on one payment ends where the wallet, read again, shows another. */}
        <ScreenFoot testid="pending-foot">
          {status}
          <div ref={footAt} class="screen-foot--pending">
            {reviewing
              ? <HoldButton key={`cancel:${pending.hash}`} label="Hold to sign the cancellation" disabled={act.busy || delivering} testid="hold-cancel" onDone={sendCancel} />
              : open && !ownSigned && !elsewhere && <HoldButton key={`resend:${pending.hash}`} label="Hold to resend" disabled={act.busy || delivering} testid="retry-payment" onDone={() => check(true)} />}
            <button class="btn btn--secondary" type="button" disabled={act.busy || delivering} data-testid="check-receipt" onClick={() => check(false)}>Check receipt</button>
            {open && !cancelling && !reviewing && !elsewhere && (
              <button class="btn btn--secondary" type="button" disabled={act.busy || delivering} data-testid="review-cancel" onClick={() => reviewCancel()}>Cancel tx</button>
            )}
          </div>
        </ScreenFoot>
      </Screen>
    )
  }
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
          <p class="t-small">{flatNetworkName(chain)} · Test funds only</p>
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
          <p class="t-small">{review.tree ? 'This payment uses a D6 one-time key.' : review.wallet.holder ? 'This payment uses the payment key on your phone.' : 'This payment uses the reusable device key.'}</p>
          {status}
          <ScreenFoot testid="send-foot">
            <button type="button" class="btn btn--secondary" disabled={act.busy} data-testid="edit-payment" onClick={() => { act.setError(null); setReview(undefined) }}>Edit</button>
            {(!act.error || act.error === PHONE_CLOSED) && <HoldButton label="Hold to sign and send" testid="hold-send" disabled={act.busy} onDone={send} />}
          </ScreenFoot>
        </Panel>
      )}
    </Screen>
  )
}

/** What a transfer's outcome means, as Last transfer says it. */
export const descriptions = {
  paid: 'The payment executed.',
  cancelled: 'The cancellation executed.',
  failed: 'The payment failed and used the nonce. Check the fee before paying again.',
  retired: 'The signing keys were retired. This payment can no longer execute.',
  superseded: 'A different transaction used this nonce. Check what executed before paying again.',
}

/** `earlier`: a later payment's outcome shows as the last one. */
export function TransferResult({ result, earlier, onDismiss }: { result: FlatOutcome; earlier?: boolean; onDismiss?: () => void }) {
  return (
    <Panel title={earlier ? 'Earlier transfer' : 'Last transfer'} testid="send-result">
      <p data-testid="done" data-status={result.status} data-hash={result.transaction}>{descriptions[result.status]}</p>
      {result.status === 'paid' && result.payment && <Addr value={result.payment.to} testid="paid-to" full iconCopy
        label={result.payment.kind === 'call' ? 'Called' : `Paid ${units(BigInt(result.payment.value), result.payment.token)} to`} />}
      <p>Safe nonce {result.nonce}{result.refund != null && <> · Fee <Fee value={BigInt(result.refund)} /></>}</p>
      {result.transaction && <Addr value={result.transaction} label="Transaction hash" iconCopy />}
      <Addr value={result.hash} label="Safe transaction hash" iconCopy />
      {onDismiss && (
        <div class="actions row">
          <button type="button" class="btn btn--secondary" data-testid="result-dismiss" onClick={onDismiss}>Close</button>
        </div>
      )}
    </Panel>
  )
}
