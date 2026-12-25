// Our Send (screens/send.tsx) on the flat wallet's payment path, through a flat port
// (lib/send-port.ts): the list is ETH and the listed tokens the wallet holds (lib/flat-tokens.ts);
// the review is johba's (lib/flat-transfer.ts, reviewTransfer: his checks and the relayer's quote)
// with our recipient checks and the warning lists; the hold is his payment (lib/flat-owner.ts,
// flatPayment). At the hold our result screen (screens/send-result.tsx) takes its place and follows it:
// Sending while it is signed and saved, back to the review with why where that fails (nothing was sent), Sent once the
// relayer has put it on its way, in its block, Paid or Failed, as the wallet records it (resolveFlatPayment), and once Activity lists it, the way
// to its details (wallet-shell.tsx, FlatDetail). A payment left pending opens
// johba's pending screen, with Check receipt and Cancel. While one isn't in
// a block yet, the next can't start (#281, #364): the review says so. No fee options: sending when gas is low needs a relayer quote at a
// target price (#290).

import { useEffect, useRef, useState } from 'preact/hooks'
import { type Address, type Hex, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { readCtx, shownName } from '../lib/account-networks'
import { SIGNER_PARTY, detailPage } from '../lib/activity'
import { exactUnits } from '../lib/amounts'
import { short } from '../lib/chain'
import { flatTestnets } from '../lib/flat-networks'
import { aboutEndpoint, failedWords, unsentWords } from '../lib/rpc-errors'
import type { Env } from '../lib/flows'
import { type FlatAccount, PAYMENT_SAVED, PAYMENT_SENT, connectFlat, flatPayment, lastFlatOutcome, readFlat, readPendingFlat, requireNextPayment, requireReviewedAccount, resolveFlatPayment } from '../lib/flat-owner'
import { LowEth } from '../lib/flat-relay'
import { flatTokenBalances, listedToken } from '../lib/flat-tokens'
import { type TransferReview, reviewTransfer } from '../lib/flat-transfer'
import { quotesFor } from '../lib/prices'
import { addressBook, recordRecipient } from '../lib/recipient-book'
import { type OwnAccounts, checkRecipient } from '../lib/recipients'
import { ERC20_ABI } from '../lib/safe'
import { TEXTS as MAX_TEXTS } from '../lib/send-max'
import type { ListRow, SendPort, SendReview } from '../lib/send-port'
import { sendList, sendPick, sendWaiting } from '../lib/send-routes'
import { PHONE_STEP } from '../lib/flat-phone'
import { PhoneCancelled } from '../lib/signer-exchange'
import { listHits } from '../lib/warning-lists'
import { ErrorLine, Progress, Screen, go, useAction } from '../ui'
import { tokenPage } from './safe-shared'
import { SEND_TEXTS, Send, sendRoute } from './send'
import { type ResultPhase, SendResult } from './send-result'
import { useJoinedOwnState } from './switcher'
import { knownLabel } from './token'
import { CHECKING, RECHECK_MS, descriptions } from './wallet-send'

export const TEXTS = {
  unlisted: 'This wallet sends ETH and its listed tokens only.',
  noQuote: 'The relayer gave no quote. Choose Review to try again.',
  again: 'Review the payment again.',
  /** which key signs, under the review's Details */
  d6: 'A D6 one-time key',
  device: 'The reusable device key',
  phone: 'The payment key on your phone',
}

/** Max of ETH where the relayer's fee alone is more than the ETH: the relayer's refusal of the
 * smallest amount (lib/flat-relay.ts, LowEth) in Max's words, as where its quote shows it. */
const noRoom = (e: unknown): never => {
  throw e instanceof LowEth ? new Error(MAX_TEXTS.noRoom('ETH')) : e
}

/** Max of ETH: the relayer's fee, in ETH, comes out of it, asked once more where the fee rose
 * between the smallest amount and the rest (LowEth on the second review, or a quote past the
 * balance). Where the fee alone is more than the ETH, the relayer refuses the smallest amount
 * (LowEth) in Max's words, as where its quote leaves nothing. */
export async function maxEth<T extends { quote?: { total: bigint } }>(balance: bigint, review: (text: string) => Promise<T>): Promise<T> {
  for (let i = 0; i < 2; i++) {
    const fee = (await review(exactUnits(1n, 18)).catch(noRoom)).quote?.total ?? 0n
    const left = balance - fee
    if (left <= 0n) throw new Error(MAX_TEXTS.noRoom('ETH'))
    try {
      const got = await review(exactUnits(left, 18))
      if (left + (got.quote?.total ?? 0n) <= balance) return got
    } catch (e) {
      if (!(e instanceof LowEth)) throw e
    }
  }
  throw new Error(MAX_TEXTS.moved)
}

/** A review's own key: the same transfer at the same nonce. */
export const keyOf = (r: Pick<SendReview, 'to' | 'token' | 'amount' | 'nonce'>) => `${getAddress(r.to)}:${r.token ? getAddress(r.token) : 'native'}:${r.amount}:${r.nonce}`

/** What johba's review signs, as a review of ours: the transfer, its nonce, the relayer's fee in
 * ETH, `less` where the fee came out of Max. The checks are added after. */
export function sendReviewOf(fr: Pick<TransferReview, 'intent' | 'quote' | 'tree'> & { wallet?: Pick<FlatAccount, 'holder'> }, less: boolean): Omit<SendReview, 'check' | 'listed'> {
  const { intent, quote } = fr
  if (intent.kind !== 'eth' && intent.kind !== 'erc20') throw new Error(TEXTS.again)
  const fee = quote ? { total: quote.total, coin: 'ETH' as const, receiver: quote.receiver } : null
  const at = { nonce: Number(intent.nonce), fee, less, key: fr.tree ? TEXTS.d6 : fr.wallet?.holder ? TEXTS.phone : TEXTS.device }
  return intent.kind === 'eth'
    ? { to: intent.to, amount: intent.value, decimals: 18, unit: 'ETH', ...at }
    : { to: intent.to, token: intent.token.address, amount: intent.amount, decimals: intent.token.decimals, unit: intent.token.symbol, ...at }
}

/** Send's list's rows for the Safe `safe` on `chain`: ETH, then the listed tokens it holds, the
 * relayer's USDC among them (lib/flat-tokens.ts). */
export async function safeRows(chain: number, safe: Address): Promise<ListRow[]> {
  const local = await connectFlat()
  const [eth, held] = await Promise.all([local.client.getBalance({ address: safe }), flatTokenBalances(local, safe)])
  const tokens: ListRow[] = held.filter((t) => t.balance > 0n).map((t) => ({ chain, token: t.token.address, symbol: t.token.symbol, decimals: t.token.decimals, balance: t.balance }))
  return [{ chain, token: null, symbol: 'ETH', decimals: 18, balance: eth }, ...tokens]
}

/** What the Safe `safe` holds of `t` (null: ETH), and its label: only the listed tokens can be paid. */
export async function safeToken(chain: number, safe: Address, t: Address | null) {
  const local = await connectFlat()
  if (t === null) return { label: { symbol: 'ETH', decimals: 18 }, balance: await local.client.getBalance({ address: safe }) }
  const listed = listedToken(chain, t)
  if (!listed) return { label: knownLabel(chain, t) ?? {}, balance: null }
  const balance = await local.client.readContract({ address: listed.address, abi: ERC20_ABI, functionName: 'balanceOf', args: [safe] })
  return { label: { symbol: listed.symbol, decimals: listed.decimals }, balance }
}

/** A review with the recipient checks (lib/recipients.ts) and the warning lists' entries that
 * name the recipient or the token. */
export async function withChecks(env: Env, at: { chain: number; safe: Address; own: OwnAccounts }, base: Omit<SendReview, 'check' | 'listed'>): Promise<SendReview> {
  const { chain, safe } = at
  const token = base.token
  const ctx = await readCtx(env.db, chain)
  const checked = await checkRecipient(env, ctx, { chain, safe, own: at.own, to: base.to, token, tokens: token ? [token] : [] }).then(
    (c) => ({ check: c, away: null }),
    (e: unknown) => ({ check: null, away: short(e) }),
  )
  const listed = await listHits(env.db, { addresses: [base.to, ...(token ? [token] : [])] })
  return { ...base, check: checked.check, ...(checked.away ? { checkAway: checked.away } : {}), listed }
}

/** A payment held to sign: its review, johba's, and the run of flatPayment that signs, saves and sends
 * it; `saved` resolves once the signed payment is saved in this browser, before anything is sent;
 * `onItsWay` once the relayer says it has put it on its way, for display only. */
export type Sent = { review: SendReview; flat: TransferReview; run: Promise<unknown>; saved: Promise<void>; onItsWay: Promise<void> }

/** The flat port for Send from the wallet `wallet` on `chain`; `own`, the person's own accounts;
 * `reviews`, johba's reviews by our review's key, kept from Review to the hold; `sent`, called
 * once the hold starts the payment. */
/** A payment the phone signs: its request shows over the review, so this waits for the reply.
 * Closed, `again` keeps the review, which asks for the same bytes. In an object, as a promise's
 * result would be waited for. */
async function overReview(pay: (step: (label: string) => void) => Promise<unknown>, step: (label: string) => void, again: () => void) {
  let run!: Promise<unknown>
  await new Promise<void>((resolve, reject) => {
    let asked = false
    run = pay((label) => {
      // the step after the phone's: the reply is in, and the payment on record
      if (asked) resolve()
      asked ||= label === PHONE_STEP
      step(label)
    })
    run.then(() => resolve(), (e) => {
      if (!(e instanceof PhoneCancelled)) return resolve()
      again()
      reject(e)
    })
  })
  return { run }
}

export function flatPort(env: Env, at: { wallet: FlatAccount; chain: number; own: OwnAccounts }, reviews: Map<string, TransferReview>, sent: (s: Sent) => void): SendPort {
  const { wallet, chain } = at
  const safe = wallet.safe
  /** johba's review of `amount` (as typed) of `token` to `to`, on the wallet as it reads now */
  async function flatReview(to: Address, amount: string, token: Address | null, max: boolean) {
    const local = await connectFlat()
    const current = await readFlat(env, local)
    // one payment blocks the next until it is in a block (#281, #364)
    await requireNextPayment(env, local, current.nonce)
    requireReviewedAccount(wallet, current)
    const listed = token === null ? undefined : listedToken(chain, token)
    if (token !== null && !listed) throw new Error(TEXTS.unlisted)
    const review = (text: string) => reviewTransfer(env.db, local, current, to, text, listed)
    if (!max || listed) return { fr: await review(amount), less: false }
    return { fr: await maxEth(current.balance, review), less: true }
  }
  return {
    chain,
    safe,
    homeChain: chain,
    network: shownName(chain),
    // only the listed tokens can be paid (lib/flat-tokens.ts)
    canOther: false,
    paths: { home: `/safe/${chain}/${safe}`, list: sendList(chain, safe), pick: (c, t) => sendPick(c, safe, t, undefined, chain) },
    own: at.own,
    /** ETH, then the listed tokens it holds: the relayer's USDC among them */
    rows: () => safeRows(chain, safe),
    token: (t) => safeToken(chain, safe, t),
    quotes: () => quotesFor(env.db, chain),
    async review(ask, step) {
      step(CHECKING)
      const { fr, less } = await flatReview(ask.to, ask.amount, ask.token, ask.max && ask.balance !== null)
      if (!fr.quote) throw new Error(TEXTS.noQuote)
      const r = await withChecks(env, { chain, safe, own: at.own }, sendReviewOf(fr, less))
      reviews.set(keyOf(r), fr)
      return r
    },
    // johba's payment, once for each review: it signs, hands the payment to the relayer and waits
    // for its receipt while our result screen follows it
    async sign(r, step) {
      const fr = reviews.get(keyOf(r))
      reviews.delete(keyOf(r))
      if (!fr) throw new Error(TEXTS.again)
      let kept!: () => void
      let way!: () => void
      const saved = new Promise<void>((resolve) => (kept = resolve))
      const onItsWay = new Promise<void>((resolve) => (way = resolve))
      const marks = (label: string) => {
        if (label === PAYMENT_SAVED) kept()
        if (label === PAYMENT_SENT) way()
      }
      // `shown`: the review's own steps, while a phone's request shows over it (overReview)
      const pay = (shown?: (label: string) => void) => {
        const run = connectFlat().then((local) => flatPayment(env, local, fr.intent, (label) => { marks(label); shown?.(label) }, fr.quote, fr.tree, fr.wallet))
        run.catch(() => {})
        return run
      }
      const { run } = fr.wallet.holder ? await overReview(pay, step, () => reviews.set(keyOf(r), fr)) : { run: pay() }
      sent({ review: r, flat: fr, run, saved, onItsWay })
    },
  }
}

/** Where the payment with Safe transaction hash `expected` stands once flatPayment is done: paid in
 * a block not final yet (`settling`); in one with another outcome; pending without one (left
 * pending); its outcome, where the last one recorded is its, in the words of johba's last transfer
 * (screens/wallet-send.tsx), `listed` where Activity lists it (lib/flat-home.ts: paid, or failed on
 * chain); else none: nothing of it was kept. */
export async function standing(env: Env, chain: number, safe: Address, expected: Hex): Promise<{ phase: ResultPhase | 'pending' | 'none'; hash: Hex | null; block?: bigint; settling?: boolean; why?: string; pending?: Hex; listed?: boolean }> {
  const local = await connectFlat()
  const pending = await readPendingFlat(env, local, expected)
  if (pending?.included?.status === 'paid')
    return { phase: 'paid', hash: pending.included.transaction, settling: true, pending: pending.hash, listed: true }
  if (pending?.included) return { phase: 'included', hash: pending.included.transaction, block: pending.included.block, pending: pending.hash }
  if (pending) return { phase: 'pending', hash: null, pending: pending.hash }
  const out = await lastFlatOutcome(env.db, chain, safe)
  if (!out || out.hash !== expected) return { phase: 'none', hash: null }
  const listed = !!out.transaction && (out.status === 'paid' || out.status === 'failed')
  return out.status === 'paid' ? { phase: 'paid', hash: out.transaction ?? null, listed } : { phase: 'failed', hash: out.transaction ?? null, why: descriptions[out.status], listed }
}

/** The name over the result's recipient `to`, from the person's own records: their Winterlock signer's
 * first, as Activity and the review name it (#394), then the address book's, then an account's of
 * theirs; null for none. */
export function resultName(to: Address, own: OwnAccounts, book: readonly { address: string; name: string }[]): string | null {
  if (own.signer && isAddressEqual(own.signer, to)) return SIGNER_PARTY
  return book.find((e) => e.address.toLowerCase() === to.toLowerCase())?.name ?? own.accounts.find((a) => a.name && isAddressEqual(a.address, to))?.name ?? null
}

/** Our result screen over a flat payment (`sent`): Sending while flatPayment runs, `signing` until the
 * signed payment is saved, and Sent from the
 * relayer's word that it is on its way; then Paid once
 * the wallet verified it in its block, or in its block with another outcome; checked again every
 * RECHECK_MS, and by Check receipt until it is Paid, until the wallet records its outcome. A
 * payment left pending without a block opens johba's pending screen; one that failed before it was
 * saved, nothing of it kept, ends Failed with the failure's words, and Try again leads to a fresh
 * review of it (`onUnsent`; Max, Q420), with Change RPC where the endpoint stopped it. Where the read
 * after flatPayment fails, the payment may be signed and saved, so it opens his pending screen too,
 * never Failed: a payment that may still execute can't be offered again. Transaction details once
 * Activity lists it: Paid, or Failed on chain. */
export function FlatResult(props: { env: Env; sent: Sent; chain: number; safe: Address; home: string; own: OwnAccounts; onAgain: () => void; onUnsent: () => void }) {
  const { env, chain, safe } = props
  const { review, flat } = props.sent
  const [signing, setSigning] = useState(true)
  const [at, setAt] = useState<{ phase: ResultPhase; hash: Hex | null; block?: bigint; settling?: boolean; why?: string; pending?: Hex; listed?: boolean; unsent?: boolean }>({ phase: 'sending', hash: null })
  const [name, setName] = useState<string | null>(null)
  const act = useAction()
  // the signed payment is saved in this browser: from then on it may execute
  const saved = useRef(false)
  const live = useRef(true)
  useEffect(
    () => () => {
      live.current = false
    },
    [],
  )
  const expected = flat.quote!.hash
  /** where it stands, or johba's pending screen where it was left pending; `why`: the failure's
   * words where nothing of it was kept; `unsent` where it was never saved */
  const show = (s: Awaited<ReturnType<typeof standing>>, why?: string) => {
    if (!live.current) return
    if (s.phase === 'pending') return go(sendWaiting(chain, safe))
    if (s.phase === 'none') return setAt({ phase: 'failed', hash: null, why: why && unsentWords(why), unsent: why !== undefined && !saved.current })
    setSigning(false)
    setAt({ phase: s.phase, hash: s.hash, block: s.block, settling: s.settling, why: s.why, pending: s.pending, listed: s.listed })
  }
  useEffect(() => {
    addressBook(env.db)
      .catch(() => [])
      .then((book) => {
        if (live.current) setName(resultName(review.to, props.own, book))
      })
    void props.sent.saved.then(() => {
      saved.current = true
      if (live.current) setSigning(false)
    })
    void props.sent.onItsWay.then(() => live.current && setAt((now) => (now.phase === 'sending' ? { ...now, phase: 'sent' } : now)))
    props.sent.run.then(
      async () => {
        // a history write failure can't make a payment on chain payable again
        await recordRecipient(env.db, chain, safe, review.to).catch(() => {})
        show(await standing(env, chain, safe, expected).catch(() => ({ phase: 'pending' as const, hash: null })))
      },
      async (e: unknown) => show(await standing(env, chain, safe, expected).catch(() => ({ phase: 'pending' as const, hash: null })), failedWords(e)),
    )
  }, [])
  /** The wallet's check of the receipt: `auto`, the screen's own, which says nothing while the
   * block isn't final yet. Read-only; it never sends again. */
  const check = (auto: boolean) => {
    const hash = at.pending
    if (!hash || act.busy) return
    void act.run(async (step) => {
      try {
        await resolveFlatPayment(env, await connectFlat(), hash, auto ? undefined : step)
      } catch (e) {
        if (!auto) throw e
        // the screen's own check says nothing while the block isn't final, nor where the read failed;
        // one a reorganization took off the chain is pending again
        const now = await standing(env, chain, safe, expected).catch(() => null)
        if (now?.phase === 'pending') show(now)
        return
      }
      show(await standing(env, chain, safe, expected))
    })
  }
  const recheck = useRef(check)
  recheck.current = check
  useEffect(() => {
    if (at.phase !== 'included' && !at.settling) return
    const timer = setInterval(() => recheck.current(true), RECHECK_MS)
    return () => clearInterval(timer)
  }, [at.phase, at.settling, at.pending])
  return (
    <SendResult
      phase={at.phase}
      amount={{ value: review.amount, decimals: review.decimals, unit: review.unit }}
      to={review.to}
      name={name}
      chain={chain}
      hash={at.hash}
      safeTxHash={expected}
      block={at.block}
      settling={at.settling}
      relayed={!!flat.quote}
      signing={signing}
      why={at.why}
      home={props.home}
      details={at.listed ? detailPage(chain, safe, chain, expected) : undefined}
      busy={act.busy}
      onCheck={at.phase === 'included' ? () => check(false) : undefined}
      onAgain={at.unsent ? props.onUnsent : props.onAgain}
      changeRpc={at.unsent && !!at.why && aboutEndpoint(at.why) && !flatTestnets()}
    >
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
    </SendResult>
  )
}

/** Send at /safe/{chain}/{safe}/send… in the wallet (screens/wallet-shell.tsx), `rest` what follows
 * "send" (screens/send.tsx, sendRoute): its list, or its form on a token, through the flat port;
 * from the hold on, the result over it. Nothing while the person's own accounts are read. */
export function FlatSend(props: { wallet: FlatAccount; chain: number; rest: string[] }) {
  const app = useApp()
  const { own, error: ownError, retry: retryOwn } = useJoinedOwnState()
  const reviews = useRef(new Map<string, TransferReview>()).current
  const [sent, setSent] = useState<Sent | null>(null)
  // a fresh review of a payment that never left
  const [again, setAgain] = useState(0)
  // a payment after a failed one starts on a form of its own
  const [n, setN] = useState(0)
  const route = sendRoute(props.rest)
  // a form opened from a token's page leads back to it; from the list, to the list
  const back = route.from === 'token' && route.token !== undefined ? tokenPage(props.chain, props.wallet.safe, route.token) : undefined
  if (!own)
    return ownError ? (
      <Screen title={SEND_TEXTS.title} back={back ?? `/safe/${props.chain}/${props.wallet.safe}`}>
        <ErrorLine error={ownError} />
        <button type="button" class="btn btn--secondary" data-testid="try-again" onClick={retryOwn}>
          Try again
        </button>
      </Screen>
    ) : null
  const port = flatPort(app.env, { wallet: props.wallet, chain: props.chain, own }, reviews, setSent)
  const over = sent && (
    <FlatResult
      env={app.env}
      sent={sent}
      chain={props.chain}
      safe={props.wallet.safe}
      home={port.paths.home}
      own={own}
      onAgain={() => {
        setSent(null)
        setN(n + 1)
      }}
      onUnsent={() => {
        setSent(null)
        setAgain(again + 1)
      }}
    />
  )
  return <Send key={n} port={port} token={route.token} back={back} over={over} again={again} />
}
