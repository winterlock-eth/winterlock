// Send in the play page's catalog (play/catalog.tsx): Send's screens (screens/send.tsx) through the
// catalog's own port (lib/send-port.ts). The list reads the account on every network it is on, as
// Home does; the form reads the token's balance and label on its own network; the review is the
// relayer stand-in's quote for the transfer (lib/safe-quote.ts, quoteTransfer), Max less the fee
// where the fee comes out of the amount (lib/send-max.ts), with the recipient checks and the
// warning lists' entries, and the wallet's refusal where the Safe's ETH doesn't cover what it
// sends and a fee in ETH (Q323). Signing is a stand-in: nothing is signed and nothing is sent. The
// hold leads straight to what follows it (screens/send-result.tsx) on
// a stand-in run: Sending while it signs and after, Sent, then in its block, then Paid, with the way to its details; the play
// page's setting send:standIn may end it at Sending, at Sent or at a failure, or lead back to the
// review as a payment that failed before it was saved does, or show one still
// picture a step. Sent with "Send when gas is low" checked, it waits instead (send:lowGasWaiting): Home's
// block counts it, and its own screen, a stand-in of the wallet's pending screen, cancels it. From
// a Safe that needs more than one signature the hold only signs ("Hold to sign"), and the run stops
// at Waiting for signatures, 1 of its threshold. A queued transaction's Sign and Send on its review
// (screens/transaction.tsx) are stand-ins too where the play page's setting team:standIn is set
// (standInActs): the same run after the hold.

import { useEffect, useState } from 'preact/hooks'
import { type Address, type Hex, getAddress, isAddressEqual, keccak256, toHex } from 'viem'
import { useApp } from '../app'
import { FEE_TEXTS, type FeeChoice } from '../lib/send-fees'
import { TransferSummary } from '../screens/transfer-fields'
import { type OwnWaiting } from '../screens/safe-home'
import { HoldButton, Panel, Screen, go } from '../ui'
import { networksOf, readCtx, shownName } from '../lib/account-networks'
import { LowEth } from '../lib/flat-relay'
import { detailPage } from '../lib/activity'
import { putSetting, remove, setting } from '../lib/db'
import { short } from '../lib/chain'
import type { Env } from '../lib/flows'
import { type Held, type Sorted, readLabel, sortedHoldings } from '../lib/held-tokens'
import { isIn } from '../lib/hidden-tokens'
import { quotesFor } from '../lib/prices'
import { addressBook } from '../lib/recipient-book'
import { type OwnAccounts, checkRecipient, isOwnWallet } from '../lib/recipients'
import { chainOffer } from '../lib/relayer'
import { SAFE_ABI, mostPaid } from '../lib/safe'
import { quoteTransfer } from '../lib/safe-quote'
import { joinedSafes } from '../lib/safe-list'
import { type FeeCoin, quoteAll } from '../lib/send-max'
import type { ListRow, SendPort, SendReview } from '../lib/send-port'
import { sendList, sendPick, sendWaiting } from '../lib/send-routes'
import { listHits } from '../lib/warning-lists'
import { tokenPage } from '../screens/safe-shared'
import { Send, reviewTransfer, sendRoute } from '../screens/send'
import { type ResultPhase, SendResult } from '../screens/send-result'
import { txScreen } from '../screens/router'
import type { TxActions } from '../screens/transaction'
import { collect } from '../lib/flows'
import { unsentWords } from '../lib/rpc-errors'
import { TEAM_TEXTS, type TeamStanding, teamSelfCall } from '../lib/team-send'
import { useJoinedOwn } from '../screens/switcher'
import { knownLabel, readToken } from '../screens/token'
import { catalogFees } from './catalog-fees'

export const TEXTS = {
  quoting: 'Asking the relayer for its quote',
  /** why the stand-in payment never left (send:standIn, its end at unsent) */
  unsent: 'Your RPC endpoint didn’t answer.',
}

/** How long the stand-in signature takes, on the payment's screen. */
export const SIGN_MS = 700

/** The play page's setting for the stand-in run after the signature: where it ends, Paid where
 * none is set, and `still`, one still picture a step, as with reduced motion; `behind`, the
 * Safe's nonce whose transaction goes first while a shared Safe's is sending (standInActs), as the
 * relayer holds it. */
export const STAND_IN_KEY = 'send:standIn'
export type StandIn = { end?: 'paid' | 'sending' | 'sent' | 'failed' | 'unsent'; still?: boolean; behind?: number }

/** How long each step of the stand-in run stands before the next. */
export const STEP_MS = 1500

/** The stand-in's block, as a chain would give it. */
export const STAND_IN_BLOCK = 21_345_678n

/** The stand-in run's steps, each phase and when it shows, in ms after the signature: Sending at
 * once, Sent, then in its block and Paid; or Sending alone; or no further than Sent; or Sending,
 * then Failed; or, where the hold
 * only signed, Waiting for signatures. */
export function standInSteps(end: StandIn['end'] | 'signatures'): [ResultPhase, number][] {
  if (end === 'signatures') return [['signatures', 0]]
  if (end === 'sending') return [['sending', 0]]
  if (end === 'unsent') return [['sending', 0], ['failed', SIGN_MS]]
  if (end === 'failed') return [['sending', 0], ['failed', STEP_MS]]
  if (end === 'sent') return [['sending', 0], ['sent', STEP_MS]]
  return [['sending', 0], ['sent', STEP_MS], ['included', 2 * STEP_MS], ['paid', 3 * STEP_MS]]
}

/** A stand-in hash for the review, the same for the same transfer: `kind` tells the transaction's
 * from the Safe transaction's. */
export const standInHash = (r: SendReview, kind: 'tx' | 'safe'): Hex => keccak256(toHex(`${kind}:${r.to}:${r.token ?? 'native'}:${r.amount}:${r.nonce}`))

/** The rows of Send's list on one network, `chain`, from its read (lib/held-tokens.ts,
 * sortedHoldings; `usdc`, the relayer's USDC there): its ETH, on another network than the list's
 * (`home`) only where it holds some; the relayer's USDC where it holds some and it isn't hidden;
 * then the other tokens Home lists there, none hidden and none that looks like spam. */
export function listRows(chain: number, home: number, h: Pick<Sorted, 'eth' | 'usdc' | 'main' | 'choice'>, usdc: Address | null): ListRow[] {
  const eth: ListRow[] = chain === home || (h.eth ?? 0n) > 0n ? [{ chain, token: null, symbol: 'ETH', decimals: 18, balance: h.eth ?? null }] : []
  const u: ListRow[] = usdc && h.usdc && !isIn(h.choice.hidden, usdc) ? [{ chain, token: usdc, symbol: 'USDC', decimals: 6, balance: h.usdc }] : []
  return [...eth, ...u, ...h.main.map((x: Held) => ({ chain, token: x.token, symbol: x.symbol, decimals: x.decimals, balance: x.balance }))]
}

/** The catalog's port for Send from `safe` on `chain`, its Home on `homeChain`; `owner`: the
 * member's signer contract, for the networks their own wallet is on; `own`: their own accounts as
 * the catalog knows them (useJoinedOwn). `sent`: called with the review once the stand-in signature
 * is done. */
export function catalogPort(env: Env, at: { chain: number; safe: Address; homeChain: number; owner: Address | null; own: OwnAccounts }, sent: (review: SendReview, choice?: FeeChoice) => void): SendPort {
  const { chain, safe, homeChain } = at
  const same = (a: string, b: string) => a.toLowerCase() === b.toLowerCase()
  return {
    chain,
    safe,
    homeChain,
    network: shownName(chain),
    canOther: true,
    paths: { home: `/safe/${homeChain}/${safe}`, list: sendList(homeChain, safe), pick: (c, t) => sendPick(c, safe, t, undefined, homeChain) },
    own: at.own,
    /** the fee options' stand-in values (play/catalog-fees.ts): a design option, no relayer quotes speeds yet */
    fees: (review) => catalogFees(chain, review),
    /** every network the account is on, the list's first; one that doesn't answer left out, the
     * list's own failure the list's */
    async rows() {
      const listed = (await joinedSafes(env.db).catch(() => [])).filter((e) => same(e.safe, safe)).map((e) => e.chain)
      const on = await networksOf(env.db, safe, at.owner, [chain, ...listed])
      const read = await Promise.all(
        [chain, ...on.filter((c) => c !== chain)].map(async (c) => {
          try {
            const ctx = await readCtx(env.db, c)
            const usdc = await chainOffer(env.db, c).then((o) => o.usdc, () => null)
            return listRows(c, chain, await sortedHoldings(env.db, ctx, safe, [], usdc), usdc)
          } catch (e) {
            if (c === chain) throw e
            return []
          }
        }),
      )
      return read.flat()
    },
    async token(t) {
      const got = await readToken(env.db, await readCtx(env.db, chain), safe, t, knownLabel(chain, t))
      return { label: got.label, balance: got.balance }
    },
    quotes: () => quotesFor(env.db, chain),
    async review(ask, step) {
      const ctx = await readCtx(env.db, chain)
      const label = ask.token === null ? null : (knownLabel(chain, ask.token) ?? (await readLabel(ctx, ask.token, env.db).catch(() => null)))
      const transfer = reviewTransfer(ask.to, ask.amount, ask.token, label)
      const usdc = await chainOffer(env.db, chain).then((o) => o.usdc, () => null)
      const checking = checkRecipient(env, ctx, { chain, safe, own: at.own, to: transfer.to, token: transfer.token, tokens: usdc ? [usdc] : [] })
      checking.catch(() => {})
      step(TEXTS.quoting)
      const quote = (t: typeof transfer) => quoteTransfer(env, chain, safe, t)
      // Max: all of the balance, the relayer's fee out of it where the coin sent pays it
      const coin: FeeCoin | null = !transfer.token ? 'ETH' : usdc && same(transfer.token, usdc) ? 'USDC' : null
      const got = ask.max && ask.balance !== null && transfer.amount === ask.balance ? await quoteAll(transfer, ask.balance, coin, quote) : { transfer, quoted: await quote(transfer), less: false }
      const checked = await checking.then(
        (c) => ({ check: c, away: null }),
        (e: unknown) => ({ check: null, away: short(e) }),
      )
      const listed = await listHits(env.db, { addresses: [got.transfer.to, ...(got.transfer.token ? [got.transfer.token] : [])] })
      const tx = got.quoted.tx
      // the wallet's own check of a fee in ETH (lib/flat-relay.ts, quoteFlat): what it sends and the
      // most the fee takes, over the Safe's ETH, refused in LOW_ETH's words, a shared Safe's its own
      if (got.quoted.quote.currency === 'ETH') {
        const eth = await ctx.client.getBalance({ address: safe })
        if (tx.value + mostPaid(tx) > eth) throw new LowEth(eth, tx.value, mostPaid(tx), !isOwnWallet(at.own, safe))
      }
      // a Safe that needs more signatures than this browser's: the hold only signs
      const threshold = await ctx.client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'getThreshold' }).catch(() => 1n)
      return {
        ...got.transfer,
        ...(threshold > 1n ? { sends: false } : {}),
        nonce: Number(tx.nonce),
        fee: { total: mostPaid(tx), coin: got.quoted.quote.currency, receiver: tx.refundReceiver },
        less: got.less,
        check: checked.check,
        ...(checked.away ? { checkAway: checked.away } : {}),
        listed,
      }
    },
    // A stand-in for the signature: nothing is signed and nothing is sent. The host shows the
    // stand-in run at once (StandInResult), as the wallet does.
    async sign(review, _step, choice) {
      sent(review, choice)
    },
  }
}

/** The play page's payment sent when gas is low: what it sends, from which Safe, at which nonce. */
export const LOW_GAS_KEY = 'send:lowGasWaiting'
type LowGasWaiting = { chain: number; safe: Address; to: Address; value: string; decimals: number; unit: string; token?: Address; nonce: number }

/** The payment sent when gas is low, as Home's block counts it (screens/safe-home.tsx, OwnWaiting). */
export async function standInWaiting(db: IDBDatabase): Promise<OwnWaiting[]> {
  const w = await setting<LowGasWaiting>(db, LOW_GAS_KEY)
  if (!w) return []
  const at = { chain: w.chain, safe: w.safe, nonce: BigInt(w.nonce), href: sendWaiting(w.chain, w.safe) }
  return [
    w.token
      ? { ...at, d: { kind: 'erc20', token: w.token, to: w.to, amount: BigInt(w.value) }, tokens: { [w.token.toLowerCase()]: { symbol: w.unit, decimals: w.decimals } } }
      : { ...at, d: { kind: 'eth', to: w.to, value: BigInt(w.value) } },
  ]
}

/** The payment sent when gas is low on its own screen: a stand-in of the wallet's pending screen
 * (screens/wallet-send.tsx), in its words and test ids, where Cancel tx and its hold take it
 * away. Nothing is signed or sent. */
export function StandInWaiting(props: { chain: number; safe: Address }) {
  const app = useApp()
  const [w, setW] = useState<LowGasWaiting | null | undefined>(undefined)
  const [cancel, setCancel] = useState(false)
  const home = `/safe/${props.chain}/${props.safe}`
  useEffect(() => {
    setting<LowGasWaiting>(app.env.db, LOW_GAS_KEY).then(
      (v) => setW(v && v.chain === props.chain && isAddressEqual(v.safe, props.safe) ? v : null),
      () => setW(null),
    )
  }, [])
  if (w === undefined) return null
  return (
    <Screen title="Pending transfer" back={home} testid="send-pending">
      {!w ? (
        <p class="t-muted">Nothing pending.</p>
      ) : (
        <>
          <Panel title="Already signed" testid="pending-panel">
            <p data-testid="pending-kind" data-kind="low-gas">
              {FEE_TEXTS.lowGasNote}
            </p>
            <TransferSummary amount={BigInt(w.value)} decimals={w.decimals} unit={w.unit} to={w.to} token={w.token} />
            {!cancel && (
              <button class="btn btn--secondary" type="button" data-testid="review-cancel" onClick={() => setCancel(true)}>
                Cancel tx
              </button>
            )}
          </Panel>
          {cancel && (
            <Panel title="Cancel at this nonce" tone="warn" testid="cancel-review">
              <p>Send 0 ETH from the Safe to itself at Safe nonce {w.nonce}. It works only if it executes before the signed transaction above. It cannot undo one that executed.</p>
              <button type="button" class="btn btn--secondary" onClick={() => setCancel(false)}>
                Keep the transaction
              </button>
              <HoldButton
                label="Hold to sign the cancellation"
                testid="hold-cancel"
                onDone={() => {
                  remove(app.env.db, 'settings', LOW_GAS_KEY)
                    .catch(() => {})
                    .then(() => go(home))
                }}
              />
            </Panel>
          )}
        </>
      )}
    </Screen>
  )
}

/** What follows the stand-in signature of `review` on `chain` (screens/send-result.tsx): the
 * stand-in run, its steps as standInSteps gives them for the setting send:standIn, with a stand-in
 * transaction hash and block, and the way to its details (`details`, the route of the stand-in
 * Safe transaction hash's) once Paid, as the wallet's own (screens/flat-send.tsx, FlatResult); none
 * after a failure, where nothing was sent. The recipient's name from
 * the address book, else from the person's own accounts. "Try again" after a failure runs it again,
 * to Paid, on a screen drawn anew, so the picture starts again too. It signs for SIGN_MS first, and
 * where the setting ends it there, Failed, whose Try again leads to a fresh review (`onUnsent`). Nothing until the settings
 * are read. */
export function StandInResult(props: { db: IDBDatabase; review: SendReview; chain: number; safe: Address; home: string; details: string; own: OwnAccounts; onUnsent?: () => void }) {
  const { review } = props
  const [set, setSet] = useState<{ standIn: StandIn; name: string | null; of: number } | null>(null)
  const [phase, setPhase] = useState<ResultPhase>(review.sends === false ? 'signatures' : 'sending')
  const [run, setRun] = useState(0)
  const [signing, setSigning] = useState(true)
  useEffect(() => {
    let live = true
    void (async () => {
      const standIn = (await setting<StandIn>(props.db, STAND_IN_KEY).catch(() => undefined)) ?? {}
      const book = await addressBook(props.db).catch(() => [])
      const own = props.own.accounts.find((a) => a.name && isAddressEqual(a.address, review.to))
      const name = book.find((e) => isAddressEqual(e.address, review.to))?.name ?? own?.name ?? null
      // where the hold only signed: the Safe's threshold, of which this browser's is the first
      const of = review.sends === false ? Number(await readCtx(props.db, props.chain).then((ctx) => ctx.client.readContract({ address: props.safe, abi: SAFE_ABI, functionName: 'getThreshold' }))) : 1
      if (live) setSet({ standIn, name, of })
    })()
    return () => {
      live = false
    }
  }, [])
  useEffect(() => {
    if (!set) return
    setSigning(true)
    const signed = setTimeout(() => setSigning(false), SIGN_MS)
    const timers = standInSteps(review.sends === false ? 'signatures' : run > 0 ? 'paid' : set.standIn.end).map(([p, at]) => setTimeout(() => setPhase(p), at))
    return () => [signed, ...timers].forEach(clearTimeout)
  }, [set, run])
  if (!set) return null
  // paid from its block on, as the wallet's own
  const unsent = phase === 'failed' && set.standIn.end === 'unsent'
  const settling = phase === 'included' && set.standIn.end !== 'failed'
  return (
    <SendResult
      key={run}
      phase={settling ? 'paid' : phase}
      settling={settling}
      amount={{ value: review.amount, decimals: review.decimals, unit: review.unit }}
      to={review.to}
      name={set.name}
      chain={props.chain}
      hash={phase === 'included' || phase === 'paid' ? standInHash(review, 'tx') : null}
      safeTxHash={standInHash(review, 'safe')}
      block={STAND_IN_BLOCK}
      signatures={{ have: 1, of: set.of }}
      relayed
      signing={signing}
      still={!!set.standIn.still}
      home={props.home}
      details={phase === 'paid' || settling ? props.details : undefined}
      why={unsent ? unsentWords(TEXTS.unsent) : undefined}
      changeRpc={unsent}
      onAgain={() => {
        if (unsent && props.onUnsent) return props.onUnsent()
        setPhase('sending')
        setRun((n) => n + 1)
      }}
    />
  )
}

/** Send at /safe/{chain}/{safe}/send…, `rest` what follows "send" (screens/send.tsx, sendRoute):
 * its list, or its form on a token, through the catalog's port; from the hold on, its result over it. Nothing while the member's own accounts are read. */
export function CatalogSend(props: { chain: number; safe: Address; rest: string[] }) {
  const app = useApp()
  const own = useJoinedOwn()
  const [sent, setSent] = useState<SendReview | null>(null)
  const [again, setAgain] = useState(0)
  if (props.rest[0] === 'waiting') return <StandInWaiting chain={props.chain} safe={props.safe} />
  if (!own) return null
  const route = sendRoute(props.rest)
  const homeChain = route.home ?? props.chain
  // sent when gas is low, it waits: its own screen, and Home's block counts it
  const signed = (review: SendReview, choice?: FeeChoice) => {
    if (!choice?.lowGas) return setSent(review)
    const w: LowGasWaiting = { chain: props.chain, safe: props.safe, to: review.to, value: String(review.amount), decimals: review.decimals, unit: review.unit, ...(review.token ? { token: review.token } : {}), nonce: review.nonce }
    putSetting(app.env.db, LOW_GAS_KEY, w)
      .catch(() => {})
      .then(() => go(sendWaiting(props.chain, props.safe)))
  }
  const port = catalogPort(app.env, { chain: props.chain, safe: props.safe, homeChain, owner: app.safeAccount ? getAddress(app.safeAccount.owner) : null, own }, signed)
  const over = sent && (
    <StandInResult
      db={app.env.db}
      review={sent}
      chain={props.chain}
      safe={props.safe}
      home={port.paths.home}
      details={detailPage(homeChain, props.safe, props.chain, standInHash(sent, 'safe'))}
      own={own}
      onUnsent={() => {
        setSent(null)
        setAgain(again + 1)
      }}
    />
  )
  // a form opened from a token's page leads back to it; from the list, to the list
  const back = route.from === 'token' && route.token !== undefined ? tokenPage(homeChain, props.safe, route.token, props.chain) : undefined
  return <Send port={port} token={route.token} back={back} over={over} again={again} />
}

/** The play page's setting for the stand-in Sign and Send on a queued transaction's review: where
 * it is set, the review signs as the wallet would (standInActs). */
export const TEAM_STAND_IN_KEY = 'team:standIn'

/** When each queued transaction was held, by its SafeTx hash, and what the hold did. */
const held = new Map<string, { at: number; completes: boolean }>()

/** The stand-in Sign and Send for the team Safe `safe`'s queued transactions on `chain`: nothing is
 * signed and nothing is sent. Before the hold, where it stands is the queue's count (flows.ts,
 * collect); after it, a signature that completes the threshold, or a hand-in, runs as Send's
 * stand-in run does (standInSteps, the setting send:standIn), its Sending held behind the Safe's
 * nonce `behind` where one is given, its end at unsent a failure before anything is saved, and one that doesn't waits with one more signature. A call to
 * the Safe itself is refused as the wallet refuses it (teamSelfCall). */
export function standInActs(env: Env, chain: number, safe: Address, end: StandIn['end'], behind?: number): TxActions {
  const run = async (hash: Hex, send: boolean) => {
    const c = await collect(env, chain, safe, hash)
    await new Promise((r) => setTimeout(r, SIGN_MS))
    if (end === 'unsent') throw new Error(TEXTS.unsent)
    held.set(hash.toLowerCase(), { at: Date.now(), completes: send || c.sigs.length + 1 >= c.threshold })
  }
  return {
    sign: (hash) => run(hash, false),
    send: (hash) => run(hash, true),
    kept: async (hash) => held.has(hash.toLowerCase()),
    refusal: (tx) => teamSelfCall(tx, safe),
    recheck: STEP_MS / 3,
    async standing(_tx, hash): Promise<TeamStanding> {
      const c = await collect(env, chain, safe, hash)
      const h = held.get(hash.toLowerCase())
      if (!h) return c.sigs.length < c.threshold ? { phase: 'signatures', have: c.sigs.length, of: c.threshold } : { phase: 'ready', have: c.sigs.length, of: c.threshold }
      if (!h.completes) return { phase: 'signatures', have: c.sigs.length + 1, of: c.threshold }
      const after = Date.now() - h.at
      const phase = standInSteps(end).filter(([, at]) => at <= after).pop()![0]
      const transaction = keccak256(toHex(`tx:${hash}`))
      if (phase === 'included') return { phase, block: STAND_IN_BLOCK, transaction, ok: end !== 'failed' }
      if (phase === 'paid') return { phase, transaction }
      if (phase === 'failed') return { phase, why: TEAM_TEXTS.failed }
      if (phase === 'sent') return { phase: 'sending', sent: true }
      return behind === undefined ? { phase: 'sending' } : { phase: 'sending', behind: BigInt(behind) }
    },
  }
}

/** A state's own Sign and Send on a queued transaction's review, where it sets one: what the
 * stand-in run doesn't show, a transaction handed in before the review opens, a vote whose answer
 * is lost (play/states.ts). */
export const TX_ACTS: { act: TxActions | null } = { act: null }

/** A queued transaction's review in the catalog (screens/transaction.tsx): read-only, or with the
 * stand-in Sign and Send where the setting team:standIn is set, or a state's own (TX_ACTS). Nothing
 * until it is read. */
export function CatalogTx(props: { chain: number; safe: Address; hash: Hex; home?: number }) {
  const app = useApp()
  const [acts, setActs] = useState<TxActions | null | undefined>(undefined)
  useEffect(() => {
    void (async () => {
      const on = await setting<boolean>(app.env.db, TEAM_STAND_IN_KEY).catch(() => undefined)
      const standIn = (await setting<StandIn>(app.env.db, STAND_IN_KEY).catch(() => undefined)) ?? {}
      setActs(TX_ACTS.act ?? (on ? standInActs(app.env, props.chain, props.safe, standIn.end, standIn.behind) : null))
    })()
  }, [])
  if (acts === undefined) return null
  return txScreen(props.chain, props.safe, props.hash, props.home, acts ?? undefined)
}
