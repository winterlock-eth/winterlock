// Send on a team Safe in the wallet (#275, S6): our Send (screens/send.tsx) through a team port, as
// flat-send.tsx is the wallet's own Safe's (W2). The review is the wallet's transfer checks at the
// Safe's next free nonce, quoted with no signers named (lib/team-send.ts); the hold proposes it:
// this browser's vote, sealed, posted to the relayer's queue. From the hold on our result screen
// follows it, back to the review with why where nothing was signed: Waiting for signatures with its count, Sending once the signer who completed it handed it in, Sent
// once the relayer has put it on its way, in
// its block, Paid, and its details once Paid; Failed where another transaction used its nonce. A post whose answer was lost
// goes again from there as the same bytes. A queued transaction's Sign and Send, on its review
// (transaction.tsx), are the same library's (teamActions), and after their hold the same result
// screen follows it (TeamResult), as the wallet's own payment's does (Q300).

import type { ComponentChildren } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import { type Address, type Hex } from 'viem'
import { useApp } from '../app'
import { shownName } from '../lib/account-networks'
import { detailPage } from '../lib/activity'
import type { FlatAccount } from '../lib/flat-owner'
import { connectFlat } from '../lib/flat-owner'
import { listedToken } from '../lib/flat-tokens'
import type { Env, Step } from '../lib/flows'
import { short } from '../lib/chain'
import { flatTestnets } from '../lib/flat-networks'
import { aboutEndpoint, failedWords, unsentWords } from '../lib/rpc-errors'
import { Refused } from '../lib/keylog'
import { quotesFor } from '../lib/prices'
import { addressBook } from '../lib/recipient-book'
import type { OwnAccounts } from '../lib/recipients'
import type { SendPort, SendReview } from '../lib/send-port'
import { sendList, sendPick } from '../lib/send-routes'
import { FeeMovedError, RelayerStandingError, TEAM_TEXTS, type TeamProposal, type TeamStanding, keepsVote, proposeTeam, relayerHoldsVote, reviewAgain, reviewTeamTransfer, sendTeam, signTeam, teamSelfCall, teamStanding } from '../lib/team-send'
import { ErrorLine, Progress, Screen, useAction } from '../ui'
import { TEXTS as FLAT_TEXTS, keyOf, maxEth, resultName, safeRows, safeToken, sendReviewOf, withChecks } from './flat-send'
import { SEND_TEXTS, Send, sendRoute } from './send'
import { type ResultPhase, SendResult } from './send-result'
import { useJoinedOwnState } from './switcher'
import { AgainReview, type TxActions } from './transaction'
import { CHECKING, RECHECK_MS } from './wallet-send'
import { forgetWaits } from './wallet-team'

export const TEAM_SEND_TEXTS = {
  /** which key signs, under the review's Details */
  key: 'This Safe’s payment key',
}

/** A proposal the hold started: its review and the proposal as it is posted. */
export type Proposed = { review: SendReview; proposal: TeamProposal }

/** The team port for Send from the team Safe `safe` on `chain`, signed by the wallet `wallet`'s
 * payment key for it; `own`, the person's own accounts; `reviews`, the proposals by our review's
 * key, kept from Review to the hold; `sent`, called at the hold, which the result screen posts. */
export function teamPort(env: Env, at: { wallet: FlatAccount; chain: number; safe: Address; own: OwnAccounts }, reviews: Map<string, TeamProposal>, sent: (s: Proposed) => void): SendPort {
  const { chain, safe } = at
  /** the proposal of `amount` (as typed) of `token` to `to`, on the Safe as it reads now */
  async function propose(to: Address, amount: string, token: Address | null, max: boolean) {
    const local = await connectFlat()
    const listed = token === null ? undefined : listedToken(chain, token)
    if (token !== null && !listed) throw new Error(FLAT_TEXTS.unlisted)
    const review = (text: string) => reviewTeamTransfer(env, local, safe, to, text, listed)
    if (!max || listed) return { p: await review(amount), less: false }
    const balance = await local.client.getBalance({ address: safe })
    return { p: await maxEth(balance, review), less: true }
  }
  return {
    chain,
    safe,
    homeChain: chain,
    network: shownName(chain),
    canOther: false,
    paths: { home: `/safe/${chain}/${safe}`, list: sendList(chain, safe), pick: (c, t) => sendPick(c, safe, t, undefined, chain) },
    own: at.own,
    rows: () => safeRows(chain, safe),
    token: (t) => safeToken(chain, safe, t),
    quotes: () => quotesFor(env.db, chain),
    async review(ask, step) {
      step(CHECKING)
      const { p, less } = await propose(ask.to, ask.amount, ask.token, ask.max && ask.balance !== null)
      // the hold sends it too only where this browser's signature alone completes the threshold
      const r = await withChecks(env, { chain, safe, own: at.own }, { ...sendReviewOf({ intent: p.intent, quote: p.quote, tree: undefined }, less), key: TEAM_SEND_TEXTS.key, sends: p.threshold <= 1 })
      reviews.set(keyOf(r), p)
      return r
    },
    // posted on the result screen, where a lost answer is sent again
    async sign(r) {
      const p = reviews.get(keyOf(r))
      reviews.delete(keyOf(r))
      if (!p) throw new Error(FLAT_TEXTS.again)
      sent({ review: r, proposal: p })
    },
  }
}

/** A standing as the result screen shows it. */
function shown(s: TeamStanding): { phase: ResultPhase; hash: Hex | null; block?: bigint; settling?: boolean; why?: string; signatures?: { have: number; of: number }; ready?: true; behind?: bigint } {
  switch (s.phase) {
    case 'signatures':
      return { phase: 'signatures', hash: null, signatures: { have: s.have, of: s.of } }
    case 'ready':
      return { phase: 'signatures', hash: null, signatures: { have: s.have, of: s.of }, why: s.why, ready: true }
    case 'sending':
      return { phase: s.sent ? 'sent' : 'sending', hash: null, behind: s.behind }
    case 'included':
      // its call succeeded: paid, though its block isn't final yet
      return s.ok ? { phase: 'paid', hash: s.transaction, settling: true } : { phase: 'included', hash: s.transaction, block: s.block }
    case 'paid':
      return { phase: 'paid', hash: s.transaction }
    case 'failed':
      return { phase: 'failed', hash: s.transaction ?? null, why: s.why }
  }
}

/** Our result screen after a hold on a team Safe's transaction, as the wallet's own payment has it
 * (flat-send.tsx, FlatResult): `start`, what the hold does (the proposal, a signature, a hand-in),
 * run once as the screen opens, its steps unsaid as the wallet's are; none where it is already on
 * its way. Where the hold signs (`kept` given), Signing until it is posted. Waiting for signatures as it counts them where it only signs (`review.sends` false),
 * else Sending, and Sent once the relayer says it is on its way; then Paid from its block on, or Failed, where it stands (`standing`) read again
 * every `recheck` ms (RECHECK_MS where unsaid) until its block is final. Check receipt while it is
 * in its block with another outcome. A failure before this browser's signature was saved (`kept`
 * false) ends Failed with its words, and Try again leads to its review again (`onUnsent`), with
 * Change RPC where the endpoint stopped it. A refusal after it ends Failed with its words. Try again leads back: after any failure where it leads to a new payment (`onAgain`, the
 * proposer's form), after that refusal alone where it leads back to the review (`onRefused`). A
 * post that failed is held to send again, as the same bytes, unless the relayer's queue turns out
 * to hold this browser's vote (`held`): then it counts as posted; a fully signed one nobody handed
 * in is held to hand in (`handIn`). Once Paid, or Failed on chain, Transaction details opens
 * `details`: its Activity lists it then (lib/team-send.ts, keepRun). One the relayer refuses at its signed fee
 * (FeeMovedError) isn't held to send again: Review again (`renew`) opens a new review of it, which
 * needs its own hold. */
export function TeamResult(props: {
  env: Env
  chain: number
  home: string
  own: OwnAccounts
  review: Pick<SendReview, 'to' | 'amount' | 'decimals' | 'unit' | 'sends'>
  hash: Hex
  /** the route of its details, as a row of Activity opens them (lib/activity.ts, detailPage) */
  details?: string
  start?: (step: Step) => Promise<unknown>
  standing: () => Promise<TeamStanding>
  handIn: (step: Step) => Promise<unknown>
  held?: () => Promise<boolean>
  /** whether this browser's signature of it is saved, where the hold signs it */
  kept?: () => Promise<boolean>
  onUnsent?: () => void
  recheck?: number
  onAgain?: () => void
  onRefused?: () => void
  /** reads the payment for a new review, where the relayer no longer takes it at its signed fee:
   * signs nothing */
  renew?: (step: Step) => Promise<void>
}) {
  const { env, chain, review } = props
  const [at, setAt] = useState<ReturnType<typeof shown>>({ phase: review.sends === false ? 'signatures' : 'sending', hash: null })
  const [posted, setPosted] = useState(!props.start)
  const [refused, setRefused] = useState(false)
  // it failed before this browser's signature was saved: nothing was sent
  const [never, setNever] = useState(false)
  // the relayer refused the signed fee: signed and posted, but sending it again gives the same answer
  const [moved, setMoved] = useState(false)
  const [name, setName] = useState<string | null>(null)
  const act = useAction()
  const live = useRef(true)
  useEffect(
    () => () => {
      live.current = false
    },
    [],
  )
  /** Whether `s` means the transaction is already past posting (handed in, in a block, paid, or
   * its nonce used on chain). */
  const onItsWay = (s: TeamStanding) => s.phase !== 'signatures' && s.phase !== 'ready'
  const follow = async () => {
    const s = await props.standing()
    if (live.current) setAt(shown(s))
  }
  /** the hold's run; `said`: its steps shown, where it is held again on this screen */
  const post = (said: boolean) =>
    act.run(async (step) => {
      if (said) {
        let s: TeamStanding | null = null
        try {
          s = await props.standing()
        } catch (e) {
          if (!(e instanceof RelayerStandingError)) throw e
        }
        if (!live.current) return
        if (s && onItsWay(s)) {
          setPosted(true)
          setAt(shown(s))
          return
        }
      }
      try {
        await props.start!(said ? step : () => {})
      } catch (e) {
        // not saved, so not sent either; where that read fails it may be, and stays here
        const unsent = !!props.onUnsent && !!props.kept && !(await props.kept().catch(() => true))
        if (!live.current) return
        if (unsent) {
          setNever(true)
          setAt({ phase: 'failed', hash: null, why: unsentWords(failedWords(e)) })
          return
        }
        if (e instanceof FeeMovedError) setMoved(true)
        else {
          // refused by the relayer's queue: Failed, in the refusal's words
          if (!(e instanceof Refused)) throw e
          setRefused(true)
          setAt({ phase: 'failed', hash: null, why: short(e) })
          return
        }
      }
      if (live.current) setPosted(true)
      await follow()
    })
  const handIn = () =>
    act.run(async (step) => {
      await props.handIn(step).catch((e: unknown) => {
        if (!(e instanceof FeeMovedError)) throw e
        if (live.current) setMoved(true)
      })
      await follow()
    })
  useEffect(() => {
    addressBook(env.db)
      .catch(() => [])
      .then((book) => {
        if (live.current) setName(resultName(review.to, props.own, book))
      })
    if (props.start) void post(false)
    else void follow().catch((e: unknown) => live.current && act.setError(short(e)))
  }, [])
  const recheck = useRef<(active: () => boolean) => Promise<void>>(async () => {})
  recheck.current = async (active) => {
    const s = await props.standing()
    if (!active()) return
    if (posted) {
      if (onItsWay(s)) act.setError(null)
      setAt(shown(s))
    } else if (onItsWay(s) || ((await props.held?.()) && active())) {
      setPosted(true)
      act.setError(null)
      setAt(shown(s))
    }
  }
  const lost = !posted && !!act.error
  const stuck = moved && !!at.ready
  const { renew } = props
  useEffect(() => {
    if ((!posted && !lost) || (at.phase === 'paid' && !at.settling) || at.phase === 'failed') return
    let active = true
    const timer = setInterval(() => void recheck.current(() => active && live.current).catch(() => {}), props.recheck ?? RECHECK_MS)
    return () => {
      active = false
      clearInterval(timer)
    }
  }, [posted, lost, at.phase, at.settling, props.recheck])
  return (
    <SendResult
      phase={at.phase}
      amount={{ value: review.amount, decimals: review.decimals, unit: review.unit }}
      to={review.to}
      name={name}
      chain={chain}
      hash={at.hash}
      safeTxHash={props.hash}
      block={at.block}
      settling={at.settling}
      why={at.why}
      signatures={at.signatures}
      unsent={at.ready}
      behind={at.behind}
      relayed
      signing={!!props.kept && !posted && !act.error}
      home={props.home}
      details={at.phase === 'paid' || (at.phase === 'failed' && at.hash) ? props.details : undefined}
      busy={act.busy}
      onCheck={posted && at.phase === 'included' ? () => void act.run(follow) : undefined}
      onResend={!posted && act.error ? () => void post(true) : at.ready && !stuck ? () => void handIn() : undefined}
      onReview={stuck && renew ? () => void act.run(renew) : undefined}
      onAgain={never ? props.onUnsent : (props.onAgain ?? (refused ? props.onRefused : undefined))}
      changeRpc={never && !!at.why && aboutEndpoint(at.why) && !flatTestnets()}
    >
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error ?? (stuck ? (renew ? TEAM_TEXTS.again : TEAM_TEXTS.moved) : at.ready ? (at.why ?? null) : null)} />
    </SendResult>
  )
}

/** Send at /safe/{chain}/{safe}/send… for a team Safe in the wallet (screens/wallet-shell.tsx):
 * its list, or its form on a token, through the team port; from the hold on, the result over it. */
export function TeamSend(props: { wallet: FlatAccount; chain: number; safe: Address; rest: string[] }) {
  const app = useApp()
  const { own, error: ownError, retry: retryOwn } = useJoinedOwnState()
  const reviews = useRef(new Map<string, TeamProposal>()).current
  const [sent, setSent] = useState<Proposed | null>(null)
  // a fresh review of a payment that never left
  const [again, setAgain] = useState(0)
  // a payment after a failed one starts on a form of its own
  const [n, setN] = useState(0)
  const [renewed, setRenewed] = useState<TeamProposal | null>(null)
  const home = `/safe/${props.chain}/${props.safe}`
  if (!own)
    return ownError ? (
      <Screen title={SEND_TEXTS.title} back={home}>
        <ErrorLine error={ownError} />
        <button type="button" class="btn btn--secondary" data-testid="try-again" onClick={retryOwn}>
          Try again
        </button>
      </Screen>
    ) : null
  const route = sendRoute(props.rest)
  const port = teamPort(app.env, { wallet: props.wallet, chain: props.chain, safe: props.safe, own }, reviews, setSent)
  let over: ComponentChildren
  if (sent) {
    const { proposal } = sent
    const { env } = app
    const act = teamActions(env, props.chain, props.safe, proposal.owner)
    if (renewed) return <AgainReview p={renewed} transfer={sent.review} act={act} own={own} back={port.paths.home} details={(hash) => detailPage(props.chain, props.safe, props.chain, hash)} />
    over = (
      <TeamResult
        env={env}
        chain={props.chain}
        home={port.paths.home}
        own={own}
        review={sent.review}
        hash={proposal.hash}
        details={detailPage(props.chain, props.safe, props.chain, proposal.hash)}
        start={async (step) => {
          await proposeTeam(env, await connectFlat(), proposal, step)
          forgetWaits(env.db)
        }}
        standing={async () => teamStanding(env, await connectFlat(), props.safe, proposal.tx, proposal.hash)}
        handIn={(step) => sendTeam(env, props.chain, props.safe, proposal.hash, step)}
        held={() => relayerHoldsVote(env, props.chain, props.safe, proposal.owner, proposal.hash)}
        kept={() => keepsVote(env, props.chain, props.safe, proposal.hash)}
        onUnsent={() => {
          setSent(null)
          setAgain(again + 1)
        }}
        onAgain={() => {
          setSent(null)
          setN(n + 1)
        }}
        renew={async (step) => setRenewed(await act.renew!(proposal.tx, step))}
      />
    )
  }
  return <Send key={n} port={port} token={route.token} over={over} again={again} />
}

/** A queued transaction's Sign and Send on its review (transaction.tsx), as the wallet's signer
 * `owner`: this browser's vote posted, handed in where it completes the threshold; why it refuses a
 * vote (teamSelfCall); and where it stands. The switcher's count is read afresh after each. */
export function teamActions(env: Env, chain: number, safe: Address, owner: Address): TxActions {
  return {
    async sign(hash, step) {
      await signTeam(env, await connectFlat(), safe, owner, hash, step)
      forgetWaits(env.db)
    },
    async send(hash, step) {
      await sendTeam(env, chain, safe, hash, step)
      forgetWaits(env.db)
    },
    async renew(tx, step) {
      step(CHECKING)
      return reviewAgain(env, await connectFlat(), safe, tx)
    },
    async propose(p, step) {
      await proposeTeam(env, await connectFlat(), p, step)
      forgetWaits(env.db)
    },
    held: (hash) => relayerHoldsVote(env, chain, safe, owner, hash),
    kept: (hash) => keepsVote(env, chain, safe, hash),
    refusal: (tx) => teamSelfCall(tx, safe),
    standing: async (tx, hash) => teamStanding(env, await connectFlat(), safe, tx, hash),
  }
}
