// Send on a team Safe in the wallet (#275, S6): our Send (screens/send.tsx) through a team port, as
// flat-send.tsx is the wallet's own Safe's (W2). The review is the wallet's transfer checks at the
// Safe's next free nonce, quoted with no signers named (lib/team-send.ts); the hold proposes it:
// this browser's vote, sealed, posted to the relayer's queue. Then our result screen follows it:
// Waiting for signatures with its count, Sending once the signer who completed it handed it in, in
// its block, Paid; Failed where another transaction used its nonce. A post whose answer was lost
// goes again from there as the same bytes. A queued transaction's Sign and Send, on its review
// (transaction.tsx), are the same library's (teamActions).

import { useEffect, useRef, useState } from 'preact/hooks'
import { type Address, type Hex, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { shownName } from '../lib/account-networks'
import { exactUnits } from '../lib/amounts'
import type { FlatAccount } from '../lib/flat-owner'
import { connectFlat } from '../lib/flat-owner'
import { listedToken } from '../lib/flat-tokens'
import type { Env } from '../lib/flows'
import { quotesFor } from '../lib/prices'
import { addressBook } from '../lib/recipient-book'
import type { OwnAccounts } from '../lib/recipients'
import { TEXTS as MAX_TEXTS } from '../lib/send-max'
import type { SendPort, SendReview } from '../lib/send-port'
import { sendList, sendPick } from '../lib/send-routes'
import { type TeamProposal, type TeamStanding, proposeTeam, reviewTeamTransfer, sendTeam, signTeam, teamSelfCall, teamStanding } from '../lib/team-send'
import { ErrorLine, Progress, useAction } from '../ui'
import { TEXTS as FLAT_TEXTS, keyOf, safeRows, safeToken, sendReviewOf, withChecks } from './flat-send'
import { Send, sendRoute } from './send'
import { type ResultPhase, SendResult } from './send-result'
import { useJoinedOwn } from './switcher'
import type { TxActions } from './transaction'
import { RECHECK_MS } from './wallet-send'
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
    // Max of ETH: the relayer's fee, in ETH, comes out of it; asked again where it rose meanwhile
    const balance = await local.client.getBalance({ address: safe })
    for (let i = 0; i < 2; i++) {
      const fee = (await review(exactUnits(1n, 18))).quote.total
      const left = balance - fee
      if (left <= 0n) throw new Error(MAX_TEXTS.noRoom('ETH'))
      const p = await review(exactUnits(left, 18))
      if (left + p.quote.total <= balance) return { p, less: true }
    }
    throw new Error(MAX_TEXTS.moved)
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
      step(FLAT_TEXTS.checking)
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
function shown(s: TeamStanding): { phase: ResultPhase; hash: Hex | null; block?: bigint; why?: string; signatures?: { have: number; of: number }; ready?: true; behind?: bigint } {
  switch (s.phase) {
    case 'signatures':
      return { phase: 'signatures', hash: null, signatures: { have: s.have, of: s.of } }
    case 'ready':
      return { phase: 'signatures', hash: null, signatures: { have: s.have, of: s.of }, why: s.why, ready: true }
    case 'sending':
      return { phase: 'sending', hash: null, behind: s.behind }
    case 'included':
      return { phase: 'included', hash: s.transaction, block: s.block }
    case 'paid':
      return { phase: 'paid', hash: s.transaction }
    case 'failed':
      return { phase: 'failed', hash: s.transaction ?? null, why: s.why }
  }
}

/** Our result screen over a team Safe's proposal (`sent`): posted first, Waiting for signatures as
 * it counts them, then Sending, in its block, Paid or Failed, read again every RECHECK_MS. A post
 * that failed is held to send again, as the same bytes; a fully signed one nobody handed in is held
 * to hand in. */
export function TeamResult(props: { env: Env; sent: Proposed; chain: number; safe: Address; home: string; own: OwnAccounts; onAgain: () => void }) {
  const { env, chain, safe } = props
  const { review, proposal } = props.sent
  const [at, setAt] = useState<ReturnType<typeof shown>>({ phase: 'signatures', hash: null, signatures: { have: 0, of: proposal.threshold } })
  const [posted, setPosted] = useState(false)
  const [name, setName] = useState<string | null>(null)
  const act = useAction()
  const live = useRef(true)
  useEffect(
    () => () => {
      live.current = false
    },
    [],
  )
  const follow = async () => {
    const s = await teamStanding(env, await connectFlat(), safe, proposal.tx, proposal.hash)
    if (live.current) setAt(shown(s))
  }
  const post = () =>
    act.run(async (step) => {
      await proposeTeam(env, await connectFlat(), proposal, step)
      forgetWaits(env.db)
      if (live.current) setPosted(true)
      await follow()
    })
  const handIn = () =>
    act.run(async (step) => {
      await sendTeam(env, chain, safe, proposal.hash, step)
      await follow()
    })
  useEffect(() => {
    addressBook(env.db)
      .catch(() => [])
      .then((book) => {
        const own = props.own.accounts.find((a) => a.name && isAddressEqual(a.address, review.to))
        if (live.current) setName(book.find((e) => isAddressEqual(e.address, review.to))?.name ?? own?.name ?? null)
      })
    void post()
  }, [])
  const recheck = useRef(follow)
  recheck.current = follow
  useEffect(() => {
    if (!posted || at.phase === 'paid' || at.phase === 'failed') return
    const timer = setInterval(() => void recheck.current().catch(() => {}), RECHECK_MS)
    return () => clearInterval(timer)
  }, [posted, at.phase])
  return (
    <SendResult
      phase={at.phase}
      amount={{ value: review.amount, decimals: review.decimals, unit: review.unit }}
      to={review.to}
      name={name}
      chain={chain}
      hash={at.hash}
      safeTxHash={proposal.hash}
      block={at.block}
      why={at.why}
      signatures={at.signatures}
      behind={at.behind}
      home={props.home}
      busy={act.busy}
      onCheck={posted && (at.phase === 'sending' || at.phase === 'included') ? () => void act.run(follow) : undefined}
      onResend={!posted && act.error ? () => void post() : at.ready ? () => void handIn() : undefined}
      onAgain={props.onAgain}
    >
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error ?? (at.ready ? (at.why ?? null) : null)} />
    </SendResult>
  )
}

/** Send at /safe/{chain}/{safe}/send… for a team Safe in the wallet (screens/wallet-shell.tsx):
 * its list, or its form on a token, through the team port; after the hold, the result. */
export function TeamSend(props: { wallet: FlatAccount; chain: number; safe: Address; rest: string[] }) {
  const app = useApp()
  const own = useJoinedOwn()
  const reviews = useRef(new Map<string, TeamProposal>()).current
  const [sent, setSent] = useState<Proposed | null>(null)
  if (!own) return null
  const route = sendRoute(props.rest)
  const port = teamPort(app.env, { wallet: props.wallet, chain: props.chain, safe: props.safe, own }, reviews, setSent)
  if (sent) return <TeamResult env={app.env} sent={sent} chain={props.chain} safe={props.safe} home={port.paths.home} own={own} onAgain={() => setSent(null)} />
  return <Send port={port} token={route.token} />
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
    refusal: (tx) => teamSelfCall(tx, safe),
    standing: async (tx, hash) => teamStanding(env, await connectFlat(), safe, tx, hash),
  }
}
