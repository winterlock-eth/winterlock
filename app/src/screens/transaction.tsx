// Transaction review, gated on a locally recomputed SafeTx hash. Read-only, but where the host
// gives actions (TxActions: the wallet's on a team Safe, screens/team-send.tsx): Sign while it waits
// for signatures and this browser's doesn't count yet, or in its place why the host doesn't sign it,
// Send once fully signed and not handed in, and where it stands once handed in or its nonce is used. Its title says what it does; the
// recipient and the signers are named as Activity names a party (usePartyNames), a signer also by
// its Winterlock Wallet's name in the address book; the SafeTx hash is under Details. Where the host
// signs, a plain transfer is reviewed as Send's review shows a payment (TransferReview), and once on
// its way it shows as the payment's result screen does (screens/team-send.tsx, TeamResult).
import type { ComponentChildren } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import { type Address, isAddress, isAddressEqual } from 'viem'
import { shownName } from '../lib/account-networks'
import { type Quotes, quotesFor } from '../lib/prices'
import { type OwnAccounts, isOwnWallet, needsHold } from '../lib/recipients'
import { SEND_HOLD } from '../lib/send-hold'
import type { SendReview } from '../lib/send-port'
import { posterUnits } from '../lib/amounts'
import { short } from '../lib/chain'
import { useApp } from '../app'
import type { Hex } from '../lib/db'
import { type Collected, type Step, collect, listingHash, safeTxHash } from '../lib/flows'
import { type Away, queuesFor, transaction } from '../lib/queues'
import { type SignatureView, signatureView } from '../lib/queue-view'
import { type PartyName, detailPage } from '../lib/activity'
import { type Decoded, type SafeTx, allowedTokensOf, decode, fromService, mostPaid, tokensOf } from '../lib/safe'
import { soloSafe } from '../lib/solo'
import { shortAddress } from '../lib/wallet-view'
import { TEAM_TEXTS, type TeamProposal, type TeamStanding } from '../lib/team-send'
import { suppliesIn } from '../lib/approvals'
import type { ServiceTx } from '../lib/service'
import { ListWarning, useListHits } from './warning-lists'
import { targetsOf } from '../lib/warning-lists'
import { Amount, ErrorLine, HoldButton, Panel, PicAddr, Progress, Screen, ScreenFoot, useAction } from '../ui'
import { withChecks } from './flat-send'
import { OwnAccountsContext, RecipientNotes, useContractElsewhere } from './recipients'
import { ReviewDetails, ReviewFee, ReviewFolds, ReviewSummary, SEND_TEXTS, holdLabel } from './send'
import { useJoinedOwnState } from './switcher'
import { TEAM_SEND_TEXTS, TeamResult } from './team-send'
import { usePartyNames } from './activity'
import type { Tokens } from './approvals'
import { ReadableBlock, useReadable } from './readable'
import { Describe, FieldsDiffer, NotAtService, QueuesAway, TxDetails, useSafeService, useTokens } from './safe-shared'
import { RESULT_TEXTS } from './send-result'
import { CHECKING, RECHECK_MS } from './wallet-send'

/** What the review can do where its host signs: this browser's signature, posted (and handed in
 * where it completes the threshold); a hand-in; why it doesn't sign `tx` at all, or null; where it
 * stands. */
export interface TxActions {
  sign(hash: Hex, step: Step): Promise<void>
  send(hash: Hex, step: Step): Promise<void>
  /** whether the relayer's queue holds this browser's signature of it */
  held?(hash: Hex): Promise<boolean>
  /** whether this browser's signature of it is saved: where it isn't, nothing was signed or sent */
  kept?(hash: Hex): Promise<boolean>
  /** a new review of `tx` at today's fee, the same call at the same nonce: signs nothing */
  renew?(tx: SafeTx, step: Step): Promise<TeamProposal>
  /** signs and posts such a new review, once held */
  propose?(p: TeamProposal, step: Step): Promise<void>
  refusal(tx: SafeTx): string | null
  standing(tx: SafeTx, hash: Hex): Promise<TeamStanding>
  /** how often the result screen reads where it stands while it waits, in ms: RECHECK_MS where
   * unsaid (the play page's stand-in: faster) */
  recheck?: number
}

export const TX_TEXTS = {
  title: 'Transaction',
  /** while its reads run, where the host signs */
  opening: 'Opening…',
  /** the title of a transfer: what it sends and to whom */
  sendTitle: (amount: string, to: string) => `Send ${amount} to ${to}`,
  /** under Details */
  hash: 'Safe transaction hash',
  verified: (n: number, required: number) => `${n} verified signature${n === 1 ? '' : 's'}. ${required} required.`,
  /** a signature that counts, before its signer */
  signedBy: 'Signed by',
  /** one that doesn't, after its signer */
  uncounted: { duplicate: 'a copy, counted once', 'not-checked': 'not checked', 'not-valid': 'not valid' },
  /** the member's own signer */
  you: 'You',
  fee: 'Fee, at most',
  sign: 'Hold to sign',
  send: 'Hold to send',
}

/** The review's title: what it does. A transfer of ETH, or of a token the app knows, says what it
 * sends, as its poster rounds it, and to whom: `name`, the recipient's name where one is known, else
 * its short address. Anything else is a "Transaction". */
export function txTitle(d: Decoded, tokens: Tokens, name: (a: Address) => string | null | undefined): string {
  const to = (a: Address) => name(a) || shortAddress(a)
  if (d.kind === 'eth') return TX_TEXTS.sendTitle(`${posterUnits(d.value, 18, 'up')} ETH`, to(d.to))
  const t = d.kind === 'erc20' ? tokens[d.token.toLowerCase()] : undefined
  if (d.kind === 'erc20' && t) return TX_TEXTS.sendTitle(`${posterUnits(d.amount, t.decimals, 'up')} ${t.symbol}`, to(d.to))
  return TX_TEXTS.title
}

/** A signer as the review names it: "You" for the member's own, else by name where the member's
 * records name its address (`name`), or the Winterlock Wallet it signs for (lib/solo.ts); null where
 * nothing names it. */
export function signerName(v: Pick<SignatureView, 'shown' | 'role'>, name: (a: Address) => string | null | undefined): string | null {
  if (v.role === 'you') return TX_TEXTS.you
  if (!isAddress(v.shown)) return null
  return name(v.shown) || name(soloSafe(v.shown)) || null
}

/** The most its refund pays: in ETH, or in its gas token as the token's own figures give it; in the
 * token's smallest unit, with its address, where they aren't read. */
function Fee(props: { t: SafeTx; tokens: Tokens }) {
  const { t } = props
  const gas = BigInt(t.gasToken) === 0n ? { symbol: 'ETH', decimals: 18 } : props.tokens[t.gasToken.toLowerCase()]
  if (gas) return <Amount value={mostPaid(t)} decimals={gas.decimals} unit={gas.symbol} round="fee" />
  return (
    <>
      {mostPaid(t).toString()} <code>{t.gasToken}</code>
    </>
  )
}

/** Where it stands in words, the payment screen's own (RESULT_TEXTS), once it is handed in or its
 * nonce is used; nothing while it waits. */
function standingWords(s: TeamStanding): string | null {
  if (s.phase === 'sending') return s.behind !== undefined ? `${RESULT_TEXTS.sending}. ${RESULT_TEXTS.sendingBehind(s.behind)}` : `${s.sent ? RESULT_TEXTS.sent : RESULT_TEXTS.sending}. ${RESULT_TEXTS.sendingNote}`
  if (s.phase === 'included') return s.ok ? `${RESULT_TEXTS.paid}. ${RESULT_TEXTS.settling}` : RESULT_TEXTS.inBlock(s.block)
  if (s.phase === 'paid') return RESULT_TEXTS.paid
  if (s.phase === 'failed') return `${RESULT_TEXTS.failed}. ${s.why}`
  return s.phase === 'ready' ? (s.why ?? null) : null
}

/** What a plain transfer sends and to whom, as Send's review shows it. */
type Transfer = Pick<SendReview, 'to' | 'token' | 'amount' | 'decimals' | 'unit'>

/** `t` (decoded `d`, with its decoding's `warnings`) as Send's review shows a payment: ETH, or a
 * token whose figures were read, by a plain call, its refund in ETH to a named receiver or none
 * (no warning); null for anything else, which keeps this review's own look. */
export function sendable(t: SafeTx, d: Decoded, warnings: string[], tokens: Tokens): Transfer | null {
  if (t.operation !== 0 || warnings.length) return null
  if (d.kind === 'eth') return { to: d.to, amount: d.value, decimals: 18, unit: 'ETH' }
  const token = d.kind === 'erc20' ? tokens[d.token.toLowerCase()] : undefined
  return d.kind === 'erc20' && token ? { to: d.to, token: d.token, amount: d.amount, decimals: token.decimals, unit: token.symbol } : null
}

/** The signatures as the review lists them: "Signed by" and the signer where it counts, else the
 * signer and why not. */
function SignatureLines(props: { views: SignatureView[]; name: (a: Address) => string | null | undefined }) {
  return (
    <>
      {props.views.map((v, i) => {
        const name = signerName(v, props.name)
        const who = name ? <strong>{name}</strong> : isAddress(v.shown) ? <PicAddr value={v.shown} copy /> : <code>{v.shown}</code>
        return (
          <p key={i} data-testid="tx-signature" data-verdict={v.verdict} data-address={v.shown}>
            {v.verdict === 'counts' ? (
              <>
                {TX_TEXTS.signedBy} {who}
              </>
            ) : (
              <>
                {who} · {TX_TEXTS.uncounted[v.verdict]}
              </>
            )}
            {v.forged && ' · Invalid signature attributed to an owner'}
          </p>
        )
      })}
    </>
  )
}

/** A team Safe's queued transfer (`transfer`, of `tx`, SafeTx hash `hash`) where the host signs,
 * as Send's review shows the wallet's own payment (screens/send.tsx): the summary with the name the
 * person's records give the recipient (`name`) over its address, the recipient checks and the
 * warning lists' entries, the fee, Details with the Safe transaction hash; then what a shared Safe
 * adds: the queue's own lines (`children`) and its signatures, `have` of `of`. The hold (`hold`):
 * "Hold to sign", or "Hold to sign and send" where this browser's signature completes it (Q248);
 * "Hold to send" to hand in one fully signed. After the hold, the payment's result screen
 * (TeamResult), Transaction details opening `details` once Paid; back here, read afresh (`onAgain`),
 * with why where it failed before this browser's signature was saved, or by a refusal's Try again. */
function TransferReview(props: {
  chain: number
  safe: Address
  hash: Hex
  tx: SafeTx
  transfer: Transfer
  have: number
  of: number
  hold: 'sign' | 'send' | null
  act: TxActions
  back: string
  /** the route of the details of the transaction with this SafeTx hash */
  details: (hash: Hex) => string
  own: OwnAccounts
  name: PartyName | null
  signatures: ComponentChildren
  children?: ComponentChildren
  onAgain: () => void
}) {
  const app = useApp()
  const { chain, act, transfer, tx } = props
  const [review, setReview] = useState<SendReview | null>(null)
  const [quotes, setQuotes] = useState<Quotes | null>(null)
  const [held, setHeld] = useState<'sign' | 'send' | null>(null)
  const [renewed, setRenewed] = useState<TeamProposal | null>(null)
  const [unsent, setUnsent] = useState<string | null>(null)
  const load = useAction()
  useEffect(() => {
    quotesFor(app.env.db, chain).then(setQuotes, () => setQuotes(null))
    const fee = tx.gasPrice > 0n ? { total: mostPaid(tx), coin: 'ETH' as const, receiver: tx.refundReceiver } : null
    // the hold sends it too where this browser's signature completes it, or hands it in
    const sends = props.hold === 'send' || props.have + 1 >= props.of
    void load.run(async (step) => {
      step(CHECKING)
      setReview(await withChecks(app.env, { chain, safe: props.safe, own: props.own }, { ...transfer, nonce: Number(tx.nonce), fee, less: false, key: TEAM_SEND_TEXTS.key, sends }))
    })
  }, [])
  const elsewhere = useContractElsewhere(chain, isOwnWallet(props.own, transfer.to) ? null : transfer.to)
  const { renew } = act
  if (renewed) return <AgainReview p={renewed} transfer={transfer} act={act} own={props.own} back={props.back} details={props.details} />
  if (held && review)
    return (
      <TeamResult
        env={app.env}
        chain={chain}
        home={props.back}
        own={props.own}
        review={review}
        hash={props.hash}
        details={props.details(props.hash)}
        start={(step) => (held === 'sign' ? act.sign : act.send)(props.hash, step)}
        standing={() => act.standing(tx, props.hash)}
        handIn={(step) => act.send(props.hash, step)}
        held={held === 'sign' ? async () => (await act.held?.(props.hash)) ?? false : undefined}
        kept={held === 'sign' && act.kept ? () => act.kept!(props.hash) : undefined}
        onUnsent={(why) => {
          setUnsent(why)
          setHeld(null)
          props.onAgain()
        }}
        recheck={act.recheck}
        onRefused={() => {
          setHeld(null)
          props.onAgain()
        }}
        renew={renew && (async (step) => setRenewed(await renew(tx, step)))}
      />
    )
  // a warning stands: the hold says "anyway", in the danger tone, as Send's does
  const warned = !!review && needsHold(review.check, review.listed.length > 0)
  const rowName = props.name ? { name: props.name.name, kind: props.name.from === 'account' ? 'own' : props.name.from } : null
  // with that name over the address, the recipient checks don't say again that it is known; but for the
  // member's own signer contract, which isn't their wallet
  const toSigner = !!props.own.signer && isAddressEqual(props.own.signer, transfer.to)
  const notesCheck = review?.check && rowName && !toSigner ? { ...review.check, known: undefined } : (review?.check ?? null)
  return (
    <Screen title={SEND_TEXTS.titleOf(transfer.unit)} back={props.back} testid="send" data={{ token: transfer.token ?? 'native' }}>
      <OwnAccountsContext.Provider value={props.own}>
        {!review ? (
          <>
            <Progress step={load.step} started={load.started} />
            <ErrorLine error={load.error} />
          </>
        ) : (
          <Panel title={SEND_TEXTS.check} testid="send-review" class="send-review">
            <ReviewSummary review={review} chain={chain} network={shownName(chain)} name={rowName} toWallet={isOwnWallet(props.own, review.to)} elsewhere={elsewhere} />
            {review.listed.length > 0 && <ListWarning hits={review.listed} onAllowed={(h) => setReview({ ...review, listed: review.listed.filter((x) => x !== h) })} />}
            <RecipientNotes check={notesCheck} away={review.checkAway ?? null} what={review.token ? 'tokens' : 'ETH'} listed={review.listed.length > 0} />
            <div class="tx-receipt">
              <ReviewFee review={review} chain={chain} quotes={quotes} wallet={false} />
              {props.children}
              <div class="t-small" data-testid="tx-signatures">
                <p data-testid="tx-verified">{RESULT_TEXTS.signaturesNote(props.have, props.of)}</p>
                {props.signatures}
              </div>
              <ReviewFolds>
                <ReviewDetails review={review}>
                  <dt>{TX_TEXTS.hash}</dt>
                  <dd>
                    <code data-testid="tx-hash" style={{ overflowWrap: 'anywhere' }}>
                      {props.hash}
                    </code>
                  </dd>
                </ReviewDetails>
              </ReviewFolds>
            </div>
            {props.hold && (
              <ScreenFoot testid="send-foot">
                {/* in the foot, so it is seen beside the hold on a short panel too */}
                <ErrorLine error={unsent && SEND_TEXTS.unsent(unsent)} />
                {props.hold === 'sign' ? (
                  <HoldButton label={holdLabel(review.sends, warned)} tone={warned ? 'danger' : undefined} testid="hold-send" signs look={SEND_HOLD} onDone={() => setHeld('sign')} />
                ) : (
                  <HoldButton label={TX_TEXTS.send} tone={warned ? 'danger' : undefined} testid="hold-hand-in" signs look={SEND_HOLD} onDone={() => setHeld('send')} />
                )}
              </ScreenFoot>
            )}
          </Panel>
        )}
      </OwnAccountsContext.Provider>
    </Screen>
  )
}

/** The review of `p`, a payment reviewed again at today's fee (lib/team-send.ts, reviewAgain), beside
 * the one signed before, which isn't cancelled: with its new fee, no signature yet, and a hold of its
 * own that signs and posts it. */
export function AgainReview(props: { p: TeamProposal; transfer: Transfer; act: TxActions; own: OwnAccounts; back: string; details: (hash: Hex) => string }) {
  const { p, act } = props
  const nameOf = usePartyNames(p.chain, [{ party: props.transfer.to }])
  return (
    <TransferReview
      key={p.hash}
      chain={p.chain}
      safe={p.safe}
      hash={p.hash}
      tx={p.tx}
      transfer={props.transfer}
      have={0}
      of={p.threshold}
      hold="sign"
      act={{ ...act, sign: (_, step) => act.propose!(p, step) }}
      back={props.back}
      details={props.details}
      own={props.own}
      name={nameOf(props.transfer.to, p.chain)}
      signatures={null}
      onAgain={() => {}}
    >
      <p class="t-small" data-testid="again-note">
        {TEAM_TEXTS.both(p.tx.nonce)}
      </p>
    </TransferReview>
  )
}

/** `home`: the network of the account's Home it was opened from, where that is another (an Activity
 * row on another network, #195): its back step goes there. `act`: the host's Sign and Send. */
export function TxScreen(props: { chain: number; safe: Address; hash: Hex; home?: number; act?: TxActions }) {
  const app = useApp()
  const account = app.safeAccount!
  const [rec, setRec] = useState<ServiceTx | null>(null)
  const [away, setAway] = useState<Away[]>([])
  const [hashOk, setHashOk] = useState<boolean | null>(null)
  const [col, setCol] = useState<Collected | null>(null)
  const [loadError, setLoadError] = useState<string | null>(null)
  const { tokens, want } = useTokens(props.chain)
  const [standing, setStanding] = useState<TeamStanding | null>(null)
  // read again after this browser signs or hands it in
  const [k, setK] = useState(0)
  const action = useAction()
  const { own, error: ownError, retry: retryOwn } = useJoinedOwnState()
  // the names the member's records give a party (Activity's): own accounts, the address book;
  // `signs`: the party as a signer
  const partyNames = usePartyNames(props.chain, [])
  const nameOf = (a: Address, signs?: boolean) => partyNames(a, props.chain, signs)

  useEffect(() => {
    ;(async () => {
      try {
        const got = await transaction(await queuesFor(app.env.db, props.chain), props.hash, listingHash(app.env.core, props.chain, props.safe))
        const r = got.value
        setRec(r)
        setAway(got.away)
        if (r.dataDropped) return
        const t = fromService(r)
        const valid = (await safeTxHash(app.env.core, props.chain, props.safe, t)).toLowerCase() === props.hash.toLowerCase()
        setHashOk(valid)
        if (!valid) return
        // the tokens it moves and its gas token, in one read; the supplies of those it allows (#89)
        const d = decode(t, props.safe).decoded
        want([...tokensOf(d), ...(t.gasPrice > 0n && BigInt(t.gasToken) ? [t.gasToken] : [])], allowedTokensOf(d))
        setCol(await collect(app.env, props.chain, props.safe, props.hash, r))
        if (props.act) setStanding(await props.act.standing(t, props.hash))
      } catch (e) {
        setLoadError(short(e))
      }
    })()
  }, [props.chain, props.safe, props.hash, k])
  // the tokens' supplies, where read: an allowance unlimited in practice is warned of (#89)
  const t = rec && !rec.dataDropped ? fromService(rec) : null
  const decoding = t ? decode(t, props.safe, false, suppliesIn(tokens)) : null
  // what the descriptions and selector lists say of its raw calls, read once: each with its call,
  // and a description or a guess wins over "can't say" (#76, #78)
  const reads = useReadable(props.chain, props.safe, hashOk === true && t ? t : undefined)
  const service = useSafeService(props.chain)
  const listed = useListHits(null, hashOk && decoding ? targetsOf(decoding.decoded) : [])
  const views = col ? col.checked.map((x) => signatureView(x, col.owners, account.owner)) : null
  // while it is on its way, where it stands, read again every RECHECK_MS
  const recheck = useRef(() => {})
  recheck.current = () => {
    if (t && props.act) props.act.standing(t, props.hash).then(setStanding, () => {})
  }
  useEffect(() => {
    if (standing?.phase !== 'sending' && standing?.phase !== 'included') return
    const timer = setInterval(() => recheck.current(), RECHECK_MS)
    return () => clearInterval(timer)
  }, [standing?.phase])
  const signed = !!col?.checked.some((x) => x.counts && x.signer && isAddressEqual(x.signer, account.owner))
  const wouldSign = !!props.act && hashOk && standing?.phase === 'signatures' && !signed
  // the host's refusal shows where the hold would be
  const refused = wouldSign && t ? props.act!.refusal(t) : null
  const canSign = wouldSign && !refused
  const canSend = !!props.act && hashOk && standing?.phase === 'ready'
  const run = (f: (hash: Hex, step: Step) => Promise<void>) =>
    void action.run(async (step) => {
      await f(props.hash, step)
      setK((n) => n + 1)
    })
  const words = standing && standingWords(standing)
  // where it waits in the queues: said while it waits for signatures or to be handed in, not after
  const waits = !props.act || standing?.phase === 'signatures' || standing?.phase === 'ready'
  const shown = hashOk && decoding && t && rec
  const ens = (a: Address) => reads?.ctx.names[a.toLowerCase()]
  const back = `/safe/${props.home ?? props.chain}/${props.safe}`
  const details = (hash: Hex) => detailPage(props.home ?? props.chain, props.safe, props.chain, hash)
  // a plain transfer where the host signs: Send's review, or the payment's result screen once it is
  // on its way; anything else, and a vote the host refuses, keep this review's own look
  const transfer = props.act && shown && col && standing && own && !refused ? sendable(t, decoding.decoded, decoding.warnings, tokens) : null
  // where the host signs, the review waits for its reads: until then neither this screen's own
  // generic look nor anything else shows, so a payment opens straight on Send's review
  if (props.act && !loadError && !rec?.dataDropped && hashOk !== false && !own && ownError)
    return (
      <Screen title={TX_TEXTS.title} back={back}>
        <ErrorLine error={ownError} />
        <button type="button" class="btn btn--secondary" data-testid="try-again" onClick={retryOwn}>
          Try again
        </button>
      </Screen>
    )
  if (props.act && !loadError && !rec?.dataDropped && hashOk !== false && !(shown && col && standing && own))
    return (
      <Screen title={TX_TEXTS.title} back={back}>
        <p class="t-muted" data-testid="tx-opening">{TX_TEXTS.opening}</p>
      </Screen>
    )
  if (transfer && props.act && t && rec && col && standing && own) {
    const act = props.act
    const again = () => setK((n) => n + 1)
    if (standing.phase !== 'signatures' && standing.phase !== 'ready')
      return <TeamResult env={app.env} chain={props.chain} home={back} own={own} review={transfer} hash={props.hash} details={details(props.hash)} standing={() => act.standing(t, props.hash)} handIn={(step) => act.send(props.hash, step)} recheck={act.recheck} />
    return (
      <TransferReview
        chain={props.chain}
        safe={props.safe}
        hash={props.hash}
        tx={t}
        transfer={transfer}
        have={col.sigs.length}
        of={col.threshold}
        hold={canSign ? 'sign' : canSend ? 'send' : null}
        act={act}
        back={back}
        details={details}
        own={own}
        name={nameOf(transfer.to)}
        signatures={views && <SignatureLines views={views} name={(a) => nameOf(a, true)?.name} />}
        onAgain={again}
      >
        <FieldsDiffer other={rec.otherFields} panel />
        <QueuesAway away={away} shared={col.threshold > 1} />
      </TransferReview>
    )
  }

  return (
    <Screen title={shown ? txTitle(decoding.decoded, tokens, (a) => nameOf(a)?.name ?? ens(a)) : TX_TEXTS.title} back={back}>
      {(loadError || rec?.dataDropped || hashOk === false) && <code>{props.hash}</code>}
      {loadError && <p class="error">{loadError}</p>}
      {rec?.dataDropped && <p class="error">Missing transaction data.</p>}
      {hashOk === false && <p class="error">The transaction does not match its hash.</p>}
      {hashOk && decoding && t && rec && (
        <>
          <FieldsDiffer other={rec.otherFields} panel />
          <Describe d={decoding.decoded} tokens={tokens} safe={props.safe} reads={reads} warnings lead names={nameOf} />
          <ReadableBlock reads={reads} />
          <ListWarning hits={listed.hits ?? []} onAllowed={listed.refresh} />
          <TxDetails nonce={t.nonce}>
            <dt>{TX_TEXTS.hash}</dt>
            <dd>
              <code data-testid="tx-hash" style={{ overflowWrap: 'anywhere' }}>
                {props.hash}
              </code>
            </dd>
            {t.gasPrice > 0n && (
              <>
                <dt>{TX_TEXTS.fee}</dt>
                <dd data-testid="tx-fee">
                  <Fee t={t} tokens={tokens} />
                </dd>
              </>
            )}
          </TxDetails>
          {waits && <NotAtService held={rec.held ?? []} signatures={views ?? []} service={service} />}
        </>
      )}
      <QueuesAway away={away} shared={(col?.threshold ?? 1) > 1} />
      {hashOk && col && <p data-testid="tx-verified">{TX_TEXTS.verified(col.sigs.length, col.threshold)}</p>}
      {hashOk && views && <SignatureLines views={views} name={(a) => nameOf(a, true)?.name} />}
      {hashOk && words && (
        <p role="status" data-testid="tx-standing" data-phase={standing?.phase}>
          {words}
        </p>
      )}
      {refused && (
        <p class="error" data-testid="tx-refused">
          {refused}
        </p>
      )}
      <ErrorLine error={action.error} />
      {(canSign || canSend || action.busy) && (
        <ScreenFoot testid="tx-foot">
          {action.busy ? (
            <Progress step={action.step} started={action.started} />
          ) : canSign ? (
            <HoldButton label={TX_TEXTS.sign} testid="hold-sign" signs onDone={() => run(props.act!.sign)} />
          ) : (
            <HoldButton label={TX_TEXTS.send} testid="hold-hand-in" signs onDone={() => run(props.act!.send)} />
          )}
        </ScreenFoot>
      )}
    </Screen>
  )
}
