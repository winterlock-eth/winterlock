// Transaction review, gated on a locally recomputed SafeTx hash. Read-only, but where the host
// gives actions (TxActions: the wallet's on a team Safe, screens/team-send.tsx): Sign while it waits
// for signatures and this browser's doesn't count yet, or in its place why the host doesn't sign it,
// Send once fully signed and not handed in, and where it stands once handed in or its nonce is used. Its title says what it does; the
// recipient and the signers are named as Activity names a party (usePartyNames), a signer also by
// its Winterlock Wallet's name in the address book; the SafeTx hash is under Details.
import { useEffect, useRef, useState } from 'preact/hooks'
import { type Address, isAddress, isAddressEqual } from 'viem'
import { posterUnits } from '../lib/amounts'
import { short } from '../lib/chain'
import { useApp } from '../app'
import type { Hex } from '../lib/db'
import { type Collected, type Step, collect, listingHash, safeTxHash } from '../lib/flows'
import { type Away, queuesFor, transaction } from '../lib/queues'
import { type SignatureView, signatureView } from '../lib/queue-view'
import { type Decoded, type SafeTx, allowedTokensOf, decode, fromService, mostPaid, tokensOf } from '../lib/safe'
import { soloSafe } from '../lib/solo'
import { shortAddress } from '../lib/wallet-view'
import type { TeamStanding } from '../lib/team-send'
import { suppliesIn } from '../lib/approvals'
import type { ServiceTx } from '../lib/service'
import { ListWarning, useListHits } from './warning-lists'
import { targetsOf } from '../lib/warning-lists'
import { Amount, ErrorLine, HoldButton, PicAddr, Progress, Screen, ScreenFoot, useAction } from '../ui'
import { usePartyNames } from './activity'
import type { Tokens } from './approvals'
import { ReadableBlock, useReadable } from './readable'
import { Describe, FieldsDiffer, NotAtService, QueuesAway, TxDetails, useSafeService, useTokens } from './safe-shared'
import { RESULT_TEXTS } from './send-result'
import { RECHECK_MS } from './wallet-send'

/** What the review can do where its host signs: this browser's signature, posted (and handed in
 * where it completes the threshold); a hand-in; why it doesn't sign `tx` at all, or null; where it
 * stands. */
export interface TxActions {
  sign(hash: Hex, step: Step): Promise<void>
  send(hash: Hex, step: Step): Promise<void>
  refusal(tx: SafeTx): string | null
  standing(tx: SafeTx, hash: Hex): Promise<TeamStanding>
}

export const TX_TEXTS = {
  title: 'Transaction',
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
  sending: `${RESULT_TEXTS.sending}: the relayer has it.`,
  /** handed in behind the Safe's earlier transaction at `nonce` */
  sendingBehind: (nonce: bigint) => `${RESULT_TEXTS.sending}: the relayer has it. ${RESULT_TEXTS.sendingBehind(nonce)}`,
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

/** Where it stands in words, once it is handed in or its nonce is used; nothing while it waits. */
function standingWords(s: TeamStanding): string | null {
  if (s.phase === 'sending') return s.behind !== undefined ? TX_TEXTS.sendingBehind(s.behind) : TX_TEXTS.sending
  if (s.phase === 'included') return RESULT_TEXTS.inBlock(s.block)
  if (s.phase === 'paid') return RESULT_TEXTS.paid
  if (s.phase === 'failed') return `${RESULT_TEXTS.failed}. ${s.why}`
  return s.phase === 'ready' ? (s.why ?? null) : null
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
  // the names the member's records give a party (Activity's): own accounts, the address book
  const partyNames = usePartyNames(props.chain, [])
  const nameOf = (a: Address) => partyNames(a, props.chain)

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

  return (
    <Screen title={shown ? txTitle(decoding.decoded, tokens, (a) => nameOf(a)?.name ?? ens(a)) : TX_TEXTS.title} back={`/safe/${props.home ?? props.chain}/${props.safe}`}>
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
      {hashOk &&
        views?.map((v, i) => {
          const name = signerName(v, (a) => nameOf(a)?.name)
          const who = name ? <strong>{name}</strong> : isAddress(v.shown) ? <PicAddr value={v.shown} /> : <code>{v.shown}</code>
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
            <HoldButton label={TX_TEXTS.sign} testid="hold-sign" onDone={() => run(props.act!.sign)} />
          ) : (
            <HoldButton label={TX_TEXTS.send} testid="hold-hand-in" onDone={() => run(props.act!.send)} />
          )}
        </ScreenFoot>
      )}
    </Screen>
  )
}
