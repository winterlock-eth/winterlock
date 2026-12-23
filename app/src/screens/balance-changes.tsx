// "Balance changes" (estimated on the chain as it is now, its tip says) on each screen that shows a SafeTx before it is
// signed or confirmed: a dapp's request, a new transfer, a transaction waiting for signatures. The
// transaction runs once per quote (per set of its fields) at the chain's configured RPC, and nothing
// else is asked (lib/balance-changes.ts). It only warns: nothing here stops the member from signing.
// The changes and warnings come first, the relayer's fee among the changes; how it was estimated
// and what is listed are in the title's tip (#96). Where the RPC can't run it, the box says so and
// links to Settings' Networks, which says whether an endpoint can (not in the test networks' build,
// which sets each one's RPC: lib/chain.ts, rpcUrlFor), and the screen's signing button says it
// signs without an estimate (onState).

import type { ComponentChildren } from 'preact'
import { useContext, useEffect, useState } from 'preact/hooks'
import type { Address } from 'viem'
import { AppContext } from '../app'
import { type Asset, type EstimateState, type Estimate, type TokenInfo, approvalsIn, assetKey, estimate, hostOf, refundOf, tokensMoved, txKey, withoutEstimate } from '../lib/balance-changes'
import { type Approval, TEXTS as APPROVAL_TEXTS, amountKind, approvalUnlimited, moreThanHeld, suppliesIn, when } from '../lib/approvals'
import { type Ctx, ctxFor, short } from '../lib/chain'
import { chainById } from '../lib/chains'
import { flatTestnets } from '../lib/flat-networks'
import { type SafeTx, formatUnits } from '../lib/safe'
import { Amount, PicAddr, Term } from '../ui'

export const BALANCE_CHANGES_TITLE = 'Balance changes'

/** The panel's sentences that #76 changed, in one place (wl-market reads them). `it`: "your
 * wallet" or "the Safe". */
export const TEXTS = {
  noEstimate: 'no estimate',
  /** neither method answered (data-state="checked", or "not-run" with data-endpoint) */
  endpoint: (chain: string, host: string) => `The RPC endpoint this app uses for ${chain} (${host}) can’t run a transaction ahead of time, so what this one would move isn’t known. Some endpoints can.`,
  /** the words before the link to Settings, beside "no estimate" */
  endpointShort: 'Your RPC endpoint can’t run it ahead of time',
  chooseAnother: ': choose another under ',
  /** the tip of the panel's title: how it is estimated, then what is listed and what isn't
   * (data-testid="balance-changes-listed", #96) */
  titleTip: 'Estimated on the chain as it is now: the chain can change before the transaction executes.',
  howBehind: ' The transactions queued before it are not run first.',
  howListed:
    'Listed: ETH and token transfers, the allowances the transaction’s own calls set, and the most the transaction pays for its sending. Not listed: owner changes, and tokens that change balances without a Transfer event (wrapping and unwrapping WETH are listed).',
  /** the estimate threw (data-state="error") */
  endpointDown: (chain: string, host: string) => `The RPC endpoint this app uses for ${chain} (${host}) didn’t answer, so what this would move isn’t known. Try again, or choose another endpoint under `,
  /** the same where the wallet's chain is its build's (BalanceChanges' `reader`, or the test networks' build): no endpoint to choose */
  endpointDownFixed: (chain: string, host: string) => `The RPC endpoint this app uses for ${chain} (${host}) didn’t answer, so what this would move isn’t known. Try again.`,
  settings: 'Settings, then Networks',
  checkedOk: (it: string) => `It could only check that ${it}’s call doesn’t fail now.`,
  checkedFails: (it: string, reason?: string) => `It could only check whether ${it}’s call fails now: it does${reason ? ` (${reason})` : ''}.`,
  behindChecked: ' The transactions queued before it were not run first.',
  /** the fee's line in the list (data-testid="balance-change-fee") */
  feeToRelayer: 'at most, to the relayer as its fee',
  feeToRefund: 'at most, as the gas refund to',
  token: 'token',
  /** an allowance the transaction's calls set (data-testid="balance-change-allowance", #80): each
   * pair is the words before and after the spender's short address, then the amount, e.g.
   * "Allows 0x1FD721…A056A2 to take: unlimited USDC" */
  allows: ['Allows', 'to take:'],
  allowsMore: ['Allows', 'to take, on top of its allowance:'],
  allowsPermit2: ['Allows', 'to take through Permit2:'],
  lowers: ['Lowers what', 'may take by:'],
  revokes: ['Sets to 0 what', 'may take of'],
  allowsAll: ['Allows', 'to transfer: every item of the collection'],
  withdrawsAll: ['Withdraws the approval of', 'for every item of the collection'],
  unlimited: (symbol: string) => `unlimited ${symbol}`,
  /** more than the token's totalSupply() (#89; data-unlimited-by="supply") */
  practically: (symbol: string) => `practically unlimited ${symbol} (more than all of this token that exists)`,
  until: (date: string) => `, until ${date}`,
  /** after a signing button's label where there is no estimate (signLabel): "Sign and send without an estimate" */
  withoutEstimate: ' without an estimate',
  /** the Safe's call fails on the chain's current state (data-state="fails"). `fee`: the transaction
   * pays one (its line in the list): executed, the Safe still pays it and the nonce is used */
  fails: (reason: string | undefined, fee: boolean) =>
    fee
      ? `This transaction’s call would fail now${reason ? ` (${reason})` : ''}. Executed like this, it would move nothing but the fee.`
      : `This transaction’s call would fail now${reason ? ` (${reason})` : ''}, so it would move no ETH or tokens.`,
  /** it runs and moves nothing; `fee`: but the fee, its line in the list */
  none: (fee: boolean) => (fee ? 'No other ETH or tokens move.' : 'This moves no ETH or tokens.'),
}

/** A signing button's label: it says so when it signs without an estimate (withoutEstimate). */
export function signLabel(label: string, s: EstimateState): string {
  return withoutEstimate(s) ? `${label}${TEXTS.withoutEstimate}` : label
}

const shortAddress = (a: string) => `${a.slice(0, 8)}…${a.slice(-6)}`

/** Runs `estimate` once per quote (`txKey`) and tracks its state, RPC host and moved tokens.
 * Shared by BalanceChanges and SiteTxReview. */
export function useBalanceEstimate(
  chain: number,
  safe: Address,
  tx: SafeTx,
  db: IDBDatabase | null,
  reader?: () => Promise<Ctx>,
  onState?: (s: EstimateState) => void,
  onTokens?: (tokens: Address[]) => void,
) {
  const key = txKey(chain, safe, tx)
  const [est, setEst] = useState<Estimate | null>(null)
  const [error, setError] = useState<string | null>(null)
  const [host, setHost] = useState<string | null>(null)

  useEffect(() => {
    let live = true
    setEst(null)
    setError(null)
    ;(async () => {
      try {
        const ctx = reader ? await reader() : await ctxFor(db!, chain)
        if (live) setHost(hostOf(ctx.rpcUrl))
        const e = await estimate(ctx, safe, tx, db)
        if (live) setEst(e)
      } catch (e) {
        if (live) setError(short(e))
      }
    })()
    return () => {
      live = false
    }
  }, [key])

  const s = est?.simulation
  const state: EstimateState = error ? 'error' : !s ? 'running' : s.kind === 'ran' ? (s.success ? 'ran' : 'fails') : s.kind
  useEffect(() => onState?.(state), [state])
  useEffect(() => onTokens?.(est ? tokensMoved(est) : []), [est])
  return { est, error, host, state }
}

/** An amount as the list shows it, rounded for reading (lib/amounts.ts), exact in its title and
 * data-value: ETH and ERC-20 tokens whose decimals are known; the rest as amountText says. */
export function AmountOf(props: { a: Asset; amount: bigint; tokens: Record<string, TokenInfo>; round: 'up' | 'down' | 'fee' | 'exact' }) {
  const { a, amount } = props
  if (a.kind === 'eth') return <Amount value={amount} decimals={18} unit="ETH" round={props.round} />
  const t = props.tokens[a.token.toLowerCase()] ?? {}
  if (a.kind === 'erc20' && t.decimals !== undefined) return <Amount value={amount} decimals={t.decimals} unit={t.symbol ?? 'tokens'} round={props.round} />
  return <>{amountText(a, amount, props.tokens)}</>
}

/** An amount of an asset as the list shows it: "1.5 USDC", "PUNK #42". */
export function amountText(a: Asset, amount: bigint, tokens: Record<string, TokenInfo>): string {
  if (a.kind === 'eth') return `${formatUnits(amount, 18)} ETH`
  const t = tokens[a.token.toLowerCase()] ?? {}
  if (a.kind === 'erc20') return t.decimals !== undefined ? `${formatUnits(amount, t.decimals)} ${t.symbol ?? 'tokens'}` : `${amount} units of the token`
  if (a.kind === 'erc721') return `${t.symbol ?? 'NFT'} #${a.id}`
  return `${amount} of token #${a.id}`
}

/** The "Balance changes" heading and its tip explaining how the estimate runs and what is listed.
 * Shared by BalanceChanges and SiteTxReview. */
export function BalanceChangesTitle(props: { behind?: boolean }) {
  return (
    <strong>
      <Term
        testid="balance-changes-how"
        tip={
          <>
            {TEXTS.titleTip}
            {props.behind ? TEXTS.howBehind : ''}{' '}
            <span data-testid="balance-changes-listed">{TEXTS.howListed}</span>
          </>
        }
      >
        {BALANCE_CHANGES_TITLE}
      </Term>
    </strong>
  )
}

/** Status messages for an estimate: running, error, used nonce, unsupported RPC, checked-only,
 * call fails, and (when `none` is not false) zero-moves ran. `bar` wraps warnings in `.tx-warn-bar`
 * for Option D's SiteTxReview; default keeps BalanceChanges' release layout unchanged. */
export function EstimateStatusNote(props: {
  state: EstimateState
  est: Estimate | null
  error: string | null
  host: string | null
  chainName: string
  it: string
  fixed?: boolean
  hasFee?: boolean
  feeTo?: 'relayer' | 'refund'
  none?: boolean
  bar?: boolean
}) {
  const { state, est, error, host, chainName, it, fixed, hasFee, feeTo, bar } = props
  const s = est?.simulation
  const endpoint = s?.kind === 'checked' || (s?.kind === 'not-run' && !!s.endpoint)
  const toSettings = (
    <a href="#/settings/networks" class="balance-settings" data-testid="balance-changes-settings">
      {TEXTS.settings}
    </a>
  )
  const wrap = (node: ComponentChildren) => (bar ? <div class="tx-warn-bar">{node}</div> : node)
  return (
    <>
      {state === 'running' && <p class="t-muted t-small">Running it on the chain’s current state…</p>}
      {error &&
        wrap(
          <p class={bar ? undefined : 't-small'} data-testid="balance-changes-not-run" data-endpoint="down">
            {bar ? <strong>Could not estimate balance changes.</strong> : <span class="state-mark state-mark--chip state-mark--pending">{TEXTS.noEstimate}</span>}{' '}
            {fixed || bar ? (
              TEXTS.endpointDownFixed(chainName, host ?? 'the RPC')
            ) : (
              <>
                {TEXTS.endpointDown(chainName, host ?? 'the RPC')}
                {toSettings}.
              </>
            )}
          </p>,
        )}
      {s?.kind === 'used' && wrap(<p class={bar ? undefined : 't-muted t-small'}>Not simulated: nonce {String(s.nonce)} is used already.</p>)}
      {s?.kind === 'not-run' &&
        !s.endpoint &&
        wrap(
          <p class={bar ? undefined : 't-small'} data-testid="balance-changes-not-run">
            {bar ? <strong>Could not estimate balance changes.</strong> : <span class="state-mark state-mark--chip state-mark--pending">{TEXTS.noEstimate}</span>} At {est!.host}: {s.reason}. What it
            would move isn’t known.
          </p>,
        )}
      {endpoint &&
        wrap(
          <p class={bar ? undefined : 't-small'} data-testid="balance-changes-not-run" data-endpoint="no-methods" data-checked={s.kind === 'checked' ? (s.success ? 'passes' : 'fails') : undefined}>
            {bar ? <strong>Could not estimate balance changes.</strong> : <span class="state-mark state-mark--chip state-mark--pending">{TEXTS.noEstimate}</span>}{' '}
            <Term tip={TEXTS.endpoint(chainName, est!.host)}>{TEXTS.endpointShort}</Term>
            {fixed || bar ? (
              '.'
            ) : (
              <>
                {TEXTS.chooseAnother}
                {toSettings}.
              </>
            )}
            {s.kind === 'checked' && (
              <>
                {' '}
                {s.success ? (
                  TEXTS.checkedOk(it)
                ) : (
                  <strong class={bar ? undefined : 'cautionline'} data-testid="balance-changes-fails">
                    {TEXTS.checkedFails(it, s.reason)}
                  </strong>
                )}
                {s.behind ? TEXTS.behindChecked : ''}
              </>
            )}
          </p>,
        )}
      {s?.kind === 'ran' &&
        !s.success &&
        wrap(
          <p class={bar ? undefined : 't-small cautionline'} data-testid="balance-changes-fails" data-fee={feeTo}>
            {bar && (
              <>
                <strong>Call would fail now.</strong>{' '}
              </>
            )}
            {TEXTS.fails(s.reason, !!hasFee)}
          </p>,
        )}
      {props.none !== false && s?.kind === 'ran' && s.success && s.moves.length === 0 && (
        <p class={bar ? 't-small t-muted' : 't-small'} data-testid="balance-changes-none" data-fee={bar ? undefined : feeTo}>
          {TEXTS.none(!!hasFee)}
        </p>
      )}
    </>
  )
}

/** Shared approval analysis (unlimited / supply / aboveHeld / verbs / expiry / amount / attrs)
 * used by both AllowanceLine and SiteTxReview's single-approval band. */
export function approvalDetails(a: Approval, tokens: Record<string, TokenInfo>, held: Record<string, bigint>) {
  if (a.kind === 'all') {
    return {
      kind: 'all' as const,
      target: a.collection,
      spender: a.operator,
      metaKind: 'collection' as const,
      symbol: 'NFT',
      by: undefined as 'max' | 'supply' | undefined,
      unlimited: a.approved,
      above: false,
      expiry: null as string | null,
      onTop: false,
      revoke: !a.approved,
      lineVerbs: a.approved ? TEXTS.allowsAll : TEXTS.withdrawsAll,
      bandVerb: a.approved ? 'Allow' : 'Revoke',
      partyVerb: a.approved ? 'to' : 'from',
      partyRole: 'Operator',
      lineAmount: null,
      bandFigure: (
        <>
          Every item <span class="tx-band__unit">of collection</span>
        </>
      ),
      attrs: {
        'data-testid': 'balance-change-allowance',
        'data-spender': a.operator,
        'data-unlimited': a.approved ? 'yes' : 'no',
      },
    }
  }
  const t = tokens[a.token.toLowerCase()] ?? {}
  const symbol = t.symbol ?? 'tokens'
  const by = approvalUnlimited(a, suppliesIn(tokens))
  const unlimited = !!by
  const above = moreThanHeld(a.amount, amountKind(a), held[a.token.toLowerCase()], t.supply)
  const revoke = a.kind === 'erc20' && a.how === 'approve' && a.amount === 0n
  const decrease = a.kind === 'erc20' && a.how === 'decrease'
  const increase = a.kind === 'erc20' && a.how === 'increase'
  const expiry = a.kind === 'permit2' ? (a.expiration === 0n ? 'the end of the block that sets it' : when(a.expiration)) : null
  const amountNode = t.decimals !== undefined ? <Amount value={a.amount} decimals={t.decimals} unit={symbol} round="up" /> : `${a.amount} units of the token`
  const lineAmount = by === 'max' ? TEXTS.unlimited(symbol) : by === 'supply' ? TEXTS.practically(symbol) : amountNode
  const bandFigure = revoke ? (
    <span class="tx-band__unit">{symbol}</span>
  ) : by === 'max' ? (
    <>
      Unlimited <span class="tx-band__unit">{symbol}</span>
    </>
  ) : by === 'supply' ? (
    <>
      Practically unlimited <span class="tx-band__unit">{symbol}</span>
    </>
  ) : t.decimals !== undefined ? (
    amountNode
  ) : (
    <>
      {String(a.amount)} <span class="tx-band__unit">units of the token</span>
    </>
  )
  return {
    kind: a.kind,
    target: a.token,
    spender: a.spender,
    metaKind: 'token' as const,
    symbol,
    by,
    unlimited,
    above,
    expiry,
    onTop: increase,
    revoke,
    lineVerbs: a.kind === 'permit2' ? TEXTS.allowsPermit2 : decrease ? TEXTS.lowers : increase ? TEXTS.allowsMore : revoke ? TEXTS.revokes : TEXTS.allows,
    bandVerb: a.kind === 'permit2' ? 'Allow through Permit2' : revoke ? 'Revoke' : decrease ? 'Lower allowance by' : increase ? 'Increase allowance by' : 'Allow',
    partyVerb: revoke ? 'from' : decrease ? 'for' : 'to',
    partyRole: 'Spender',
    lineAmount,
    bandFigure,
    attrs: {
      'data-testid': 'balance-change-allowance',
      'data-spender': a.spender,
      'data-token': a.token,
      'data-amount': a.amount.toString(),
      'data-unlimited': unlimited ? 'yes' : 'no',
      'data-unlimited-by': by,
    },
  }
}

/** An allowance the transaction's own calls set, as a line of the list (#80): who may take what;
 * unlimited at the largest numbers or above the token's total supply, and a line where it is more
 * than the Safe holds now (`held`, #89). `it`: "your wallet" or "the Safe". `unlisted`: mark a
 * token not on the flat wallet's list. */
export function AllowanceLine(props: { a: Approval; tokens: Record<string, TokenInfo>; held: Record<string, bigint>; it: string; unlisted?: boolean }) {
  const { a } = props
  const info = approvalDetails(a, props.tokens, props.held)
  const [before, after] = info.lineVerbs
  if (info.kind === 'all') {
    return (
      <li {...info.attrs}>
        {before} <PicAddr value={info.spender} copy /> {after} <PicAddr value={info.target} copy />
      </li>
    )
  }
  return (
    <li {...info.attrs}>
      {before} <PicAddr value={info.spender} copy /> {after} <strong>{info.revoke ? info.symbol : info.lineAmount}</strong>
      {info.expiry && TEXTS.until(info.expiry)}{' '}
      <span class="t-muted">
        ({TEXTS.token} <PicAddr value={info.target} copy />
        {props.unlisted ? ', not on the wallet’s list' : ''})
      </span>
      {info.above && (
        <span style={{ display: 'block' }} data-testid="balance-change-above-held">
          {APPROVAL_TEXTS.aboveHeld(props.it)}
        </span>
      )}
    </li>
  )
}

/** What a holding is called in the warning: "ETH", "USDC", "PUNK NFTs", "token #3 of 0x…". */
export function holdingName(a: Asset, tokens: Record<string, TokenInfo>): string {
  if (a.kind === 'eth') return 'ETH'
  const t = tokens[a.token.toLowerCase()] ?? {}
  if (a.kind === 'erc20') return t.symbol ?? `token ${shortAddress(a.token)}`
  if (a.kind === 'erc721') return `${t.symbol ?? shortAddress(a.token)} NFTs`
  return `token #${a.id} of ${t.symbol ?? shortAddress(a.token)}`
}

/** A large outflow or fee warning's heading and sentence, shared by BalanceChanges and SiteTxReview. */
export function outflowText(o: Estimate['outflows'][number], tokens: Record<string, TokenInfo>, it: string, relayer?: boolean): { head: string; body: string } {
  const asset = holdingName(o.asset, tokens)
  const pct = o.share!.percent
  const fee = relayer ? 'the relayer’s fee' : 'the gas refund'
  if (o.feeOnly) {
    return {
      head: relayer ? 'Large fee:' : 'Large gas refund:',
      body: relayer
        ? pct === 100
          ? `the relayer’s fee can take all of the ${asset} ${it} holds now.`
          : `the relayer’s fee is up to ${pct}% of the ${asset} ${it} holds now.`
        : pct === 100
          ? `it can take all of the ${asset} ${it} holds now.`
          : `it is up to ${pct}% of the ${asset} ${it} holds now.`,
    }
  }
  return {
    head: 'Large outflow:',
    body: o.refund
      ? pct === 100
        ? `with ${fee}, it can send out all of the ${asset} ${it} holds now.`
        : `with ${fee}, it sends out up to ${pct}% of the ${asset} ${it} holds now.`
      : `it sends out ${pct === 100 ? 'all' : `${pct}%`} of the ${asset} ${it} holds now.`,
  }
}

/** `relayer`: the transaction's gas refund pays the relayer (its fee), which the list and the
 * warning name so. `wallet`: the member's own Safe, their Winterlock Wallet, which the lines call
 * "your wallet". `onState`: where the estimate stands, for the screen's signing button
 * (withoutEstimate). `onTokens`: the ERC-20 tokens the estimate saw move, for the caller to note
 * only once the transaction is approved. `reader`: the chain as a wallet reads its own, with the
 * network's name, where the build sets its endpoint (the flat wallet's:
 * screens/flat-site-review.tsx), so none is chosen in Settings; else the app's for `chain`
 * (lib/chain.ts, ctxFor). */
export function BalanceChanges(props: { chain: number; safe: Address; tx: SafeTx; relayer?: boolean; wallet?: boolean; onState?: (s: EstimateState) => void; onTokens?: (tokens: Address[]) => void; reader?: { ctx: () => Promise<Ctx>; network: string } }) {
  const app = useContext(AppContext)
  const db = app?.env.db ?? null
  const { est, error, host, state } = useBalanceEstimate(props.chain, props.safe, props.tx, db, props.reader?.ctx, props.onState, props.onTokens)

  const s = est?.simulation
  const it = props.wallet ? 'your wallet' : 'the Safe'
  const amber = !!error || s?.kind === 'not-run' || s?.kind === 'checked' || (s?.kind === 'ran' && !s.success)
  // no endpoint to choose in Settings: the wallet's chain is its build's, or the test networks' build
  // sets each one's RPC (lib/chain.ts, rpcUrlFor)
  const fixed = !!props.reader || flatTestnets()
  const chainName = props.reader ? props.reader.network : chainById(props.chain).name
  // the most the transaction pays for its sending: a line of the list (refundOf)
  const most = refundOf(props.tx)
  const refund = most && most.amount > 0n ? most : null
  // who the fee's line pays, for the lines that say what moves apart from it
  const feeTo = refund ? (props.relayer ? 'relayer' : 'refund') : undefined
  // the allowances its calls set, read from the calls: listed unless the call fails (#80)
  const allowances = est && !(s?.kind === 'ran' && !s.success) ? approvalsIn(props.tx) : []
  return (
    <div
      data-testid="balance-changes"
      data-state={state}
      data-method={s?.kind === 'ran' ? s.method : undefined}
      class={`note${amber ? ' note--pending' : ''}`}
    >
      <p>
        <BalanceChangesTitle behind={s?.kind === 'ran' && !!s.behind} />
      </p>
      <EstimateStatusNote
        state={state}
        est={est}
        error={error}
        host={host}
        chainName={chainName}
        it={it}
        fixed={fixed}
        hasFee={!!refund}
        feeTo={feeTo}
        none={false}
      />
      {s?.kind === 'ran' && (s.success ? s.moves.length > 0 || !!refund : !!refund) && (
        <ul class="moves" data-testid="balance-changes-list">
          {/* a call that fails moves nothing: only the fee's line */}
          {(s.success ? s.moves : []).flatMap((m) =>
            (
              [
                ['out', m.out],
                ['in', m.in],
              ] as const
            )
              .filter(([, v]) => v > 0n)
              .map(([dir, v]) => (
                <li key={`${assetKey(m.asset)} ${dir}`} data-testid="balance-change" data-dir={dir} data-asset={assetKey(m.asset)} data-amount={v.toString()}>
                  <strong class="mono">
                    {dir === 'out' ? '−' : '+'}
                    <AmountOf a={m.asset} amount={v} tokens={est!.tokens} round={dir === 'out' ? 'up' : 'down'} />
                  </strong>{' '}
                  {dir === 'out' ? `leaves ${it}` : `enters ${it}`}
                  {m.asset.kind !== 'eth' && (
                    <span class="t-muted">
                      {' '}
                      ({TEXTS.token} <PicAddr value={m.asset.token} copy />)
                    </span>
                  )}
                </li>
              )),
          )}
          {refund && (
            <li data-testid="balance-change-fee" data-dir="out" data-asset={assetKey(refund.asset)} data-amount={refund.amount.toString()} data-to={props.relayer ? 'relayer' : 'refund'}>
              <strong class="mono">
                −<AmountOf a={refund.asset} amount={refund.amount} tokens={est!.tokens} round="fee" />
              </strong>{' '}
              {props.relayer ? (
                TEXTS.feeToRelayer
              ) : (
                <>
                  {TEXTS.feeToRefund} <PicAddr value={props.tx.refundReceiver} copy />
                </>
              )}
            </li>
          )}
        </ul>
      )}
      {s?.kind === 'ran' && s.success && s.moves.length === 0 && (
        <p class="t-small" data-testid="balance-changes-none" data-fee={feeTo}>
          {TEXTS.none(!!refund)}
        </p>
      )}
      {allowances.length > 0 && (
        <ul class="moves" data-testid="balance-changes-allowances">
          {allowances.map((a, i) => (
            <AllowanceLine key={i} a={a} tokens={est!.tokens} held={est!.held} it={it} />
          ))}
        </ul>
      )}
      {est?.outflows
        .filter((o) => o.share?.large)
        .map((o) => {
          const { head, body } = outflowText(o, est.tokens, it, props.relayer)
          return (
            <p
              key={o.key}
              class="error t-small"
              data-testid="large-outflow"
              data-asset={o.key}
              data-percent={o.share!.percent}
              data-refund={o.refund?.toString()}
              data-fee-only={o.feeOnly ? 'yes' : undefined}
            >
              {head} {body}
            </p>
          )
        })}
    </div>
  )
}
