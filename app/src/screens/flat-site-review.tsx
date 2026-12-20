// A site's transaction in the unified Option D review layout (design/components.css, 58):
// the Send dusk band (.tx-band) on top showing what leaves/arrives, who receives or is allowed, or
// the call summary when no estimate is available; warnings only when present; and a compact
// structured receipt below (.tx-receipt: Wallet, Fee, Total at most, inline Details dropdown with
// the full decoded call, network, nonce, fee receiver, ignored fields, signing key and calldata).
import { createContext } from 'preact'
import { useContext, useEffect, useState } from 'preact/hooks'
import { type Address, zeroAddress } from 'viem'
import { type Approval, amountKind, approvalUnlimited, moreThanHeld, suppliesIn } from '../lib/approvals'
import { exactUnits, feeCeiling, roundUnits } from '../lib/amounts'
import { type Estimate, type EstimateState, type TokenInfo, approvalsIn, assetKey, estimate, hostOf, tokensMoved, txKey } from '../lib/balance-changes'
import type { Ctx } from '../lib/chain'
import type { SiteTx } from '../lib/flat-dapps'
import { flatCtx } from '../lib/flat-home'
import { flatNetworkName, isFlatTestnet } from '../lib/flat-networks'
import { connectFlat } from '../lib/flat-owner'
import { shownName } from '../lib/account-networks'
import { listedToken } from '../lib/flat-tokens'
import { bundledSelectors } from '../lib/selectors'
import { registry } from '../lib/erc7730'
import { callKey, callNames, parts } from '../lib/readable'
import { type Decoded, type SafeTx, decode } from '../lib/safe'
import { type Hit, listHits, targetsOf } from '../lib/warning-lists'
import { Addr, AddrBlocks, AddrPic, Amount, ShortAddr } from '../ui'
import { useWallet } from '../wallet-context'
import type { Tokens } from './approvals'
import { CallView } from './batch'
import { type Reads, ReadableBlock } from './readable'
import { TxTokenMark } from './send'

const eth = (value: bigint) => exactUnits(value, 18) + ' ETH'

export const TEXTS = {
  ignored: 'The wallet ignores a site’s gas, fee and nonce fields: the Safe nonce comes from the chain and the fee from the relayer’s quote.',
  ignoredHere: (fields: string[]) => ` This site sent ${fields.join(', ')}.`,
  noFee: 'Anvil pays for execution. No fee is charged.',
  newPayee: 'New address. Compare every character with the one the site showed you.',
  similar: 'This is a different address from one this browser knows. Check for a copying mistake.',
  tree: 'This transaction uses a D6 one-time key.',
  device: 'This transaction uses the reusable device key.',
  details: 'Details',
  checking: 'Checking the transaction, the Safe and the fee…',
  noEstimate: 'Could not estimate balance changes. Only sign if you trust this call.',
}

/** How the review reads the wallet's chain for its balance changes: the flat wallet's own
 * (connectFlat), or the play page's sample chain (play/catalog.tsx). */
export const FlatReader = createContext<() => Promise<Ctx>>(() => connectFlat().then(flatCtx))

/** The network as the flat wallet's screens name it: a test network as the build shows it
 * (lib/account-networks.ts, shownName), else the local chain. */
export const flatShownName = (chain: number): string => (isFlatTestnet(chain) ? shownName(chain) : flatNetworkName(chain))

/** What the screen reads of the call (screens/readable.tsx's Reads) without the app's network
 * settings: the bundled descriptions and selector names only. */
export function useCallReads(chain: number, safe: Address, tx: SafeTx): Reads | null {
  const [reads, setReads] = useState<Reads | null>(null)
  useEffect(() => {
    let live = true
    Promise.all([registry(), bundledSelectors()]).then(([reg, list]) => {
      if (!live) return
      const found: Reads['found'] = {
        parts: parts(reg, list, chain, safe, tx), typed: null, addresses: [], tokens: [],
        inline: { ens: new Set(), registry: new Set() },
      }
      setReads({
        found, ctx: { safe, wallet: true, chain, reg, tokens: {}, names: {} }, looked: {},
        names: callNames(found.parts, {}), byKey: new Map(found.parts.map(p => [callKey(p.to, p.value, p.data), p])),
      })
    }, () => {})
    return () => { live = false }
  }, [chain, safe, tx.to, tx.value, tx.data])
  return reads
}

/** A token amount as listed on this chain, or raw units. */
function tokenAmount(chain: number, token: Address, amount: bigint) {
  const t = listedToken(chain, token)
  return t ? `${exactUnits(amount, t.decimals)} ${t.symbol}` : `${amount} units of the token`
}

/** What the app's decoder reads of a call, in a line. */
export function CallLine({ chain, d }: { chain: number; d: Decoded }) {
  if (d.kind === 'allowance')
    return <p data-testid="flat-site-decoded" data-kind="allowance">Allows <ShortAddr value={d.spender} /> to take {tokenAmount(chain, d.token, d.amount)} (token <ShortAddr value={d.token} />).</p>
  if (d.kind === 'approval')
    return <p data-testid="flat-site-decoded" data-kind="approval">Changes what <ShortAddr value={d.approval.kind === 'all' ? d.approval.operator : d.approval.spender} /> may take from your wallet.</p>
  if (d.kind === 'erc20')
    return <p data-testid="flat-site-decoded" data-kind="erc20">Transfers {tokenAmount(chain, d.token, d.amount)} to <ShortAddr value={d.to} /> (token <ShortAddr value={d.token} />, not on the wallet’s list).</p>
  if (d.kind === 'eth') return <p data-testid="flat-site-decoded" data-kind="eth">Sends {eth(d.value)} to a contract.</p>
  return <p data-testid="flat-site-decoded" data-kind={d.kind}>Calls the contract at <ShortAddr value={d.kind === 'raw' ? d.to : zeroAddress} />.</p>
}

/** The tokens of the wallet's list that the call names, for its summary (CallView). */
function tokensOf(chain: number, d: Decoded): Tokens {
  const token = d.kind === 'erc20' || d.kind === 'allowance' ? d.token : null
  const t = token && listedToken(chain, token)
  return t ? { [token.toLowerCase()]: { symbol: t.symbol, decimals: t.decimals } } : {}
}

type MoveView = { key: string; token: Address | null; symbol: string; decimals: number | undefined; amount: bigint; dir: 'out' | 'in' }

function moveViewsOf(chain: number, est: Estimate): MoveView[] {
  if (est.simulation.kind !== 'ran' || !est.simulation.success) return []
  const out: MoveView[] = []
  for (const m of est.simulation.moves) {
    if (m.asset.kind !== 'eth' && m.asset.kind !== 'erc20') continue
    const token = m.asset.kind === 'eth' ? null : m.asset.token
    const info: TokenInfo = token ? (est.tokens[token.toLowerCase()] ?? {}) : { symbol: 'ETH', decimals: 18 }
    const listed = token ? listedToken(chain, token) : undefined
    const symbol = info.symbol ?? listed?.symbol ?? 'tokens'
    const decimals = info.decimals ?? listed?.decimals
    const key = assetKey(m.asset)
    if (m.out > 0n) out.push({ key, token, symbol, decimals, amount: m.out, dir: 'out' })
    if (m.in > 0n) out.push({ key, token, symbol, decimals, amount: m.in, dir: 'in' })
  }
  return out
}

function formatMoveAmount(amount: bigint, decimals: number | undefined, round: 'up' | 'down'): string {
  return decimals !== undefined ? roundUnits(amount, decimals, round) : String(amount)
}

function approvalInfo(chain: number, a: Approval, est: Estimate | null) {
  if (a.kind === 'all') {
    return {
      verb: a.approved ? 'Allow' : 'Revoke',
      token: a.collection,
      symbol: 'NFTs',
      spender: a.operator,
      unlimited: a.approved,
      revoke: !a.approved,
      label: a.approved ? 'All items' : 'All items',
      above: false,
      amount: a.approved ? 1n : 0n,
    }
  }
  const info = est?.tokens[a.token.toLowerCase()] ?? {}
  const listed = listedToken(chain, a.token)
  const symbol = info.symbol ?? listed?.symbol ?? 'tokens'
  const decimals = info.decimals ?? listed?.decimals
  const revoke = a.kind !== 'permit2' && a.how === 'approve' && a.amount === 0n
  const decrease = a.kind !== 'permit2' && a.how === 'decrease'
  const by = !revoke && !decrease ? (est ? approvalUnlimited(a, suppliesIn(est.tokens)) : (a.amount >= (1n << 255n) ? 'max' : undefined)) : undefined
  const unlimited = !!by
  const verb = revoke ? 'Revoke' : decrease ? 'Lower allowance by' : 'Allow'
  const label = revoke ? '' : unlimited ? 'Unlimited' : decimals !== undefined ? roundUnits(a.amount, decimals, 'up') : String(a.amount)
  const above = !revoke && !decrease && est ? moreThanHeld(a.amount, amountKind(a), est.held[a.token.toLowerCase()], info.supply) : false
  return { verb, token: a.token, symbol, spender: a.spender, unlimited, revoke, label, above, amount: a.amount }
}

/** A site's transaction in Option D: dusk band with what moves/approves/calls, warnings only when
 * present, and a compact receipt list below with inline Details. */
export function SiteTxReview({
  origin,
  chain,
  tx: site,
  onState,
  onTokens,
  onWarned,
}: {
  origin: string
  chain: number
  tx: SiteTx
  onState?: (s: EstimateState) => void
  onTokens?: (tokens: Address[]) => void
  onWarned?: (warned: boolean) => void
}) {
  const { env } = useWallet()
  const { review, tx, ignored } = site
  const { intent, wallet, quote } = review
  const d = decode(tx, wallet.safe).decoded
  const reads = useCallReads(chain, wallet.safe, tx)
  const network = flatShownName(chain)
  const read = useContext(FlatReader)

  const key = txKey(chain, wallet.safe, tx)
  const [est, setEst] = useState<Estimate | null>(null)
  const [estError, setEstError] = useState<string | null>(null)
  const [rpcHost, setRpcHost] = useState<string | null>(null)
  const [hits, setHits] = useState<Hit[]>([])

  useEffect(() => {
    let live = true
    setEst(null)
    setEstError(null)
    ;(async () => {
      try {
        const ctx = await read()
        if (live) setRpcHost(hostOf(ctx.rpcUrl))
        const e = await estimate(ctx, wallet.safe, tx, env.db)
        if (live) setEst(e)
      } catch (e) {
        if (live) setEstError(e instanceof Error ? e.message : String(e))
      }
    })()
    return () => { live = false }
  }, [key])

  const hitKey = targetsOf(d).join(',')
  useEffect(() => {
    let live = true
    setHits([])
    listHits(env.db, { site: origin, addresses: targetsOf(d) }).then(h => { if (live) setHits(h) }, () => {})
    return () => { live = false }
  }, [origin, hitKey])

  const s = est?.simulation
  const estState: EstimateState = estError ? 'error' : !s ? 'running' : s.kind === 'ran' ? (s.success ? 'ran' : 'fails') : s.kind
  useEffect(() => onState?.(estState), [estState])
  useEffect(() => onTokens?.(est ? tokensMoved(est) : []), [est])
  useEffect(() => onWarned?.(hits.length > 0), [hits.length])

  const moves = est ? moveViewsOf(chain, est) : []
  const outs = moves.filter(m => m.dir === 'out')
  const ins = moves.filter(m => m.dir === 'in')
  const allowances = !(s?.kind === 'ran' && !s.success) ? approvalsIn(tx) : []
  const isDanger = hits.length > 0
  const hasFee = !!quote
  const totalEth = quote && (intent.kind === 'eth' || tx.value > 0n) ? tx.value + feeCeiling(quote.total, 18) : null
  const noEstimate = estState === 'error' || estState === 'not-run' || estState === 'checked' || estState === 'fails'
  const largeOutflows = est?.outflows.filter(o => o.share?.large) ?? []

  const firstPart = reads?.found.parts[0]
  const fnLabel = firstPart?.guesses[0]?.signature?.split('(')[0] ?? (d.kind === 'raw' ? `Call ${tx.data.slice(0, 10)}` : d.kind === 'eth' ? 'ETH transfer' : d.kind === 'erc20' ? 'Token transfer' : d.kind === 'allowance' ? 'approve' : 'approval')
  const detailsTag = d.kind === 'batch' ? `${d.calls.length} calls` : `${fnLabel} · 1 call`
  const approvalAttr = d.kind === 'allowance' ? 'approve' : d.kind === 'approval' ? d.approval.kind : undefined

  const renderMove = (m: MoveView, cls = '') => {
    const unlisted = m.token !== null && !listedToken(chain, m.token)
    const danger = isDanger && unlisted && m.dir === 'in'
    return (
      <div class="tx-band__poster" key={`${m.key}:${m.dir}`}>
        <TxTokenMark chain={chain} token={m.token} symbol={m.symbol} danger={danger} />
        <span class={`tx-band__fig${danger ? ' tx-band__fig--danger' : cls}`}>
          {formatMoveAmount(m.amount, m.decimals, m.dir === 'out' ? 'up' : 'down')}
          <span class="tx-band__unit">{m.decimals === undefined ? `units (${m.symbol})` : m.symbol}</span>
        </span>
      </div>
    )
  }

  let bandContent
  if (d.kind === 'eth' || d.kind === 'erc20' || (intent.kind === 'eth' && ins.length === 0 && allowances.length === 0)) {
    const token = d.kind === 'erc20' ? d.token : null
    const listed = token ? listedToken(chain, token) : undefined
    const symbol = token ? (est?.tokens[token.toLowerCase()]?.symbol ?? listed?.symbol ?? 'tokens') : 'ETH'
    const decimals = token ? (est?.tokens[token.toLowerCase()]?.decimals ?? listed?.decimals) : 18
    const amount = d.kind === 'erc20' ? d.amount : tx.value
    const to = d.kind === 'erc20' ? d.to : tx.to
    const knownRecipient = intent.kind !== 'call' && review.known
    bandContent = (
      <>
        <p class="tx-band__verb">Send</p>
        <div class="tx-band__poster">
          <TxTokenMark chain={chain} token={token} symbol={symbol} />
          <span class="tx-band__fig tx-band__fig--xl">
            {formatMoveAmount(amount, decimals, 'up')}
            <span class="tx-band__unit">{decimals === undefined ? `units (${symbol})` : symbol}</span>
          </span>
        </div>
        <p class="tx-band__verb">to</p>
        <div class="tx-band__party">
          <AddrPic address={to} size={32} />
          <div class="tx-band__party-text">
            {intent.kind !== 'call' && !knownRecipient && <p class="tx-band__party-name">New address</p>}
            <AddrBlocks value={to} />
          </div>
        </div>
      </>
    )
  } else if (outs.length > 0 && ins.length > 0) {
    const anyInUnlisted = ins.some(m => m.token !== null && !listedToken(chain, m.token))
    const verb1 = allowances.length > 0 ? 'Approve & swap' : isDanger ? 'Send' : 'Swap'
    const verb2 = anyInUnlisted && isDanger ? 'for (unlisted look-alike)' : 'for about'
    bandContent = (
      <>
        <p class="tx-band__verb">{verb1}</p>
        {outs.map(m => renderMove(m))}
        <p class="tx-band__verb">{verb2}</p>
        {ins.map(m => renderMove(m, ' tx-band__fig--in'))}
      </>
    )
  } else if (outs.length === 0 && ins.length > 0) {
    bandContent = (
      <>
        <p class="tx-band__verb">Receive</p>
        {ins.map(m => renderMove(m, ' tx-band__fig--in'))}
      </>
    )
  } else if (outs.length > 0 && ins.length === 0) {
    bandContent = (
      <>
        <p class="tx-band__verb">{allowances.length > 0 ? 'Approve & send' : 'Send'}</p>
        {outs.map(m => renderMove(m))}
        <p class="tx-band__verb">via</p>
        <span class="t-small t-muted"><ShortAddr value={tx.to} /></span>
      </>
    )
  } else if (allowances.length > 0) {
    const ap = approvalInfo(chain, allowances[0], est)
    bandContent = (
      <>
        <p class="tx-band__verb">{ap.verb}</p>
        <div class="tx-band__poster">
          <TxTokenMark chain={chain} token={ap.token} symbol={ap.symbol} />
          <span class={`tx-band__fig${ap.unlimited ? ' tx-band__fig--danger' : ''}`}>
            {ap.label}
            <span class="tx-band__unit">{ap.symbol}</span>
          </span>
        </div>
        <p class="tx-band__verb">{ap.revoke ? 'from' : 'to'}</p>
        <div class="tx-band__party">
          <AddrPic address={ap.spender} size={32} />
          <div class="tx-band__party-text">
            <p class="tx-band__party-name">Spender</p>
            <span class="t-small t-muted"><ShortAddr value={ap.spender} /></span>
          </div>
        </div>
      </>
    )
  } else {
    bandContent = (
      <>
        <p class="tx-band__verb">
          Call{tx.value > 0n ? ` · ${exactUnits(tx.value, 18)} ETH sent` : ' · 0 ETH sent'}
        </p>
        <p class="tx-band__fn">{fnLabel}</p>
        <span class="t-small t-muted"><ShortAddr value={tx.to} /></span>
      </>
    )
  }

  const unlimitedAllowance = allowances.length > 0 && outs.length === 0 ? approvalInfo(chain, allowances[0], est) : null

  return (
    <div class="tx-review" data-testid="flat-site-tx" data-kind={intent.kind}>
      <div class="tx-band" data-testid="tx-summary" data-approval={approvalAttr}>
        {bandContent}
      </div>

      {unlimitedAllowance?.unlimited && (
        <p class="tx-cap-note">
          Unlimited lets <ShortAddr value={unlimitedAllowance.spender} /> spend any {unlimitedAllowance.symbol} in this wallet.
        </p>
      )}

      {hits.map(h => (
        <div key={`${h.kind}${h.value}${h.list.name}`} class="tx-warn-bar tx-warn-bar--danger" data-testid="flat-site-listed" data-kind={h.kind} data-value={h.value}>
          <p><strong>Warning list match.</strong> <code>{h.value}</code> is on {h.list.name} ({h.list.date}).</p>
        </div>
      ))}

      {review.similar.map(address => (
        <div class="tx-warn-bar" key={address} data-testid="look-alike">
          <p><strong>Similar address.</strong> {TEXTS.similar} <ShortAddr value={address} /></p>
        </div>
      ))}

      {estState === 'running' && (
        <p class="t-small t-muted" data-testid="balance-changes" data-state="running">Estimating balance changes…</p>
      )}

      {(estState === 'ran' || estState === 'used') && (
        <span data-testid="balance-changes" data-state={estState} hidden>
          {moves.map(m => (
            <span key={`${m.key}:${m.dir}`} data-testid="balance-change" data-dir={m.dir} data-asset={m.key} data-amount={m.amount.toString()} />
          ))}
          {allowances.map((a, i) => (
            <span key={i} data-testid="balance-change-allowance" data-amount={a.kind === 'all' ? (a.approved ? '1' : '0') : a.amount.toString()} />
          ))}
        </span>
      )}

      {noEstimate && (
        <div class="tx-warn-bar" data-testid="balance-changes" data-state={estState}>
          <p>
            <strong>{estState === 'fails' ? 'Call would fail now.' : 'Could not estimate balance changes.'}</strong>{' '}
            {estState === 'fails' && s?.kind === 'ran' && s.reason
              ? s.reason
              : estState === 'error'
                ? `${rpcHost ?? 'The RPC'} didn’t answer. Only sign if you trust this call.`
                : TEXTS.noEstimate}
          </p>
        </div>
      )}

      {largeOutflows.map(o => (
        <div key={o.key} class="tx-warn-bar tx-warn-bar--danger" data-testid="large-outflow">
          <p><strong>Large outflow:</strong> up to {o.share!.percent}% of what your wallet holds.</p>
        </div>
      ))}

      {!review.known && d.kind !== 'eth' && d.kind !== 'erc20' && !isDanger && (
        <div class="tx-warn-bar">
          <p>First time calling <ShortAddr value={tx.to} />. Check Details if you don’t recognise this contract.</p>
        </div>
      )}

      <div class="tx-receipt">
        <div class="tx-receipt__kv">
          <span class="tx-receipt__k">Wallet</span>
          <span class="tx-receipt__v"><AddrPic address={wallet.safe} size={16} /><span>Winterlock Wallet</span></span>
        </div>
        <div class="tx-receipt__kv">
          <span class="tx-receipt__k">Fee</span>
          <span class="tx-receipt__v" data-testid="relayer-cost">
            {hasFee ? <>≤ <Amount value={quote.total} decimals={18} unit="ETH" round="fee" /></> : 'No fee'}
          </span>
        </div>
        {totalEth !== null && (
          <div class="tx-receipt__kv tx-receipt__kv--strong">
            <span class="tx-receipt__k">Total at most</span>
            <span class="tx-receipt__v"><Amount value={totalEth} decimals={18} unit="ETH" round="exact" /></span>
          </div>
        )}
        <details class="disclosure t-small" data-testid="flat-site-details">
          <summary class="disclosure__summary">{TEXTS.details} · {detailsTag}</summary>
          <div class="disclosure__body stack stack--sm">
            <p class="t-small" data-testid="dapp-account">
              <ShortAddr value={wallet.safe} /> on {network} · Safe nonce {String(tx.nonce)}
            </p>
            <CallView call={{ to: tx.to, value: tx.value, data: tx.data }} safe={wallet.safe} tokens={tokensOf(chain, d)} reads={reads} />
            <ReadableBlock reads={reads} />
            <Addr label="From" value={wallet.safe} full />
            {quote ? (
              <Addr label="Fee recipient" value={quote.receiver} full />
            ) : (
              <p>{TEXTS.noFee}</p>
            )}
            <p data-testid="flat-site-ignored" data-fields={ignored.join(',')}>
              {TEXTS.ignored}{ignored.length > 0 && TEXTS.ignoredHere(ignored)}
            </p>
            <p>{review.tree ? TEXTS.tree : TEXTS.device}</p>
            <p>Call data ({(tx.data.length - 2) / 2} bytes)</p>
            <code data-testid="flat-site-data" style={{ overflowWrap: 'anywhere' }}>{tx.data}</code>
          </div>
        </details>
      </div>
    </div>
  )
}
