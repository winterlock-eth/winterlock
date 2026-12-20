// A site's transaction in the unified Option D review layout (design/components.css, 58):
// the Send dusk band (.tx-band) on top showing what leaves/arrives, who receives or is allowed, or
// the call summary when no estimate is available; warnings only when present; and a compact
// structured receipt below (.tx-receipt: Wallet, Fee, Total at most, inline Details dropdown with
// the full decoded call, network, nonce, fee receiver, ignored fields, signing key and calldata).
import { createContext } from 'preact'
import { useContext, useEffect, useState } from 'preact/hooks'
import { type Address, zeroAddress } from 'viem'
import { type Approval, TEXTS as APPROVAL_TEXTS, amountKind, approvalUnlimited, moreThanHeld, suppliesIn, when } from '../lib/approvals'
import { exactUnits, feeCeiling, roundUnits } from '../lib/amounts'
import { type Asset, type Estimate, type EstimateState, type TokenInfo, approvalsIn, assetKey, estimate, hostOf, tokensMoved, txKey } from '../lib/balance-changes'
import type { Ctx } from '../lib/chain'
import type { SiteTx } from '../lib/flat-dapps'
import { flatCtx } from '../lib/flat-home'
import { flatNetworkName, isFlatTestnet } from '../lib/flat-networks'
import { connectFlat } from '../lib/flat-owner'
import { shownName } from '../lib/account-networks'
import { listedToken } from '../lib/flat-tokens'
import { bundledSelectors } from '../lib/selectors'
import { registry } from '../lib/erc7730'
import { callKey, callNames, parts, undescribed } from '../lib/readable'
import { type Decoded, type SafeTx, decode, tokensOf as decodedTokensOf } from '../lib/safe'
import { tokenLogo } from '../lib/token-logos'
import { type Hit, listHits, targetsOf } from '../lib/warning-lists'
import { Addr, AddrBlocks, AddrPic, Amount, ShortAddr } from '../ui'
import { useWallet } from '../wallet-context'
import type { Tokens } from './approvals'
import { AllowanceLine, TEXTS as BALANCE_TEXTS, outflowText } from './balance-changes'
import { type Reads, ReadableBlock } from './readable'
import { DecodeWarnings, Describe, TokenMark } from './safe-shared'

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

/** Token metadata (from estimate or the wallet's listed tokens) for Details' Describe. */
function detailTokensOf(chain: number, d: Decoded, est: Estimate | null): Tokens {
  const out: Tokens = {}
  for (const token of decodedTokensOf(d)) {
    const k = token.toLowerCase()
    const info = est?.tokens[k]
    const listed = listedToken(chain, token)
    const decimals = info?.decimals ?? listed?.decimals
    if (decimals !== undefined) {
      out[k] = {
        symbol: info?.symbol ?? listed?.symbol ?? 'tokens',
        decimals,
        ...(info?.supply !== undefined ? { supply: info.supply } : {}),
      }
    }
  }
  return out
}

/** Token metadata for AllowanceLine: estimate readings plus the wallet's listed tokens. */
function allowanceTokensOf(chain: number, allowances: Approval[], est: Estimate | null): Record<string, TokenInfo> {
  const out: Record<string, TokenInfo> = { ...(est?.tokens ?? {}) }
  for (const a of allowances) {
    if (a.kind === 'all') continue
    const k = a.token.toLowerCase()
    const listed = listedToken(chain, a.token)
    if (listed) {
      out[k] = {
        ...out[k],
        symbol: out[k]?.symbol ?? listed.symbol,
        decimals: out[k]?.decimals ?? listed.decimals,
      }
    }
  }
  return out
}

type MoveView = {
  key: string
  asset: Asset
  token: Address | null
  symbol: string
  decimals: number | undefined
  amount: bigint
  dir: 'out' | 'in'
}

function moveViewsOf(chain: number, est: Estimate): MoveView[] {
  if (est.simulation.kind !== 'ran' || !est.simulation.success) return []
  const out: MoveView[] = []
  for (const m of est.simulation.moves) {
    const token = m.asset.kind === 'eth' ? null : m.asset.token
    const info: TokenInfo = token ? (est.tokens[token.toLowerCase()] ?? {}) : { symbol: 'ETH', decimals: 18 }
    const listed = m.asset.kind === 'erc20' ? listedToken(chain, m.asset.token) : undefined
    const symbol =
      m.asset.kind === 'eth'
        ? 'ETH'
        : m.asset.kind === 'erc20'
          ? (info.symbol ?? listed?.symbol ?? 'tokens')
          : (info.symbol ?? 'NFT')
    const decimals = m.asset.kind === 'eth' ? 18 : m.asset.kind === 'erc20' ? (info.decimals ?? listed?.decimals) : undefined
    const key = assetKey(m.asset)
    if (m.out > 0n) out.push({ key, asset: m.asset, token, symbol, decimals, amount: m.out, dir: 'out' })
    if (m.in > 0n) out.push({ key, asset: m.asset, token, symbol, decimals, amount: m.in, dir: 'in' })
  }
  return out
}

function formatMoveAmount(amount: bigint, decimals: number | undefined, round: 'up' | 'down'): string {
  return decimals !== undefined ? roundUnits(amount, decimals, round) : String(amount)
}

/** Verified call name: decoded call kind, or a verified ERC-7730 registry reading. Never promotes
 * an unverified 4byte selector guess to a verified name. */
function verifiedFnLabel(d: Decoded, reads: Reads | null): string {
  if (d.kind === 'raw') {
    const k = callKey(d.to, d.value, d.data)
    const part = reads?.byKey.get(k)
    if (reads?.names.get(k)?.described && part && 'reading' in part.result && part.result.reading.intent) {
      return part.result.reading.intent
    }
    return `Call ${d.selector}`
  }
  if (d.kind === 'eth') return 'ETH transfer'
  if (d.kind === 'erc20') return 'Token transfer'
  if (d.kind === 'allowance') return 'Approve'
  if (d.kind === 'approval') {
    const a = d.approval
    if (a.kind === 'all') return a.approved ? 'Approve collection' : 'Revoke collection'
    if (a.kind === 'permit2') return 'Permit2 approval'
    if (a.how === 'increase') return 'Increase allowance'
    if (a.how === 'decrease') return 'Decrease allowance'
    return a.amount === 0n ? 'Revoke allowance' : 'Approve'
  }
  if (d.kind === 'approve') return 'Approve Safe transaction'
  if (d.kind === 'exec') return 'Execute Safe transaction'
  if (d.kind === 'owners') return 'Change Safe signers'
  if (d.kind === 'self') return `Safe setting (${d.what})`
  if (d.kind === 'batch') return `${d.calls.length} calls`
  return 'Cancel nonce'
}

function singleApprovalView(chain: number, a: Approval, est: Estimate | null) {
  if (a.kind === 'all') {
    return {
      verb: a.approved ? 'Allow' : 'Revoke',
      partyVerb: a.approved ? 'to' : 'from',
      partyRole: 'Operator',
      token: a.collection,
      metaKind: 'collection' as const,
      symbol: 'NFT',
      spender: a.operator,
      by: undefined as 'max' | 'supply' | undefined,
      unlimited: a.approved,
      above: false,
      expiry: null as string | null,
      onTop: false,
      figure: (
        <>
          Every item{' '}
          <span class="tx-band__unit">of collection</span>
        </>
      ),
      attrs: {
        'data-testid': 'balance-change-allowance',
        'data-spender': a.operator,
        'data-amount': a.approved ? '1' : '0',
        'data-unlimited': a.approved ? 'yes' : 'no',
      },
    }
  }
  const info = est?.tokens[a.token.toLowerCase()] ?? {}
  const listed = listedToken(chain, a.token)
  const symbol = info.symbol ?? listed?.symbol ?? 'tokens'
  const decimals = info.decimals ?? listed?.decimals
  const revoke = a.kind === 'erc20' && a.how === 'approve' && a.amount === 0n
  const decrease = a.kind === 'erc20' && a.how === 'decrease'
  const increase = a.kind === 'erc20' && a.how === 'increase'
  const by = approvalUnlimited(a, est ? suppliesIn(est.tokens) : undefined)
  const unlimited = !!by
  const above = est ? moreThanHeld(a.amount, amountKind(a), est.held[a.token.toLowerCase()], info.supply) : false
  const verb = a.kind === 'permit2' ? 'Allow through Permit2' : revoke ? 'Revoke' : decrease ? 'Lower allowance by' : increase ? 'Increase allowance by' : 'Allow'
  const partyVerb = revoke ? 'from' : decrease ? 'for' : 'to'
  const expiry = a.kind === 'permit2' ? `until ${a.expiration === 0n ? 'the end of the block that sets it' : when(a.expiration)}` : null
  const figure = revoke ? (
    <span class="tx-band__unit">{symbol}</span>
  ) : by === 'max' ? (
    <>
      Unlimited{' '}
      <span class="tx-band__unit">{symbol}</span>
    </>
  ) : by === 'supply' ? (
    <>
      Practically unlimited{' '}
      <span class="tx-band__unit">{symbol}</span>
    </>
  ) : decimals !== undefined ? (
    <>
      {roundUnits(a.amount, decimals, 'up')}{' '}
      <span class="tx-band__unit">{symbol}</span>
    </>
  ) : (
    <>
      {String(a.amount)}{' '}
      <span class="tx-band__unit">units of the token</span>
    </>
  )
  return {
    verb,
    partyVerb,
    partyRole: 'Spender',
    token: a.token,
    metaKind: 'token' as const,
    symbol,
    spender: a.spender,
    by,
    unlimited,
    above,
    expiry,
    onTop: increase,
    figure,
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
  const reads = useCallReads(chain, wallet.safe, tx)
  const network = flatShownName(chain)
  const read = useContext(FlatReader)

  const key = txKey(chain, wallet.safe, tx)
  const [est, setEst] = useState<Estimate | null>(null)
  const [estError, setEstError] = useState<string | null>(null)
  const [rpcHost, setRpcHost] = useState<string | null>(null)
  const [hits, setHits] = useState<Hit[]>([])

  const decoding = decode(tx, wallet.safe, false, est ? suppliesIn(est.tokens) : undefined)
  const d = decoding.decoded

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
  const largeOutflows = est?.outflows.filter(o => o.share?.large) ?? []
  const decodeWarnings = undescribed(decoding, reads?.names ?? new Map())
  const fnLabel = verifiedFnLabel(d, reads)
  const detailsTag = d.kind === 'batch' ? `${d.calls.length} calls` : `${fnLabel} · 1 call`
  const approvalAttr = d.kind === 'allowance' ? 'approve' : d.kind === 'approval' ? d.approval.kind : undefined

  const renderMove = (m: MoveView, cls = '') => {
    const unlisted = m.token !== null && !listedToken(chain, m.token)
    const danger = isDanger && unlisted && m.dir === 'in'
    const round = m.dir === 'out' ? 'up' : 'down'
    let figure
    if (m.asset.kind === 'eth') {
      figure = (
        <>
          {formatMoveAmount(m.amount, 18, round)}{' '}
          <span class="tx-band__unit">ETH</span>
        </>
      )
    } else if (m.asset.kind === 'erc20') {
      figure =
        m.decimals !== undefined ? (
          <>
            {formatMoveAmount(m.amount, m.decimals, round)}{' '}
            <span class="tx-band__unit">{m.symbol}</span>
          </>
        ) : (
          <>
            {String(m.amount)}{' '}
            <span class="tx-band__unit">units of the token</span>
          </>
        )
    } else if (m.asset.kind === 'erc721') {
      figure = (
        <>
          {m.symbol}{' '}
          <span class="tx-band__unit">#{String(m.asset.id)}</span>
        </>
      )
    } else {
      figure = (
        <>
          {String(m.amount)}{' '}
          <span class="tx-band__unit">of token #{String(m.asset.id)}</span>
        </>
      )
    }
    return (
      <div
        class="tx-band__poster"
        key={`${m.key}:${m.dir}`}
        data-testid="balance-change"
        data-dir={m.dir}
        data-asset={m.key}
        data-amount={m.amount.toString()}
      >
        <TokenMark symbol={m.symbol} logo={tokenLogo(chain, m.token)} danger={danger} />
        <div class="tx-band__poster-main">
          <span class={`tx-band__fig${danger ? ' tx-band__fig--danger' : cls}`}>{figure}</span>
          {m.token && (
            <span class="tx-band__token-meta">
              {m.asset.kind === 'erc20' ? 'token' : 'collection'} <ShortAddr value={m.token} />
            </span>
          )}
        </div>
      </div>
    )
  }

  const isSingleApproval = d.kind !== 'eth' && d.kind !== 'erc20' && outs.length === 0 && ins.length === 0 && allowances.length === 1
  const singleApproval = isSingleApproval ? singleApprovalView(chain, allowances[0], est) : null

  let bandContent
  if (d.kind === 'eth' || d.kind === 'erc20') {
    const token = d.kind === 'erc20' ? d.token : null
    const listed = token ? listedToken(chain, token) : undefined
    const symbol = token ? (est?.tokens[token.toLowerCase()]?.symbol ?? listed?.symbol ?? 'tokens') : 'ETH'
    const decimals = token ? (est?.tokens[token.toLowerCase()]?.decimals ?? listed?.decimals) : 18
    const amount = d.kind === 'erc20' ? d.amount : tx.value
    const to = d.kind === 'erc20' ? d.to : tx.to
    const primaryMove = outs.find(m =>
      d.kind === 'eth'
        ? m.asset.kind === 'eth' && m.amount === amount
        : m.asset.kind === 'erc20' && m.asset.token.toLowerCase() === d.token.toLowerCase() && m.amount === amount
    )
    const extraOuts = primaryMove ? outs.filter(m => m !== primaryMove) : outs
    bandContent = (
      <>
        <p class="tx-band__verb">Send</p>
        <div
          class="tx-band__poster"
          {...(primaryMove
            ? {
                'data-testid': 'balance-change',
                'data-dir': 'out',
                'data-asset': primaryMove.key,
                'data-amount': primaryMove.amount.toString(),
              }
            : {})}
        >
          <TokenMark symbol={symbol} logo={tokenLogo(chain, token)} />
          <div class="tx-band__poster-main">
            <span class="tx-band__fig tx-band__fig--xl">
              {decimals !== undefined ? (
                <>
                  {formatMoveAmount(amount, decimals, 'up')}{' '}
                  <span class="tx-band__unit">{symbol}</span>
                </>
              ) : (
                <>
                  {String(amount)}{' '}
                  <span class="tx-band__unit">units of the token</span>
                </>
              )}
            </span>
            {token && (
              <span class="tx-band__token-meta">
                token <ShortAddr value={token} />
              </span>
            )}
          </div>
        </div>
        <p class="tx-band__verb">to</p>
        <div class="tx-band__party">
          <AddrPic address={to} size={32} />
          <div class="tx-band__party-text">
            {intent.kind !== 'call' && !review.known && <p class="tx-band__party-name">New address</p>}
            <AddrBlocks value={to} />
          </div>
        </div>
        {extraOuts.length > 0 && (
          <>
            <p class="tx-band__verb">Also leaves</p>
            {extraOuts.map(m => renderMove(m))}
          </>
        )}
        {ins.length > 0 && (
          <>
            <p class="tx-band__verb">Receives</p>
            {ins.map(m => renderMove(m, ' tx-band__fig--in'))}
          </>
        )}
      </>
    )
  } else if (outs.length > 0 && ins.length > 0) {
    const anyInUnlisted = ins.some(m => m.token !== null && !listedToken(chain, m.token))
    const allInNft = ins.every(m => m.asset.kind === 'erc721' || m.asset.kind === 'erc1155')
    const verb1 = allowances.length > 0 ? 'Approve & swap' : isDanger ? 'Send' : 'Swap'
    const verb2 = anyInUnlisted && isDanger ? 'for (unlisted look-alike)' : allInNft ? 'for' : 'for about'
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
  } else if (singleApproval) {
    bandContent = (
      <>
        <p class="tx-band__verb">{singleApproval.verb}</p>
        <div class="tx-band__poster" {...singleApproval.attrs}>
          <TokenMark symbol={singleApproval.symbol} logo={tokenLogo(chain, singleApproval.token)} danger={singleApproval.unlimited} />
          <div class="tx-band__poster-main">
            <span class={`tx-band__fig${singleApproval.unlimited ? ' tx-band__fig--danger' : ''}`}>
              {singleApproval.figure}
            </span>
            <span class="tx-band__token-meta">
              {singleApproval.metaKind} <ShortAddr value={singleApproval.token} />
            </span>
            {singleApproval.onTop && <span class="tx-band__token-meta">on top of its allowance</span>}
            {singleApproval.expiry && <span class="tx-band__token-meta">{singleApproval.expiry}</span>}
          </div>
        </div>
        <p class="tx-band__verb">{singleApproval.partyVerb}</p>
        <div class="tx-band__party">
          <AddrPic address={singleApproval.spender} size={32} />
          <div class="tx-band__party-text">
            <p class="tx-band__party-name">{singleApproval.partyRole}</p>
            <span class="t-small t-muted"><ShortAddr value={singleApproval.spender} /></span>
          </div>
        </div>
      </>
    )
  } else if (d.kind === 'approve') {
    bandContent = (
      <>
        <p class="tx-band__verb">Safe approval · approveHash</p>
        <p class="tx-band__fn">Approve Safe transaction</p>
        <span class="t-small t-muted">
          Hash <code>{d.hash.slice(0, 10)}…</code> on Safe <ShortAddr value={d.to} />
        </span>
      </>
    )
  } else if (d.kind === 'exec') {
    bandContent = (
      <>
        <p class="tx-band__verb">Safe execution · execTransaction</p>
        <p class="tx-band__fn">Execute Safe transaction</p>
        <span class="t-small t-muted">
          Safe <ShortAddr value={d.to} />
        </span>
      </>
    )
  } else if (d.kind === 'owners') {
    bandContent = (
      <>
        <p class="tx-band__verb">Safe signers</p>
        <p class="tx-band__fn">
          {d.change.kind === 'add'
            ? `Add signer (threshold ${d.change.threshold})`
            : d.change.kind === 'remove'
              ? `Remove signer (threshold ${d.change.threshold})`
              : d.change.kind === 'swap'
                ? 'Replace signer'
                : `Change threshold to ${d.change.threshold}`}
        </p>
        <span class="t-small t-muted">
          {d.change.kind === 'add' || d.change.kind === 'remove' ? (
            <ShortAddr value={d.change.owner} />
          ) : d.change.kind === 'swap' ? (
            <>
              <ShortAddr value={d.change.oldOwner} /> with <ShortAddr value={d.change.newOwner} />
            </>
          ) : (
            <ShortAddr value={wallet.safe} />
          )}
        </span>
      </>
    )
  } else if (d.kind === 'self') {
    bandContent = (
      <>
        <p class="tx-band__verb">Call to this Safe</p>
        <p class="tx-band__fn">{d.what}</p>
        <span class="t-small t-muted"><ShortAddr value={d.to} /></span>
      </>
    )
  } else if (d.kind === 'batch') {
    bandContent = (
      <>
        <p class="tx-band__verb">
          Batch{tx.value > 0n ? ` · ${exactUnits(tx.value, 18)} ETH sent` : ' · 0 ETH sent'}
        </p>
        <p class="tx-band__fn">{d.calls.length} calls in one transaction</p>
        <span class="t-small t-muted">All of them or none</span>
      </>
    )
  } else if (d.kind === 'cancel') {
    bandContent = (
      <>
        <p class="tx-band__verb">Cancel</p>
        <p class="tx-band__fn">Use nonce {String(tx.nonce)}</p>
        <span class="t-small t-muted">0 ETH sent to this wallet</span>
      </>
    )
  } else {
    bandContent = (
      <>
        <p class="tx-band__verb">
          {tx.operation === 1 ? 'Delegatecall' : 'Call'}
          {tx.value > 0n ? ` · ${exactUnits(tx.value, 18)} ETH sent` : ' · 0 ETH sent'}
        </p>
        <p class="tx-band__fn">{fnLabel}</p>
        <span class="t-small t-muted"><ShortAddr value={tx.to} /></span>
      </>
    )
  }

  const allowanceTokens = allowances.length > 0 && !isSingleApproval ? allowanceTokensOf(chain, allowances, est) : null
  const anyListAllowanceUnlimited =
    allowances.length > 0 &&
    !isSingleApproval &&
    allowances.some(a => (a.kind === 'all' ? a.approved : !!approvalUnlimited(a, est ? suppliesIn(est.tokens) : undefined)))
  const detailTokens = detailTokensOf(chain, d, est)

  return (
    <div class="tx-review" data-testid="flat-site-tx" data-kind={intent.kind}>
      <h2 class="sr-only">Review transaction</h2>
      <div class="tx-band" data-testid="tx-summary" data-approval={approvalAttr}>
        {bandContent}
      </div>

      {allowances.length > 0 && !isSingleApproval && allowanceTokens && (
        <div class={`tx-warn-bar${anyListAllowanceUnlimited ? ' tx-warn-bar--danger' : ''}`} data-testid="balance-changes-allowances">
          <p><strong>{allowances.length === 1 ? 'Allowance set by this transaction' : 'Allowances set by this transaction'}</strong></p>
          <ul class="moves">
            {allowances.map((a, i) => (
              <AllowanceLine key={i} a={a} tokens={allowanceTokens} held={est?.held ?? {}} it="your wallet" />
            ))}
          </ul>
        </div>
      )}

      {singleApproval?.above && (
        <div class="tx-warn-bar" data-testid="balance-change-above-held">
          <p>{APPROVAL_TEXTS.aboveHeld('your wallet')}</p>
        </div>
      )}

      {(decodeWarnings.length > 0 || singleApproval?.by === 'supply') && (
        <div class="tx-warn-bar tx-warn-bar--danger">
          {singleApproval?.by === 'supply' && (
            <p data-testid="allowance-practically-unlimited">
              <strong>Practically unlimited:</strong> more than all of this token that exists.
            </p>
          )}
          <DecodeWarnings d={decoding} reads={reads} />
        </div>
      )}

      {hits.map(h => (
        <div key={`${h.kind}${h.value}${h.list.name}`} class="tx-warn-bar tx-warn-bar--danger" data-testid="flat-site-listed" data-kind={h.kind} data-value={h.value}>
          <p><strong>Warning list match.</strong> <code>{h.value}</code> is on {h.list.name} ({h.list.date}).</p>
        </div>
      ))}

      {review.similar.map(address => (
        <div class="tx-warn-bar" key={address} data-testid="look-alike">
          <p><strong>Similar address.</strong> {TEXTS.similar}</p>
          <Addr label="Similar address" value={address} full />
        </div>
      ))}

      {estState === 'running' && (
        <p class="t-small t-muted" data-testid="balance-changes" data-state="running">Estimating balance changes…</p>
      )}

      {estState === 'ran' && <span data-testid="balance-changes" data-state="ran" hidden />}

      {s?.kind === 'used' && (
        <div class="tx-warn-bar" data-testid="balance-changes" data-state="used">
          <p>Not simulated: nonce {String(s.nonce)} is used already.</p>
        </div>
      )}

      {estState === 'error' && (
        <div class="tx-warn-bar" data-testid="balance-changes" data-state="error">
          <p data-testid="balance-changes-not-run" data-endpoint="down">
            <strong>Could not estimate balance changes.</strong>{' '}
            {BALANCE_TEXTS.endpointDownFixed(network, rpcHost ?? 'the RPC')}
          </p>
        </div>
      )}

      {s?.kind === 'not-run' && !s.endpoint && (
        <div class="tx-warn-bar" data-testid="balance-changes" data-state="not-run">
          <p data-testid="balance-changes-not-run">
            <strong>Could not estimate balance changes.</strong>{' '}
            At {est!.host}: {s.reason}. What it would move isn’t known.
          </p>
        </div>
      )}

      {s?.kind === 'not-run' && s.endpoint && (
        <div class="tx-warn-bar" data-testid="balance-changes" data-state="not-run">
          <p data-testid="balance-changes-not-run" data-endpoint="no-methods">
            <strong>Could not estimate balance changes.</strong>{' '}
            {BALANCE_TEXTS.endpointShort}.
          </p>
        </div>
      )}

      {s?.kind === 'checked' && (
        <div class="tx-warn-bar" data-testid="balance-changes" data-state="checked">
          <p data-testid="balance-changes-not-run" data-endpoint="no-methods" data-checked={s.success ? 'passes' : 'fails'}>
            <strong>Could not estimate balance changes.</strong>{' '}
            {BALANCE_TEXTS.endpointShort}.{' '}
            {s.success ? (
              BALANCE_TEXTS.checkedOk('your wallet')
            ) : (
              <strong data-testid="balance-changes-fails">
                {BALANCE_TEXTS.checkedFails('your wallet', s.reason)}
              </strong>
            )}
            {s.behind ? BALANCE_TEXTS.behindChecked : ''}
          </p>
        </div>
      )}

      {s?.kind === 'ran' && !s.success && (
        <div class="tx-warn-bar" data-testid="balance-changes" data-state="fails">
          <p data-testid="balance-changes-fails">
            <strong>Call would fail now.</strong>{' '}
            {BALANCE_TEXTS.fails(s.reason, hasFee)}
          </p>
        </div>
      )}

      {largeOutflows.map(o => {
        const { head, body } = outflowText(o, est!.tokens, 'your wallet', true)
        return (
          <div
            key={o.key}
            class="tx-warn-bar tx-warn-bar--danger"
            data-testid="large-outflow"
            data-asset={o.key}
            data-percent={o.share!.percent}
            data-refund={o.refund?.toString()}
            data-fee-only={o.feeOnly ? 'yes' : undefined}
          >
            <p><strong>{head}</strong> {body}</p>
          </div>
        )
      })}

      {!review.known && d.kind !== 'eth' && d.kind !== 'erc20' && !isDanger && (
        <div class="tx-warn-bar">
          <p>First time calling <ShortAddr value={tx.to} />. Check Details if you don’t recognise this contract.</p>
        </div>
      )}

      <div class="tx-receipt">
        <div class="tx-receipt__kv">
          <span class="tx-receipt__k">Wallet</span>
          <span class="tx-receipt__v">
            <AddrPic address={wallet.safe} size={16} />
            <span>Winterlock Wallet · <ShortAddr value={wallet.safe} /></span>
          </span>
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
            <Describe d={d} tokens={detailTokens} safe={wallet.safe} reads={reads} wallet />
            {tx.value > 0n && d.kind !== 'eth' && d.kind !== 'raw' && (
              <p class="t-small">
                With{' '}
                <strong>
                  <Amount value={tx.value} decimals={18} unit="ETH" round="up" />
                </strong>
                .
              </p>
            )}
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
