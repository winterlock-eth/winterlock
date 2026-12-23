// A site's transaction in the unified Option D review layout (design/components.css, 58):
// the Send dusk band (.tx-band) on top showing what leaves/arrives, who receives or is allowed, or
// the call summary when no estimate is available; under it the Balance changes heading and the
// estimate's status, shared with BalanceChanges, while it runs, where there is none or it failed, and
// where nothing moves: once the band shows what moves, nothing is left to say there, and the heading
// stands over the exact moves in Details; security-critical decoded calls (execTransaction, batch, approve,
// owners, self, a raw call whose moves aren't known) visible outside Details; warnings only when
// present; and a compact structured receipt below (.tx-receipt: Wallet, Fee, Total at most, inline
// Details dropdown with a contract call's reading once the band says what it moves, exact moves,
// network, nonce, fee receiver, ignored fields, signing key and calldata).
import { Fragment, createContext } from 'preact'
import { useContext, useEffect, useLayoutEffect, useMemo, useRef, useState } from 'preact/hooks'
import { type Address, isAddressEqual, zeroAddress } from 'viem'
import { type Approval, TEXTS as APPROVAL_TEXTS, suppliesIn } from '../lib/approvals'
import { exactUnits, feeCeiling } from '../lib/amounts'
import { type Asset, type Estimate, type EstimateState, type TokenInfo, approvalsIn, assetKey } from '../lib/balance-changes'
import type { Ctx } from '../lib/chain'
import type { SiteTx } from '../lib/flat-dapps'
import { flatCtx } from '../lib/flat-home'
import { flatNetworkName, isFlatTestnet } from '../lib/flat-networks'
import { connectFlat } from '../lib/flat-owner'
import { shownName } from '../lib/account-networks'
import { flatTokens, listedToken } from '../lib/flat-tokens'
import { checkKnownAddress } from '../lib/recipient-book'
import { bundledSelectors } from '../lib/selectors'
import { type Registry, registry } from '../lib/erc7730'
import { addressesIn, addressesOfTx, callKey, callNames, namedInline, parts, undescribed } from '../lib/readable'
import { type Decoded, type SafeTx, decode, tokensOf as decodedTokensOf } from '../lib/safe'
import { submitStrip } from '../lib/submit-strip'
import { tokenLogo } from '../lib/token-logos'
import { type Hit, listHits, targetsOf } from '../lib/warning-lists'
import { Addr, AddrBlocks, AddrPic, Amount, ShortAddr } from '../ui'
import { useWallet } from '../wallet-context'
import type { Tokens } from './approvals'
import {
  AllowanceLine,
  AmountOf,
  BalanceChangesTitle,
  EstimateStatusNote,
  approvalDetails,
  outflowText,
  useBalanceEstimate,
} from './balance-changes'
import { sheetLeaves } from './pay-motion'
import { CallReading, type Reads, ReadableBlock } from './readable'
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
}

/** How the review reads the wallet's chain for its balance changes: the flat wallet's own
 * (connectFlat), or the play page's sample chain (play/catalog.tsx). */
export const FlatReader = createContext<() => Promise<Ctx>>(() => connectFlat().then(flatCtx))

/** The network as the flat wallet's screens name it: a test network as the build shows it
 * (lib/account-networks.ts, shownName), else the local chain. */
export const flatShownName = (chain: number): string => (isFlatTestnet(chain) ? shownName(chain) : flatNetworkName(chain))

/** What the screen reads of the call (screens/readable.tsx's Reads) without the app's network
 * settings: the bundled descriptions and selector names, with token labels from the wallet's list
 * and the balance estimate. */
export function useCallReads(chain: number, safe: Address, tx: SafeTx, estTokens?: Record<string, TokenInfo>): Reads | null {
  const [base, setBase] = useState<{ found: Reads['found']; reg: Registry } | null>(null)
  useEffect(() => {
    let live = true
    Promise.all([registry(), bundledSelectors()]).then(([reg, list]) => {
      if (!live) return
      const ps = parts(reg, list, chain, safe, tx)
      const readings = ps.flatMap(p => ('reading' in p.result ? [p.result.reading] : []))
      const addresses = new Set<Address>([...addressesOfTx(tx, safe), ...ps.map(p => p.to), ...readings.flatMap(addressesIn)])
      const found: Reads['found'] = {
        parts: ps,
        typed: null,
        addresses: [...addresses].filter(a => a.toLowerCase() !== safe.toLowerCase()),
        tokens: [],
        inline: namedInline(tx, safe, readings),
      }
      setBase({ found, reg })
    }, () => {})
    return () => { live = false }
  }, [chain, safe, tx.to, tx.value, tx.operation, tx.data])

  return useMemo(() => {
    if (!base) return null
    const tokens: Reads['ctx']['tokens'] = {}
    for (const t of flatTokens(chain)) tokens[t.address.toLowerCase()] = { symbol: t.symbol, decimals: t.decimals }
    if (estTokens) {
      for (const [k, info] of Object.entries(estTokens)) {
        if (info.symbol !== undefined && info.decimals !== undefined) {
          tokens[k] = { symbol: info.symbol, decimals: info.decimals }
        }
      }
    }
    const { found, reg } = base
    return {
      found,
      ctx: { safe, wallet: true, chain, reg, tokens, names: {} },
      looked: {},
      names: callNames(found.parts, {}),
      byKey: new Map(found.parts.map(p => [callKey(p.to, p.value, p.data), p])),
    }
  }, [base, chain, safe, estTokens])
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

/** Token metadata (from estimate or the wallet's listed tokens) for Describe. */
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

/** Token metadata from estimate readings plus the wallet's listed tokens, for AmountOf and approvals. */
function mergedTokensOf(chain: number, est: Estimate | null, allowances: Approval[]): Record<string, TokenInfo> {
  const out: Record<string, TokenInfo> = { ...(est?.tokens ?? {}) }
  const addListed = (token: Address) => {
    const listed = listedToken(chain, token)
    if (!listed) return
    const k = token.toLowerCase()
    out[k] = {
      ...out[k],
      symbol: out[k]?.symbol ?? listed.symbol,
      decimals: out[k]?.decimals ?? listed.decimals,
    }
  }
  if (est?.simulation.kind === 'ran' && est.simulation.success) {
    for (const m of est.simulation.moves) if (m.asset.kind === 'erc20') addListed(m.asset.token)
  }
  for (const a of allowances) if (a.kind !== 'all') addListed(a.token)
  return out
}

type MoveView = {
  key: string
  asset: Asset
  token: Address | null
  symbol: string
  amount: bigint
  dir: 'out' | 'in'
}

function moveViewsOf(chain: number, est: Estimate, tokens: Record<string, TokenInfo>): MoveView[] {
  if (est.simulation.kind !== 'ran' || !est.simulation.success) return []
  const out: MoveView[] = []
  for (const m of est.simulation.moves) {
    const token = m.asset.kind === 'eth' ? null : m.asset.token
    const info: TokenInfo = token ? (tokens[token.toLowerCase()] ?? {}) : { symbol: 'ETH', decimals: 18 }
    const listed = m.asset.kind === 'erc20' ? listedToken(chain, m.asset.token) : undefined
    const symbol =
      m.asset.kind === 'eth'
        ? 'ETH'
        : m.asset.kind === 'erc20'
          ? (info.symbol ?? listed?.symbol ?? 'tokens')
          : (info.symbol ?? 'NFT')
    const key = assetKey(m.asset)
    if (m.out > 0n) out.push({ key, asset: m.asset, token, symbol, amount: m.out, dir: 'out' })
    if (m.in > 0n) out.push({ key, asset: m.asset, token, symbol, amount: m.in, dir: 'in' })
  }
  return out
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

/** A site's transaction in Option D: dusk band with what moves/approves/calls, Balance changes
 * heading & status, security-critical decoded call summary outside the fold, warnings only when
 * present, and a compact receipt list below with inline Details. */
export function SiteTxReview({
  origin,
  chain,
  tx: site,
  onState,
  onWarned,
}: {
  origin: string
  chain: number
  tx: SiteTx
  onState?: (s: EstimateState) => void
  onWarned?: (warned: boolean) => void
}) {
  const { env } = useWallet()
  const { review, tx, ignored } = site
  const { intent, wallet, quote } = review
  const network = flatShownName(chain)
  const read = useContext(FlatReader)

  const { est, error: estError, host: rpcHost, state: estState } = useBalanceEstimate(chain, wallet.safe, tx, env.db, read, onState)
  const decoding = decode(tx, wallet.safe, false, est ? suppliesIn(est.tokens) : undefined)
  const d = decoding.decoded
  const reads = useCallReads(chain, wallet.safe, tx, est?.tokens)

  const s = est?.simulation
  const allowances = !(s?.kind === 'ran' && !s.success) ? approvalsIn(tx) : []
  const mergedTokens = useMemo(() => mergedTokensOf(chain, est, allowances), [chain, est, allowances.length])
  const moves = est ? moveViewsOf(chain, est, mergedTokens) : []
  const outs = moves.filter(m => m.dir === 'out')
  const ins = moves.filter(m => m.dir === 'in')

  const [hits, setHits] = useState<Hit[]>([])
  const hitTargets = [...targetsOf(d), ...moves.flatMap(m => (m.token ? [m.token] : []))]
  const hitKey = hitTargets.join(',')
  useEffect(() => {
    let live = true
    setHits([])
    listHits(env.db, { site: origin, addresses: hitTargets }).then(h => { if (live) setHits(h) }, () => {})
    return () => { live = false }
  }, [origin, hitKey])

  // For an unlisted ERC-20 transfer(), siteIntent produced kind === 'call' so review.known checked
  // tx.to (the token contract), not d.to (the recipient). Check d.to against the wallet's known
  // addresses too so unseen recipients and look-alikes are flagged.
  const needsRecipientCheck = d.kind === 'erc20' && intent.kind === 'call'
  const erc20Recipient = d.kind === 'erc20' ? d.to : null
  const ownRecipient = needsRecipientCheck && erc20Recipient !== null && (isAddressEqual(erc20Recipient, wallet.safe) || isAddressEqual(erc20Recipient, wallet.owner))
  const [recipientCheck, setRecipientCheck] = useState<{ known: boolean; similar: Address[] } | null>(null)
  useEffect(() => {
    if (!needsRecipientCheck || ownRecipient || !erc20Recipient) {
      setRecipientCheck(null)
      return
    }
    let live = true
    setRecipientCheck(null)
    checkKnownAddress(env.db, [wallet.safe, wallet.owner], erc20Recipient).then(
      res => { if (live) setRecipientCheck(res) },
      () => { if (live) setRecipientCheck({ known: false, similar: [] }) },
    )
    return () => { live = false }
  }, [env.db, needsRecipientCheck, ownRecipient, erc20Recipient, wallet.safe, wallet.owner])

  useEffect(() => onWarned?.(hits.length > 0), [hits.length])

  const isDanger = hits.length > 0
  const hitAddresses = new Set(hits.filter(h => h.kind === 'address').map(h => h.value.toLowerCase()))
  const recipientKnown = needsRecipientCheck ? (ownRecipient || (recipientCheck?.known ?? false)) : review.known
  const similarAddresses = [...new Set([...review.similar, ...(recipientCheck?.similar ?? [])])]
  const hasFee = !!quote
  const totalEth = quote && (intent.kind === 'eth' || tx.value > 0n) ? tx.value + feeCeiling(quote.total, 18) : null
  const largeOutflows = est?.outflows.filter(o => o.share?.large) ?? []
  const decodeWarnings = undescribed(decoding, reads?.names ?? new Map())
  const fnLabel = verifiedFnLabel(d, reads)
  const detailsTag = d.kind === 'batch' ? `${d.calls.length} calls` : `${fnLabel} · 1 call`
  const approvalAttr = d.kind === 'allowance' ? 'approve' : d.kind === 'approval' ? d.approval.kind : undefined

  const renderMove = (m: MoveView, cls = '') => {
    const unlisted = m.asset.kind === 'erc20' && !listedToken(chain, m.asset.token)
    const danger = m.token !== null && hitAddresses.has(m.token.toLowerCase())
    const round = m.dir === 'out' ? 'up' : 'down'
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
          <span class={`tx-band__fig${danger ? ' tx-band__fig--danger' : cls}`}>
            <AmountOf a={m.asset} amount={m.amount} tokens={mergedTokens} round={round} />
          </span>
          {m.token && (
            <span class="tx-band__token-meta">
              {m.asset.kind === 'erc20' ? 'token' : 'collection'} <ShortAddr value={m.token} />
              {unlisted && ', not on the wallet’s list'}
            </span>
          )}
        </div>
      </div>
    )
  }

  const isSingleApproval = d.kind !== 'eth' && d.kind !== 'erc20' && outs.length === 0 && ins.length === 0 && allowances.length === 1
  const singleApproval = isSingleApproval ? approvalDetails(allowances[0], mergedTokens, est?.held ?? {}) : null
  const directUnlistedToken = d.kind === 'erc20' && !listedToken(chain, d.token) ? d.token : null

  let bandContent
  if (d.kind === 'eth' || d.kind === 'erc20') {
    const token = d.kind === 'erc20' ? d.token : null
    const listed = token ? listedToken(chain, token) : undefined
    const symbol = token ? (est?.tokens[token.toLowerCase()]?.symbol ?? listed?.symbol ?? 'tokens') : 'ETH'
    const decimals = token ? (est?.tokens[token.toLowerCase()]?.decimals ?? listed?.decimals) : 18
    const amount = d.kind === 'erc20' ? d.amount : tx.value
    const to = d.kind === 'erc20' ? d.to : tx.to
    const tokenDanger = token !== null && hitAddresses.has(token.toLowerCase())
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
          <TokenMark symbol={symbol} logo={tokenLogo(chain, token)} danger={tokenDanger} />
          <div class="tx-band__poster-main">
            <span class={`tx-band__fig tx-band__fig--xl${tokenDanger ? ' tx-band__fig--danger' : ''}`}>
              {decimals !== undefined ? (
                <Amount value={amount} decimals={decimals} unit={symbol} round="exact" />
              ) : (
                <>
                  {String(amount)} <span class="tx-band__unit">units of the token</span>
                </>
              )}
            </span>
            {token && (
              <span class="tx-band__token-meta">
                token <ShortAddr value={token} />
                {!listed && ', not on the wallet’s list'}
              </span>
            )}
          </div>
        </div>
        <p class="tx-band__verb">to</p>
        <div class="tx-band__party">
          <AddrPic address={to} size={32} />
          <div class="tx-band__party-text">
            {!recipientKnown && <p class="tx-band__party-name">New address</p>}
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
    const allInNft = ins.every(m => m.asset.kind === 'erc721' || m.asset.kind === 'erc1155')
    const verb1 = allowances.length > 0 ? 'Approve & swap' : 'Swap'
    const verb2 = allInNft ? 'for' : 'for about'
    bandContent = (
      <>
        <p class="tx-band__verb">{verb1}</p>
        {outs.map(m => renderMove(m))}
        <p class="tx-band__verb">{verb2}</p>
        {ins.map(m => renderMove(m, ' tx-band__fig--in'))}
        <p class="tx-band__verb">via</p>
        <span class="t-small t-muted"><ShortAddr value={tx.to} /></span>
      </>
    )
  } else if (outs.length === 0 && ins.length > 0) {
    bandContent = (
      <>
        <p class="tx-band__verb">Receive</p>
        {ins.map(m => renderMove(m, ' tx-band__fig--in'))}
        <p class="tx-band__verb">via</p>
        <span class="t-small t-muted"><ShortAddr value={tx.to} /></span>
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
    const unlisted = singleApproval.metaKind === 'token' && !listedToken(chain, singleApproval.target)
    bandContent = (
      <>
        <p class="tx-band__verb">{singleApproval.bandVerb}</p>
        <div class="tx-band__poster" {...singleApproval.attrs}>
          <TokenMark symbol={singleApproval.symbol} logo={tokenLogo(chain, singleApproval.target)} danger={singleApproval.unlimited} />
          <div class="tx-band__poster-main">
            <span class={`tx-band__fig${singleApproval.unlimited ? ' tx-band__fig--danger' : ''}`}>
              {singleApproval.bandFigure}
            </span>
            <span class="tx-band__token-meta">
              {singleApproval.metaKind} <ShortAddr value={singleApproval.target} />
              {unlisted && ', not on the wallet’s list'}
            </span>
            {singleApproval.onTop && <span class="tx-band__token-meta">on top of its allowance</span>}
            {singleApproval.expiry && <span class="tx-band__token-meta">until {singleApproval.expiry}</span>}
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

  const anyListAllowanceUnlimited =
    allowances.length > 0 &&
    !isSingleApproval &&
    allowances.some(a => approvalDetails(a, mergedTokens, est?.held ?? {}).unlimited)
  const detailTokens = detailTokensOf(chain, d, est)

  const rawKey = d.kind === 'raw' ? callKey(d.to, d.value, d.data) : null
  const rawDescribed = rawKey !== null && !!reads?.names.get(rawKey)?.described
  const hasRegistryReading = !!reads?.found.parts.some(p => 'reading' in p.result)
  const hasCallBox =
    d.kind === 'raw' ||
    d.kind === 'exec' ||
    d.kind === 'batch' ||
    d.kind === 'approve' ||
    d.kind === 'self' ||
    d.kind === 'owners' ||
    hasRegistryReading
  // what moves is on the band: no heading with nothing under it (Q398)
  const onBand = estState === 'ran' && moves.length > 0
  // a call (a site's swap, mostly) whose moves the estimate shows, or is still reading: the band says
  // what leaves and arrives and the warnings stand under it, so how the call reads folds into Details
  const foldCall =
    d.kind === 'raw' &&
    tx.operation === 0 &&
    !reads?.found.parts.some(p => 'reading' in p.result && p.result.reading.warnings.length > 0) &&
    (estState === 'running' || onBand)
  // the called contract in full where the band names it short: an approval's token or operator
  // contract, an unlisted token's (a hover title is no help on touch)
  const showTarget = !hasCallBox && (d.kind === 'allowance' || d.kind === 'approval' || directUnlistedToken !== null)

  const changes = { 'data-testid': 'balance-changes', 'data-state': estState, 'data-method': s?.kind === 'ran' ? s.method : undefined }
  const changesTitle = (
    <p class="t-small t-muted">
      <BalanceChangesTitle behind={s?.kind === 'ran' && !!s.behind} />
    </p>
  )

  const callBox = hasCallBox && (
    <div class="stack stack--sm" data-testid="flat-site-call">
      {d.kind === 'raw' ? (
        <>
          {!rawDescribed && (
            <>
              <p>
                <span class="state-mark state-mark--chip state-mark--danger">raw call</span>
              </p>
              <CallLine chain={chain} d={d} />
            </>
          )}
          <CallReading reads={reads} k={rawKey!} />
          <Addr label="Calls" value={d.to} full testid="flat-site-target" />
          <ReadableBlock reads={reads} />
        </>
      ) : (
        <>
          <Describe d={d} tokens={detailTokens} safe={wallet.safe} reads={reads} wallet />
          <Addr label="Calls" value={tx.to} full testid="flat-site-target" />
          <ReadableBlock reads={reads} />
        </>
      )}
    </div>
  )

  // where its transaction, signed and saved, goes out as this leaves (lib/submit-strip.ts), how its
  // sheet gives way to the strip (pay-motion.ts); the page still holds it as this cleans up
  const at = useRef<HTMLDivElement>(null)
  useLayoutEffect(() => {
    const [el, before] = [at.current!, submitStrip()?.hash]
    return () => {
      const strip = submitStrip()
      const sheet = el.closest?.<HTMLElement>('.bar-sheet')
      if (strip?.delivering && strip.hash !== before && sheet) sheetLeaves(sheet, strip.hash)
    }
  }, [])

  return (
    <div ref={at} class="tx-review" data-testid="flat-site-tx" data-kind={intent.kind}>
      <h2 class="sr-only">Review transaction</h2>
      <div class="tx-band" data-testid="tx-summary" data-approval={approvalAttr}>
        {bandContent}
      </div>

      {!onBand && (
        <div class="stack stack--sm" {...changes}>
          {changesTitle}
          <EstimateStatusNote
            state={estState}
            est={est}
            error={estError}
            host={rpcHost}
            chainName={network}
            it="your wallet"
            fixed
            hasFee={hasFee}
            bar
          />
        </div>
      )}

      {hasCallBox && !foldCall && <div class="note t-small">{callBox}</div>}

      {showTarget && (
        <div class="note t-small stack stack--sm">
          <Addr label="Calls" value={tx.to} full testid="flat-site-target" />
        </div>
      )}

      {allowances.length > 0 && !isSingleApproval && (
        <div class={`tx-warn-bar${anyListAllowanceUnlimited ? ' tx-warn-bar--danger' : ''}`} data-testid="balance-changes-allowances">
          <p><strong>{allowances.length === 1 ? 'Allowance set by this transaction' : 'Allowances set by this transaction'}</strong></p>
          <ul class="moves">
            {allowances.map((a, i) => (
              <AllowanceLine
                key={i}
                a={a}
                tokens={mergedTokens}
                held={est?.held ?? {}}
                it="your wallet"
                unlisted={a.kind !== 'all' && !listedToken(chain, a.token)}
              />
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

      {directUnlistedToken && (
        <div class="tx-warn-bar" data-testid="unlisted-token">
          <p>
            <strong>Unlisted token.</strong>{' '}
            <ShortAddr value={directUnlistedToken} /> is not on the wallet’s list
            {intent.kind === 'call' && !review.known ? ', and this token contract is a new address' : ''}.
            Its symbol and decimals come from the contract itself.
          </p>
        </div>
      )}

      {(d.kind === 'eth' || d.kind === 'erc20') && !recipientKnown && (
        <div class="tx-warn-bar" data-testid="new-payee">
          <p>{TEXTS.newPayee}</p>
        </div>
      )}

      {similarAddresses.map(address => (
        <div class="tx-warn-bar" key={address} data-testid="look-alike">
          <p><strong>Similar address.</strong> {TEXTS.similar}</p>
          <Addr label="Similar address" value={address} full />
        </div>
      ))}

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
            {foldCall && callBox}
            {!hasCallBox && (
              <>
                <Describe d={d} tokens={detailTokens} safe={wallet.safe} reads={reads} wallet />
                <ReadableBlock reads={reads} />
              </>
            )}
            {onBand && (
              <div class="stack stack--sm" {...changes}>
                {changesTitle}
                <dl class="kv" data-testid="flat-site-exact-moves">
                  {moves.map(m => (
                    <Fragment key={`${m.key}:${m.dir}`}>
                      <dt>{m.dir === 'out' ? 'Leaves (exact)' : 'Enters (exact)'}</dt>
                      <dd>
                        <AmountOf a={m.asset} amount={m.amount} tokens={mergedTokens} round="exact" />
                      </dd>
                    </Fragment>
                  ))}
                </dl>
              </div>
            )}
            {tx.value > 0n && d.kind !== 'eth' && d.kind !== 'raw' && (
              <p class="t-small">
                With{' '}
                <strong>
                  <Amount value={tx.value} decimals={18} unit="ETH" round="exact" />
                </strong>
                .
              </p>
            )}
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
