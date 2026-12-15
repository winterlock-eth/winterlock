// A site's transaction as the member reviews it in the flat wallet's side panel (#271): a token
// payment as the wallet's own Send review shows one, or a call with what the app reads of it
// (lib/safe.ts's decoder, the bundled descriptions and selector names of lib/readable.ts), the
// balance changes from a run of the Safe transaction on the local chain (lib/balance-changes.ts),
// and the warning lists' entries for the site and the addresses the call names. The wallet has
// checked the call before this shows (lib/flat-dapps.ts): a listed target or fee address, a call
// that fails from the Safe and one to what controls the Safe never get here.
import { useEffect, useState } from 'preact/hooks'
import { type Address, zeroAddress } from 'viem'
import { exactUnits, feeCeiling } from '../lib/amounts'
import { type Estimate, approvalsIn, assetKey, estimate, txKey } from '../lib/balance-changes'
import type { SiteTx } from '../lib/flat-dapps'
import { flatCtx } from '../lib/flat-home'
import { connectFlat } from '../lib/flat-owner'
import { listedToken } from '../lib/flat-tokens'
import { bundledSelectors } from '../lib/selectors'
import { registry } from '../lib/erc7730'
import { callKey, callNames, parts } from '../lib/readable'
import { type Decoded, type SafeTx, decode, mostPaid } from '../lib/safe'
import { type Hit, listHits, targetsOf } from '../lib/warning-lists'
import { Addr, Amount, Panel, ShortAddr } from '../ui'
import { useWallet } from '../wallet-context'
import { BALANCE_CHANGES_TITLE, TEXTS as CHANGES, amountText } from './balance-changes'
import { CallReading, type Reads, ReadableBlock } from './readable'
import { TransferSummary } from './transfer-fields'

const eth = (value: bigint) => exactUnits(value, 18) + ' ETH'

export const TEXTS = {
  ignored: 'The wallet ignores a site’s gas, fee and nonce fields: the Safe nonce comes from the chain and the fee from the relayer’s quote.',
  ignoredHere: (fields: string[]) => ` This site sent ${fields.join(', ')}.`,
  noFee: 'Anvil pays for execution. No fee is charged.',
  newPayee: 'New address. Compare every character with the one the site showed you.',
  similar: 'This is a different address from one this browser knows. Check for a copying mistake.',
  tree: 'This transaction uses a D6 one-time key.',
  device: 'This transaction uses the reusable device key.',
}

/** What the screen reads of the call (screens/readable.tsx's Reads) without the app's network
 * settings: the bundled descriptions and selector names only. */
function useCallReads(chain: number, safe: Address, tx: SafeTx): Reads | null {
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

/** Balance changes from one run of the Safe transaction on the local chain, as now. Warns only. */
function Changes({ chain, safe, tx }: { chain: number; safe: Address; tx: SafeTx }) {
  const [est, setEst] = useState<Estimate>()
  const [error, setError] = useState(false)
  useEffect(() => {
    let live = true
    connectFlat().then(local => estimate(flatCtx(local), safe, tx)).then(e => { if (live) setEst(e) }, () => { if (live) setError(true) })
    return () => { live = false }
  }, [safe, txKey(chain, safe, tx)])
  const s = est?.simulation
  const state = error ? 'error' : !s ? 'running' : s.kind === 'ran' ? (s.success ? 'ran' : 'fails') : s.kind
  const allowances = approvalsIn(tx)
  const fee = mostPaid(tx)
  return (
    <div class={`note${state === 'ran' ? '' : ' note--pending'}`} data-testid="flat-site-changes" data-state={state}>
      <p><strong>{BALANCE_CHANGES_TITLE}</strong> <span class="t-muted t-small">{CHANGES.titleTip}</span></p>
      {state === 'running' && <p class="t-muted t-small">Running it on the chain’s current state…</p>}
      {(error || s?.kind === 'not-run' || s?.kind === 'checked') && <p class="t-small">{CHANGES.noEstimate}: the local chain could not run it ahead of time.</p>}
      {s?.kind === 'ran' && !s.success && <p class="t-small cautionline">{CHANGES.fails(s.reason, fee > 0n)}</p>}
      {s?.kind === 'ran' && s.success && (
        <ul class="moves" data-testid="flat-site-moves">
          {s.moves.flatMap(m => ([['out', m.out], ['in', m.in]] as const).filter(([, v]) => v > 0n).map(([dir, v]) => (
            <li key={`${assetKey(m.asset)} ${dir}`} data-testid="balance-change" data-dir={dir} data-asset={assetKey(m.asset)} data-amount={v.toString()}>
              <strong class="mono">{dir === 'out' ? '−' : '+'}{amountText(m.asset, v, est!.tokens)}</strong> {dir === 'out' ? 'leaves your wallet' : 'enters your wallet'}
            </li>
          )))}
          {fee > 0n && <li data-testid="balance-change-fee" data-amount={fee.toString()}><strong class="mono">−<Amount value={fee} decimals={18} unit="ETH" round="fee" /></strong> {CHANGES.feeToRelayer}</li>}
          {!s.moves.length && fee === 0n && <li data-testid="balance-changes-none">{CHANGES.none(false)}</li>}
        </ul>
      )}
      {allowances.map((a, i) => a.kind === 'all' ? null : (
        <p key={i} class="t-small" data-testid="balance-change-allowance" data-spender={a.spender} data-amount={a.amount.toString()}>
          {CHANGES.allows[0]} <ShortAddr value={a.spender} /> {CHANGES.allows[1]} {tokenAmount(chain, a.token, a.amount)}
        </p>
      ))}
    </div>
  )
}

/** The warning lists' entries for the site and every address the call names. The wallet refuses
 * a listed target or fee address before review; these warn. */
function Listed({ origin, d }: { origin: string; d: Decoded }) {
  const { env } = useWallet()
  const [hits, setHits] = useState<Hit[]>([])
  const key = targetsOf(d).join(',')
  useEffect(() => {
    let live = true
    listHits(env.db, { site: origin, addresses: targetsOf(d) }).then(h => { if (live) setHits(h) }, () => {})
    return () => { live = false }
  }, [origin, key])
  return <>{hits.map(h => (
    <p key={`${h.kind}${h.value}${h.list.name}`} class="error" data-testid="flat-site-listed" data-kind={h.kind} data-value={h.value}>
      <code>{h.value}</code> is on the {h.list.name} warning list (this copy is from {h.list.date}).
    </p>
  ))}</>
}

/** A site's transaction: what it does, what it costs, and what the wallet changed or ignored. */
export function SiteTxReview({ origin, chain, tx: site }: { origin: string; chain: number; tx: SiteTx }) {
  const { review, tx, ignored } = site
  const { intent, wallet, quote } = review
  const d = decode(tx, wallet.safe).decoded
  const reads = useCallReads(chain, wallet.safe, tx)
  return (
    <div data-testid="flat-site-tx" data-kind={intent.kind}>
      {intent.kind === 'erc20' ? (
        <TransferSummary amount={intent.amount} decimals={intent.token.decimals} unit={intent.token.symbol} to={intent.to} token={intent.token.address} />
      ) : (
        <>
          <Addr label="Calls" value={tx.to} full testid="flat-site-target" />
          {tx.value > 0n && <p data-testid="flat-site-value">Sends {eth(tx.value)} with the call.</p>}
          <CallLine chain={chain} d={d} />
          <CallReading reads={reads} k={callKey(tx.to, tx.value, tx.data)} />
          <ReadableBlock reads={reads} />
          <details class="disclosure">
            <summary class="disclosure__summary"><span>Call data ({(tx.data.length - 2) / 2} bytes)</span></summary>
            <div class="disclosure__body"><code class="t-small" data-testid="flat-site-data">{tx.data}</code></div>
          </details>
        </>
      )}
      {!review.known && <p class="t-small">{TEXTS.newPayee}</p>}
      {review.similar.map(address => (
        <div class="note note--pending" key={address} data-testid="look-alike">
          <p>{TEXTS.similar}</p>
          <Addr label="Similar address" value={address} full />
        </div>
      ))}
      <Changes chain={chain} safe={wallet.safe} tx={tx} />
      <Listed origin={origin} d={d} />
      <Panel>
        <p>Local Anvil · chain {chain} · Safe nonce {String(tx.nonce)}</p>
        <Addr label="From" value={wallet.safe} full />
        {quote ? <>
          <p data-testid="relayer-cost">Maximum fee <Amount value={quote.total} decimals={18} unit="ETH" round="fee" />.{intent.kind !== 'erc20' && <> Total at most <Amount value={tx.value + feeCeiling(quote.total, 18)} decimals={18} unit="ETH" round="exact" />.</>}</p>
          <Addr label="Fee recipient" value={quote.receiver} full />
        </> : <p class="t-small" data-testid="relayer-cost">{TEXTS.noFee}</p>}
        <p class="t-small" data-testid="flat-site-ignored" data-fields={ignored.join(',')}>{TEXTS.ignored}{ignored.length > 0 && TEXTS.ignoredHere(ignored)}</p>
        <p class="t-small">{review.tree ? TEXTS.tree : TEXTS.device}</p>
      </Panel>
    </div>
  )
}
