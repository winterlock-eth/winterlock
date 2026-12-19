// A site's transaction as the member reviews it in the flat wallet's side panel (#271), in the
// release's request screen (screens/dapp-ask.tsx and batch.tsx, CallsAsk): from your wallet, the
// call on the dusk band as a transaction's summary (batch.tsx, CallView) with what the app reads of
// it (lib/safe.ts's decoder, the bundled descriptions and selector names of lib/readable.ts), the
// balance changes from a run of the Safe transaction on the wallet's chain (balance-changes.tsx,
// BalanceChanges, with the flat wallet's own reader), the warning lists' entries for the site and
// the addresses the call names, and the wallet's own facts in a fold. The wallet has checked the
// call before this shows (lib/flat-dapps.ts): a listed target or fee address, a call that fails
// from the Safe and one to what controls the Safe never get here.
import { createContext } from 'preact'
import { useContext, useEffect, useState } from 'preact/hooks'
import { type Address, zeroAddress } from 'viem'
import { exactUnits, feeCeiling } from '../lib/amounts'
import type { Ctx } from '../lib/chain'
import type { SiteTx } from '../lib/flat-dapps'
import { flatCtx } from '../lib/flat-home'
import { flatNetworkName, isFlatTestnet } from '../lib/flat-networks'
import { connectFlat } from '../lib/flat-owner'
import { shownName } from '../lib/account-networks'
import type { EstimateState } from '../lib/balance-changes'
import { listedToken } from '../lib/flat-tokens'
import { bundledSelectors } from '../lib/selectors'
import { registry } from '../lib/erc7730'
import { callKey, callNames, parts } from '../lib/readable'
import { type Decoded, type SafeTx, decode } from '../lib/safe'
import { type Hit, listHits, targetsOf } from '../lib/warning-lists'
import { Addr, Amount, Panel, ShortAddr, summaryClass } from '../ui'
import { useWallet } from '../wallet-context'
import type { Tokens } from './approvals'
import { BalanceChanges } from './balance-changes'
import { CallView, TEXTS as BATCH } from './batch'
import { TEXTS as ASK } from './dapp-ask'
import { type Reads, ReadableBlock } from './readable'

const eth = (value: bigint) => exactUnits(value, 18) + ' ETH'

export const TEXTS = {
  ignored: 'The wallet ignores a site’s gas, fee and nonce fields: the Safe nonce comes from the chain and the fee from the relayer’s quote.',
  ignoredHere: (fields: string[]) => ` This site sent ${fields.join(', ')}.`,
  noFee: 'Anvil pays for execution. No fee is charged.',
  newPayee: 'New address. Compare every character with the one the site showed you.',
  similar: 'This is a different address from one this browser knows. Check for a copying mistake.',
  tree: 'This transaction uses a D6 one-time key.',
  device: 'This transaction uses the reusable device key.',
  /** the fold with the wallet's own facts of the transaction */
  details: 'Transaction details',
  checking: 'Checking the transaction, the Safe and the fee…',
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

/** The tokens of the wallet's list that the call names, for its summary (CallView). */
function tokensOf(chain: number, d: Decoded): Tokens {
  const token = d.kind === 'erc20' || d.kind === 'allowance' ? d.token : null
  const t = token && listedToken(chain, token)
  return t ? { [token.toLowerCase()]: { symbol: t.symbol, decimals: t.decimals } } : {}
}

/** A site's transaction: from your wallet, what it does, what it moves, and in a fold what it
 * costs and what the wallet changed or ignored. `onState`: where the balance changes' estimate
 * stands, for the signing hold's label (balance-changes.tsx, signLabel). `onTokens`: the ERC-20
 * tokens the simulation saw move, to note only on approval. */
export function SiteTxReview({ origin, chain, tx: site, onState, onTokens }: { origin: string; chain: number; tx: SiteTx; onState?: (s: EstimateState) => void; onTokens?: (tokens: Address[]) => void }) {
  const { review, tx, ignored } = site
  const { intent, wallet, quote } = review
  const d = decode(tx, wallet.safe).decoded
  const reads = useCallReads(chain, wallet.safe, tx)
  const network = flatShownName(chain)
  const read = useContext(FlatReader)
  return (
    <div data-testid="flat-site-tx" data-kind={intent.kind}>
      <Panel title={`From ${ASK.wallet}`}>
        <p class="t-small" data-testid="dapp-account">
          <ShortAddr value={wallet.safe} /> on {network}
        </p>
        {/* what the call does leads, on the dusk band as a transaction's summary does (batch.tsx) */}
        <div class={summaryClass(true)}>
          <p data-testid="calls-summary">{BATCH.oneCall}</p>
          <ol class="calls">
            <li data-testid="ask-call">
              <CallView call={{ to: tx.to, value: tx.value, data: tx.data }} safe={wallet.safe} tokens={tokensOf(chain, d)} reads={reads} />
            </li>
          </ol>
        </div>
        <ReadableBlock reads={reads} />
        {!review.known && <p class="t-small">{TEXTS.newPayee}</p>}
        {review.similar.map(address => (
          <div class="note note--pending" key={address} data-testid="look-alike">
            <p>{TEXTS.similar}</p>
            <Addr label="Similar address" value={address} full />
          </div>
        ))}
        <BalanceChanges chain={chain} safe={wallet.safe} tx={tx} relayer={!!quote} wallet onState={onState} onTokens={onTokens}
          reader={{ ctx: read, network }} />
        <Listed origin={origin} d={d} />
        <details class="disclosure t-small" data-testid="flat-site-details">
          <summary class="disclosure__summary">{TEXTS.details}</summary>
          <div class="disclosure__body">
            <p>{network} · Safe nonce {String(tx.nonce)}</p>
            <Addr label="From" value={wallet.safe} full />
            {quote ? <>
              <p data-testid="relayer-cost">Maximum fee <Amount value={quote.total} decimals={18} unit="ETH" round="fee" />.{intent.kind !== 'erc20' && <> Total at most <Amount value={tx.value + feeCeiling(quote.total, 18)} decimals={18} unit="ETH" round="exact" />.</>}</p>
              <Addr label="Fee recipient" value={quote.receiver} full />
            </> : <p data-testid="relayer-cost">{TEXTS.noFee}</p>}
            <p data-testid="flat-site-ignored" data-fields={ignored.join(',')}>{TEXTS.ignored}{ignored.length > 0 && TEXTS.ignoredHere(ignored)}</p>
            <p>{review.tree ? TEXTS.tree : TEXTS.device}</p>
            <p>Call data ({(tx.data.length - 2) / 2} bytes)</p>
            <code data-testid="flat-site-data">{tx.data}</code>
          </div>
        </details>
      </Panel>
    </div>
  )
}
