// The flat wallet's Home, token pages and Activity for its local Safe (#270): the redesign's
// presentational pieces (safe-home.tsx, safe-shared.tsx, activity.tsx) over read-only data
// (lib/flat-home.ts). Nothing here signs, enrolls or writes to a relayer: Send and Receive open the
// wallet's own routes. What the flat wallet doesn't support yet has no place here: no queue or To
// sign, signers and threshold, connected sites, WalletConnect, Safe settings or guards.
// browser-wallet.tsx reads and checks the Safe before any of these screens opens.

import { useEffect, useState } from 'preact/hooks'
import type { Address } from 'viem'
import { type ActivityEntry, byDay } from '../lib/activity'
import { short } from '../lib/chain'
import { type FlatActivity as FlatActivityData, readFlatActivity, readFlatHoldings, readFlatToken } from '../lib/flat-home'
import { type FlatAccount, connectFlat } from '../lib/flat-owner'
import type { Held } from '../lib/held-tokens'
import { type Asset, type Quotes, coinOf, pricedTokens, quotesFor, totalOf, usdOf, usdText } from '../lib/prices'
import { tokenLogo } from '../lib/token-logos'
import { RoundAction, Screen } from '../ui'
import { useWallet } from '../wallet-context'
import { Row, TEXTS as ACTIVITY_TEXTS, pastRow } from './activity'
import { DollarFigure, FigureReading, Horizon, PosterFigure } from './safe-home'
import { TokenList, TokenMark, TokenRowsReading } from './safe-shared'
import { TEXTS as TOKEN_TEXTS, knownLabel, routeToken } from './token'

/** The sentences this file adds, in one place for the wording read. */
export const TEXTS = {
  /** under the balance: where the wallet is */
  where: (network: string) => `${network} · Test funds only`,
  /** under Activity's list, where the transfers in weren't read from the chain's start */
  range: (blocks: bigint) => `Transfers into this Safe are read from the last ${blocks.toLocaleString('en-US')} blocks.`,
}

const homeOf = (chain: number, safe: Address) => `/safe/${chain}/${safe}`
/** On a test network tokens have no price, and no dollar value is shown. */
const unpriced = (chain: number) => !pricedTokens(chain).length

/** The wallet's Home: reads what the Safe holds beyond its ETH, and the prices where the chain has
 * any. A site's request opens over it from the screen bar (screens/flat-sites.tsx). */
export function FlatHome(props: { wallet: FlatAccount; chain: number; network: string }) {
  const { env } = useWallet()
  const { wallet, chain } = props
  const [held, setHeld] = useState<Held[]>([])
  const [read, setRead] = useState(false)
  const [quotes, setQuotes] = useState<Quotes | null | undefined>(unpriced(chain) ? null : undefined)
  const [error, setError] = useState('')
  useEffect(() => {
    let live = true
    connectFlat()
      .then((local) => readFlatHoldings(env.db, local, wallet.safe))
      .then(
        (h) => live && setHeld(h),
        (e) => live && setError(short(e)),
      )
      .finally(() => live && setRead(true))
    if (!unpriced(chain))
      quotesFor(env.db, chain).then(
        (q) => live && setQuotes(q),
        () => live && setQuotes(null),
      )
    return () => {
      live = false
    }
  }, [env, wallet])
  return (
    <FlatHomeView chain={chain} safe={wallet.safe} eth={wallet.balance} held={held} read={read} quotes={quotes} network={props.network} error={error} />
  )
}

/** Home's balance and tokens: the poster (the total in dollars where the tokens have prices, else
 * the ETH), the flat horizon, Send, Receive and Activity, then each token, a link to its page.
 * `quotes` undefined while they are read, null where there are none. */
export function FlatHomeView(props: { chain: number; safe: Address; eth: bigint; held: Held[]; read: boolean; quotes: Quotes | null | undefined; network: string; error?: string }) {
  const { chain, safe, eth, held, quotes } = props
  const here = homeOf(chain, safe)
  const assets: Asset[] = [{ token: null, symbol: 'ETH', decimals: 18, balance: eth }, ...held]
  // the total waits for the tokens, so that it doesn't change as they come in
  const total = quotes && props.read ? totalOf(chain, assets, quotes) : null
  return (
    <>
      <section class="poster" aria-label="Balance">
        {total ? <DollarFigure usd={total.usd} left={total.left} /> : <PosterFigure value={eth} decimals={18} unit="ETH" testid="balance-figure" />}
        <p class="poster__sub">{TEXTS.where(props.network)}</p>
        {unpriced(chain) && (
          <p class="poster__sub" data-testid="no-price">
            {TOKEN_TEXTS.testnet}
          </p>
        )}
      </section>
      <Horizon points={null} />
      <div class="wallet-actions wallet-actions--poster">
        <RoundAction icon="send" label="Send" primary href={`#${here}/send`} testid="new-transfer" />
        <RoundAction icon="receive" label="Receive" href={`#${here}/receive`} testid="go-receive" />
        <RoundAction icon="activity" label="Activity" href={`#${here}/activity`} testid="activity-action" />
      </div>
      {props.error && <p class="error">{props.error}</p>}
      {props.read ? <TokenList chain={chain} safe={safe} eth={eth} usdc={null} usdcToken={null} held={held} read quotes={quotes} /> : <TokenRowsReading />}
    </>
  )
}

/** A token's page, at /safe/{chain}/{safe}/token/{address, or "native"}: reads the amount held and
 * the token's symbol and decimals; the Safe's ETH is the wallet's, read already. */
export function FlatToken(props: { wallet: FlatAccount; chain: number; token: string; network: string }) {
  const { env } = useWallet()
  const { wallet, chain } = props
  const token = routeToken(props.token)
  const [label, setLabel] = useState(token === undefined ? null : knownLabel(chain, token))
  const [balance, setBalance] = useState<bigint | null>(token === null ? wallet.balance : null)
  const [quotes, setQuotes] = useState<Quotes | null>(null)
  const [error, setError] = useState<string | null>(token === undefined ? TOKEN_TEXTS.notToken : null)
  useEffect(() => {
    let live = true
    if (token)
      connectFlat()
        .then((local) => readFlatToken(local, wallet.safe, token))
        .then(
          (t) => {
            if (!live) return
            if (!t) return setError(TOKEN_TEXTS.notToken)
            setLabel({ symbol: t.symbol, decimals: t.decimals })
            setBalance(t.balance)
          },
          (e) => live && setError(short(e)),
        )
    if (token !== undefined && coinOf(chain, token))
      quotesFor(env.db, chain).then(
        (q) => live && setQuotes(q),
        () => {},
      )
    return () => {
      live = false
    }
  }, [])
  return <FlatTokenView chain={chain} safe={wallet.safe} token={token ?? null} label={label} balance={balance} quotes={quotes} network={props.network} error={error} />
}

/** The token's page (design/components.css, 47): its mark, the amount held as the poster and its
 * value where it has a price, else a line that says it has none; Send and Receive; the network and
 * the contract; See in Activity. `label` and `balance` null while they are read. */
export function FlatTokenView(props: { chain: number; safe: Address; token: Address | null; label: { symbol: string; decimals: number } | null; balance: bigint | null; quotes: Quotes | null; network: string; error?: string | null }) {
  const { chain, token, label, balance } = props
  const here = homeOf(chain, props.safe)
  const symbol = label?.symbol
  const value = props.quotes && label && balance !== null ? usdOf(chain, { token, symbol: label.symbol, decimals: label.decimals, balance }, props.quotes) : null
  // the amount held while it is read: its figure's place held (design/components.css, 59)
  const reading = !props.error && (!label || balance === null)
  return (
    <Screen title={symbol ?? TOKEN_TEXTS.title} back="/" testid="token" data={{ token: token ?? 'native', chain: String(chain) }}>
      {props.error ? (
        <p class="error" data-testid="token-error">
          {props.error}
        </p>
      ) : (
        <section class="poster token-head" aria-label={TOKEN_TEXTS.head(symbol ?? TOKEN_TEXTS.title)} data-testid="token-head" aria-busy={reading ? 'true' : undefined}>
          <span class="token-head__mark">
            <TokenMark symbol={symbol ?? '?'} logo={tokenLogo(chain, token)} />
          </span>
          {label && balance !== null ? <PosterFigure value={balance} decimals={label.decimals} unit={label.symbol} testid="token-amount" /> : <FigureReading />}
          {value !== null && (
            <p class="poster__sub" data-testid="token-usd" data-usd={value.toFixed(2)}>
              ${usdText(value)}
            </p>
          )}
          {!coinOf(chain, token) && (
            <p class="poster__sub" data-testid="no-price">
              {unpriced(chain) ? TOKEN_TEXTS.testnet : TOKEN_TEXTS.noPrice}
            </p>
          )}
          {reading && (
            <p class="sr-only" role="status" data-testid="token-status">
              {TOKEN_TEXTS.reading}
            </p>
          )}
        </section>
      )}
      <div class="wallet-actions wallet-actions--poster">
        <RoundAction icon="send" label="Send" primary disabled={!!props.error} href={`#${here}/send`} testid="token-send" />
        <RoundAction icon="receive" label="Receive" href={`#${here}/receive`} testid="token-receive" />
      </div>
      <dl class="kv token-facts" data-testid="token-facts">
        <div class="kv__row">
          <dt>{TOKEN_TEXTS.network}</dt>
          <dd data-testid="token-network" data-chain={chain}>
            {props.network}
          </dd>
        </div>
        <div class="kv__row">
          <dt>{TOKEN_TEXTS.contract}</dt>
          <dd data-testid="token-contract" data-token={token ?? undefined}>
            {token ? <code>{token}</code> : TOKEN_TEXTS.native(symbol ?? 'ETH')}
          </dd>
        </div>
      </dl>
      <a class="more-link" href={`#${here}/activity`} data-testid="token-activity">
        {TOKEN_TEXTS.activity}
      </a>
    </Screen>
  )
}

/** The Safe's Activity: reads the wallet's payments and the transfers in (lib/flat-home.ts). */
export function FlatActivity(props: { wallet: FlatAccount; chain: number }) {
  const { env } = useWallet()
  const [list, setList] = useState<FlatActivityData | null>(null)
  const [error, setError] = useState('')
  const [k, setK] = useState(0)
  useEffect(() => {
    let live = true
    setError('')
    connectFlat()
      .then((local) => readFlatActivity(env.db, local, props.wallet.safe))
      .then(
        (l) => live && setList(l),
        (e) => live && setError(short(e)),
      )
    return () => {
      live = false
    }
  }, [env, props.wallet, k])
  return <FlatActivityView chain={props.chain} list={list} error={error} again={() => setK(k + 1)} />
}

/** Activity's list, newest first and by day, in the redesign's rows (activity.tsx, Row); while it
 * is read, the signer bands; where it couldn't be read, why, and a way to ask again. */
export function FlatActivityView(props: { chain: number; list: FlatActivityData | null; error: string; again: () => void; now?: number }) {
  const { list } = props
  const entries: ActivityEntry[] = list?.entries ?? []
  return (
    <Screen title={ACTIVITY_TEXTS.title} back="/" testid="activity">
      {props.error ? (
        <div class="activity__state" data-testid="activity-error">
          <p class="activity__error" role="alert">
            {props.error}
          </p>
          <button type="button" class="btn btn--secondary" data-testid="activity-again" onClick={props.again}>
            {ACTIVITY_TEXTS.again}
          </button>
        </div>
      ) : !list ? (
        <p class="activity__reading" role="status" data-testid="activity-reading">
          <span class="bands bands--small bands--loading" aria-hidden="true">
            {Array.from({ length: 5 }, (_, i) => (
              <span key={i} class="band" />
            ))}
          </span>
          <span>{ACTIVITY_TEXTS.reading}…</span>
        </p>
      ) : !entries.length ? (
        <p class="activity__empty" data-testid="activity-empty">
          {ACTIVITY_TEXTS.empty}
        </p>
      ) : (
        <section class="activity" aria-label={ACTIVITY_TEXTS.title} data-testid="activity-list" data-n={entries.length}>
          {byDay(entries, props.now).map((d) => (
            <section key={d.key} class="activity__day" aria-labelledby={`activity-day-${d.key}`} data-testid="activity-day">
              <h2 class="activity__date" id={`activity-day-${d.key}`}>
                {d.label}
              </h2>
              <ul class="activity__rows">
                {d.entries.map((e) => (
                  <li key={e.id}>
                    <Row r={pastRow(e)} chain={props.chain} />
                  </li>
                ))}
              </ul>
            </section>
          ))}
        </section>
      )}
      {list && !props.error && !list.complete && (
        <p class="t-small t-muted" data-testid="activity-range">
          {TEXTS.range(list.blocks)}
        </p>
      )}
    </Screen>
  )
}
