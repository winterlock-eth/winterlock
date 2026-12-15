// A token's page (#170; design/components.css, 47): what the account holds of one token, the
// token's price over the range Home keeps, and where the token lives, its network and its
// contract. A token row on Home opens it. The prices are Home's (lib/prices.ts, quotesFor), kept
// for minutes, so opening the page asks the price service nothing new while they are; the token's
// amount is one read at the chain's RPC, with an unpriced token's symbol and decimals in the same
// call where this browser doesn't keep them yet, kept then, as Home keeps them (lib/held-tokens.ts,
// labelsWith). Send is off where Home's is, with Home's reason (lib/send-state.ts, #192): Home's
// decision, kept for the session, at once, then the Safe's as the page reads it once. At its foot,
// a token's (not ETH's) quiet action, "Hide this token", or "Show this token" where Home lists it
// under a fold (#171, lib/hidden-tokens.ts): read from this browser's settings and what the page
// reads anyway, its symbol matched against the same originals as Home's (lib/held-tokens.ts,
// knownOn: the relayer's USDC and the registry's tickers among them). The quiet action stands beside
// Activity, the two quiet buttons side by side with their icons (design/components.css, 47). A token
// on another network than the one the account's Home acts on (#195) keeps the page and its back step
// on that Home: everything the page reads and shows of the token is of its own network (`on`), and
// Send acts there, the only step that does (lib/send-routes.ts, sendToken); Receive stays the
// account's, and Activity is the account's on that Home, filtered to the token on its network
// (lib/activity.ts, activityPage), where Safe's Transaction Service runs there.

import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress, isAddress } from 'viem'
import { useApp } from '../app'
import { activityPage, dayOf } from '../lib/activity'
import { adminSafeView } from '../lib/admin-flows'
import { readCtx, shownName } from '../lib/account-networks'
import { type Ctx, short } from '../lib/chain'
import { chainById } from '../lib/chains'
import { balanceRead } from '../lib/balance-changes'
import { knownOn, labelsWith, shownLabel } from '../lib/held-tokens'
import { type Original, type Place, type TokenChoice, hideToken, placeOf, showToken, tokenChoice } from '../lib/hidden-tokens'
import { type Quotes, type Range, RANGES, coinOf, oneOf, priceTimeOf, pricedTokens, putRange, quotesFor, rangeChangeOf, rangeRidgeOf, rangeSetting, ridgeShape, usdOf, usdText } from '../lib/prices'
import { chainOffer } from '../lib/relayer'
import { sendToken } from '../lib/send-routes'
import { keptSend, noteSend } from '../lib/send-state'
import { amountFigure } from '../lib/poster-figure'
import { tokenLogo } from '../lib/token-logos'
import { ACTION_ICONS, ExplorerAddr, NetworkMark, RoundAction, Screen, icon } from '../ui'
import { Horizon, PosterFigure, RangeCycle } from './safe-home'
import { Change, ExactAmount, TokenMark } from './safe-shared'

/** The sentences of this screen, in one place for the wording read. */
export const TEXTS = {
  /** the screen's title while an unpriced token's symbol is read */
  title: 'Token',
  /** the head's name for a screen reader */
  head: (symbol: string) => `Your ${symbol}`,
  /** the price line's first words: the price of one */
  price: (usd: string, symbol: string) => `$${usd} per ${symbol}`,
  /** under the chart: when the price service set the price (priceWhen) */
  time: (when: string) => `Price as of ${when}, from DefiLlama`,
  /** under the amount of a token the chain doesn't price, and on a test network */
  noPrice: 'No price, so not in your dollar balance.',
  testnet: 'Test tokens have no price.',
  network: 'Network',
  contract: 'Contract',
  /** the contract's line for the chain's own coin */
  native: (symbol: string) => `None: ${symbol} is the network’s own coin`,
  /** the foot's quiet button to the account's Activity, filtered to this token on its network */
  activity: 'Activity',
  reading: 'Reading…',
  notToken: 'This isn’t a token this page can show.',
  /** the quiet action at the foot (#171): out of Home's list, and back */
  hide: 'Hide this token',
  show: 'Show this token',
  /** over it, where Home lists the token under a fold */
  hidden: 'Hidden from Home and your balance.',
  other: 'Under “Other tokens” on Home, as it looks like spam.',
}

/** When the price was set, as the page says it: "14:05" today, "14:05 yesterday", else "14:05 on
 * Fri 11 Dec" (lib/activity.ts, dayOf), in this browser's time zone. */
export function priceWhen(at: number, now = Date.now()): string {
  const time = new Date(at).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })
  const day = dayOf(at, now).label
  return day === 'Today' ? time : day === 'Yesterday' ? `${time} yesterday` : `${time} on ${day}`
}

/** A token's symbol and decimals the app knows without asking: the chain's ETH, and the tokens the
 * chain prices (lib/prices.ts, PRICED). */
export function knownLabel(chain: number, token: Address | null): { symbol: string; decimals: number } | null {
  if (token === null) return { symbol: 'ETH', decimals: 18 }
  const p = pricedTokens(chain).find((t) => t.token?.toLowerCase() === token.toLowerCase())
  return p ? { symbol: p.symbol, decimals: p.decimals } : null
}

/** What the page reads of `token` (null: the chain's ETH) at the chain's RPC: what `safe` holds of
 * it, and its label where `label` (knownLabel) doesn't give it, from the labels this browser keeps
 * (`db`), else in the same call as the amount, and kept (lib/held-tokens.ts, labelsWith): one read
 * either way. The label's symbol as every screen shows it, and `own`, its contract's where that
 * isn't shown (shownLabel). Throws where the amount can't be read. */
export async function readToken(
  db: IDBDatabase | null,
  ctx: Ctx,
  safe: Address,
  token: Address | null,
  label: { symbol: string; decimals: number } | null,
): Promise<{ balance: bigint; label: { symbol?: string; decimals?: number; own?: string } }> {
  const amount = { ...balanceRead(ctx, safe, token === null ? { kind: 'eth' } : { kind: 'erc20', token }), must: true as const }
  const got = await labelsWith(db, ctx, label || token === null ? [] : [token], [amount])
  return { balance: got.also[0]!, label: label ?? shownLabel(ctx.chain.id, token!, got.labels[0]) }
}

/** The token a route names (app.tsx): "native" for the chain's ETH (null), else its address;
 * undefined for anything else. */
export const routeToken = (t: string): Address | null | undefined => (t === 'native' ? null : isAddress(t, { strict: false }) ? getAddress(t) : undefined)

/** The network a route names after the token (app.tsx): another network than the Home's, by its
 * chain ID; undefined for none, or anything else. */
export const routeNetwork = (n: string | undefined): number | undefined => (n && /^\d+$/.test(n) && Number(n) > 0 ? Number(n) : undefined)

/** The token's page on `safe`'s home, at /safe/{chain}/{safe}/token/{address, or "native"}, or for a
 * token on another network than the one that Home acts on (`chain`), at
 * /safe/{chain}/{safe}/token/{token}/{its network} (`on`; safe-shared.tsx, tokenPage): reads, on the
 * token's network, the amount held, the symbol and decimals where the app doesn't know them, the
 * prices where that network prices the token, and whether Send can act there; and the range Home
 * keeps; TokenView draws it. */
export function TokenScreen(props: { chain: number; safe: Address; token: string; on?: number }) {
  const app = useApp()
  const token = routeToken(props.token)
  // the token's network: where it is read, and where Send acts
  const on = props.on ?? props.chain
  const [label, setLabel] = useState(token === undefined ? null : knownLabel(on, token))
  const [balance, setBalance] = useState<bigint | null>(null)
  // the prices: undefined while they are read, null where the token has none here
  const [quotes, setQuotes] = useState<Quotes | null | undefined>(token !== undefined && coinOf(on, token) ? undefined : null)
  const [range, setRange] = useState<Range | undefined>(undefined)
  const [error, setError] = useState<string | null>(token === undefined ? TEXTS.notToken : null)
  // why Send is off, as Home decided it: undefined while it is read, null where it is on
  // on the token's network, where Send acts
  const [noSend, setNoSend] = useState<string | null | undefined>(() => keptSend(app.adminDevice!, on, props.safe))
  // the symbol its contract gives, where it isn't shown (lib/held-tokens.ts, Held)
  const [own, setOwn] = useState<string | undefined>(undefined)
  // what the member chose to hide and show, the tokens the app knows on the chain and the originals
  // a spam token's symbol may copy there (lib/held-tokens.ts, knownOn): undefined while read
  const [choice, setChoice] = useState<TokenChoice | undefined>(undefined)
  const [knownHere, setKnownHere] = useState<{ known: Address[]; originals: Original[] } | undefined>(undefined)

  useEffect(() => {
    if (token === undefined) return
    let live = true
    ;(async () => {
      try {
        const ctx = await readCtx(app.env.db, on)
        const { balance: b, label: l } = await readToken(app.env.db, ctx, props.safe, token as Address | null, label)
        if (!live) return
        if (l.decimals === undefined) return setError(TEXTS.notToken)
        setLabel({ symbol: l.symbol ?? 'tokens', decimals: l.decimals })
        setOwn(l.own)
        setBalance(b)
      } catch (e) {
        if (live) setError(short(e))
      }
    })()
    if (quotes === undefined)
      quotesFor(app.env.db, on).then(
        (q) => live && setQuotes(q),
        () => live && setQuotes(null),
      )
    rangeSetting(app.env.db).then(
      (r) => live && setRange(r),
      () => live && setRange(RANGES[0]),
    )
    // the relayer's USDC, an original as on Home: none where its terms can't be read
    if (token)
      Promise.all([tokenChoice(app.env.db, on, props.safe), chainOffer(app.env.db, on).then((o) => knownOn(on, o.usdc), () => knownOn(on))]).then(
        ([c, k]) => {
          if (!live) return
          setChoice(c)
          setKnownHere(k)
        },
        () => {},
      )
    // Home's decision shows at once where it kept one; the Safe is read once all the same, as Home
    // reads it, and its decision replaces Home's, which may be older than the page (a row tapped
    // before Home's read came back). A read that fails shows why only where nothing was kept.
    adminSafeView(app.env, app.adminDevice!, on, props.safe).then(
      (v) => {
        const why = noteSend(app.adminDevice!, on, props.safe, v)
        if (live) setNoSend(why)
      },
      (e) => live && noSend === undefined && setNoSend(short(e)),
    )
    return () => {
      live = false
    }
  }, [])

  /** Shows the price over `r`, and keeps it for this browser, as Home does. */
  function choose(r: Range) {
    setRange(r)
    putRange(app.env.db, r).catch(() => {})
  }

  // where Home lists the token, once it and the member's choice are read; none for ETH
  const place = token && label && balance !== null && choice && knownHere ? placeOf(on, { token, symbol: label.symbol, decimals: label.decimals, balance, ...(own !== undefined ? { own } : {}) }, knownHere.known, choice, knownHere.originals) : null
  /** Hides the token from Home's list, or shows it there again, as this browser keeps it. */
  function toggle() {
    if (!token || !place) return
    ;(place === 'main' ? hideToken : showToken)(app.env.db, on, props.safe, token).then(setChoice, () => {})
  }

  return <TokenView chain={props.chain} on={on} safe={props.safe} token={token ?? null} label={label} balance={balance} quotes={quotes} range={range} choose={choose} noSend={noSend} error={error} place={place} toggle={toggle} />
}

/** A foot button's icon (design/icons.svg), before its words. */
const footIcon = (id: string) => (
  <svg class="btn__icon" aria-hidden="true" focusable="false" data-icon={id}>
    <use href={icon(id)} />
  </svg>
)

/** The page (design/components.css, 47), top to bottom: the bar, back to the account's home on the
 * network it acts on (`chain`), whatever the token's network (`on`, `chain` where none is given); the
 * head, the token's mark, the amount held as the poster and its value, then the price of one with
 * the token's change over `range` and the range's control to step it on (`choose`); the price over
 * the range as the horizon in the blue hour, where the chain prices the token, and when the price
 * was set; Send, the token chosen, and Receive; the facts, the amount held to every digit where the
 * figure isn't it (ExactAmount), the network and the contract; at the foot Activity, filtered to the
 * token on its network, where Safe's Transaction Service runs there, and Hide this token (or Show
 * this token), two quiet buttons side by side with their icons. A token without a price: its amount
 * and a line that says so, no chart. `label` null while it is read, `balance` null while it is,
 * `quotes` undefined while they are, null where there are none.
 * Send is off while `noSend` is undefined (read) or a reason, which shows under the actions; on
 * where it is null. */
export function TokenView(props: {
  chain: number
  /** the token's network, where it is read and Send acts: `chain` where none is given */
  on?: number
  safe: Address
  token: Address | null
  label: { symbol: string; decimals: number } | null
  balance: bigint | null
  quotes: Quotes | null | undefined
  range: Range | undefined
  choose: (r: Range) => void
  noSend: string | null | undefined
  error?: string | null
  now?: number
  /** where Home lists the token (lib/hidden-tokens.ts): null for ETH and while it is read */
  place?: Place | null
  /** hides it, or shows it again */
  toggle?: () => void
}) {
  const { token, range } = props
  // everything of the token is of its own network; the way back, Receive and Activity the Home's,
  // Activity filtered to the token on its network
  const chain = props.on ?? props.chain
  const c = chainById(chain)
  const here = `/safe/${props.chain}/${props.safe}`
  const symbol = props.label?.symbol
  const q = props.quotes ?? null
  // the chain prices it: a chart (flat while the prices are read) unless they can't be read
  const coin = coinOf(chain, token)
  const one = oneOf(token)
  const price = q && coin ? usdOf(chain, one, q) : null
  const value = q && props.label && props.balance !== null ? usdOf(chain, { token, symbol: props.label.symbol, decimals: props.label.decimals, balance: props.balance }, q) : null
  const change = q && range && price !== null ? rangeChangeOf(chain, [one], q, range) : null
  const points = q && range && price !== null ? ridgeShape(rangeRidgeOf(chain, [one], q, range)) : null
  const at = q && price !== null ? priceTimeOf(chain, token, q) : null
  const chart = !!coin && props.quotes !== null
  // a test network: its tokens have no price (Home says the same)
  const testnet = !c.mainnet && !pricedTokens(chain).length
  // the poster's figure isn't the amount held (rounded, dust, compact or cut): the facts list it whole
  const inexact = !!props.label && props.balance !== null && amountFigure(props.balance, props.label.decimals, props.label.symbol).rounded
  return (
    <Screen title={symbol ?? TEXTS.title} back={here} testid="token" data={{ token: token ?? 'native', chain: String(chain) }}>
      {props.error ? (
        <p class="error" data-testid="token-error">
          {props.error}
        </p>
      ) : (
        <section class="poster token-head" aria-label={TEXTS.head(symbol ?? TEXTS.title)} data-testid="token-head">
          <span class="token-head__mark">
            <TokenMark symbol={symbol ?? '?'} logo={tokenLogo(chain, token)} />
          </span>
          {props.label && props.balance !== null ? <PosterFigure value={props.balance} decimals={props.label.decimals} unit={props.label.symbol} testid="token-amount" /> : <p class="poster__loading">{TEXTS.reading}</p>}
          {value !== null && (
            <p class="poster__sub" data-testid="token-usd" data-usd={value.toFixed(2)}>
              ${usdText(value)}
            </p>
          )}
          {!coin && (
            <p class="poster__sub" data-testid="no-price">
              {testnet ? TEXTS.testnet : TEXTS.noPrice}
            </p>
          )}
          {price !== null && range && symbol && (
            <div class="poster__sub" data-range={range} data-testid="token-price" data-usd={String(price)}>
              {TEXTS.price(usdText(price), symbol)}
              {change !== null && (
                <>
                  <span aria-hidden="true"> · </span>
                  <Change pct={change} testid="price-change" />
                </>
              )}
              <span aria-hidden="true"> · </span>
              <RangeCycle value={range} change={change} choose={props.choose} />
            </div>
          )}
        </section>
      )}
      {chart && (
        <div class="token-chart">
          <Horizon points={points} range={range} token />
          {at !== null && (
            <p class="token-chart__time" data-testid="price-time" data-at={at}>
              {TEXTS.time(priceWhen(at, props.now))}
            </p>
          )}
        </div>
      )}
      <div class="wallet-actions wallet-actions--poster">
        <RoundAction icon="send" label="Send" primary disabled={props.noSend !== null} href={`#${sendToken(chain, props.safe, token, props.chain)}`} testid="token-send" />
        <RoundAction icon="receive" label="Receive" href={`#${here}/receive`} testid="token-receive" />
      </div>
      {props.noSend && (
        <p class="t-small t-muted" data-testid="token-send-why">
          {props.noSend}
        </p>
      )}
      <dl class="kv token-facts" data-testid="token-facts">
        {inexact && (
          <div class="kv__row">
            <ExactAmount value={props.balance!} decimals={props.label!.decimals} unit={props.label!.symbol} testid="token-exact-amount" />
          </div>
        )}
        <div class="kv__row">
          <dt>{TEXTS.network}</dt>
          <dd data-testid="token-network" data-chain={chain}>
            <NetworkMark chain={chain} />
            {shownName(chain)}
          </dd>
        </div>
        <div class="kv__row">
          <dt>{TEXTS.contract}</dt>
          <dd data-testid="token-contract" data-token={token ?? undefined}>
            {token ? <ExplorerAddr chain={chain} address={token} full /> : TEXTS.native(symbol ?? 'ETH')}
          </dd>
        </div>
      </dl>
      {(!!c.service || props.place) && (
        <div class="token-foot">
          {props.place && props.place !== 'main' && (
            <p class="t-small t-muted" data-testid="token-place" data-place={props.place}>
              {props.place === 'hidden' ? TEXTS.hidden : TEXTS.other}
            </p>
          )}
          <div class="token-foot__actions">
            {!!c.service && (
              <a class="btn btn--quiet" href={`#${activityPage(props.chain, props.safe, { chain, token })}`} data-testid="token-activity">
                {footIcon(ACTION_ICONS.activity)}
                {TEXTS.activity}
              </a>
            )}
            {props.place && (
              <button type="button" class="btn btn--quiet" data-testid="token-hide" data-place={props.place} onClick={props.toggle}>
                {footIcon(props.place === 'main' ? 'token-hide' : 'token-show')}
                {props.place === 'main' ? TEXTS.hide : TEXTS.show}
              </button>
            )}
          </div>
        </div>
      )}
    </Screen>
  )
}
