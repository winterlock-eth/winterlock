// A token's page (#170; design/components.css, 47): what the account holds of one token, the
// token's price over the range Home keeps, and where the token lives, its network and its
// contract. A token row on Home opens it. The prices are Home's (lib/prices.ts, quotesFor), kept
// for minutes, so opening the page asks the price service nothing new while they are; the token's
// amount is one read at the chain's RPC, with an unpriced token's symbol and decimals in the same
// call where this browser doesn't keep them yet, kept then, as Home keeps them (lib/held-tokens.ts,
// labelsWith). Send is off: the page is a read-only preview, and payments use the local flat
// wallet, where Send is on for what that wallet pays (screens/wallet-shell.tsx). At its foot,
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

import { type VNode, cloneElement, toChildArray } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress, isAddress } from 'viem'
import { useApp } from '../app'
import { activityPage } from '../lib/activity'
import { readCtx, shownName } from '../lib/account-networks'
import { type Ctx, short } from '../lib/chain'
import { chainById } from '../lib/chains'
import { balanceRead } from '../lib/balance-changes'
import { knownOn, labelsWith, shownLabel } from '../lib/held-tokens'
import { type Original, type Place, type TokenChoice, hideToken, placeOf, showToken, tokenChoice } from '../lib/hidden-tokens'
import { type Quotes, type Range, RANGES, TOKEN_BAND, coinOf, nearestPoint, oneOf, pointChange, pointTime, pointTimeText, pointUsdText, pricedTokens, putRange, quotesFor, rangeChangeOf, rangeRidgeOf, rangeSetting, rangeUsdText, ridgeShape, usdOf, usdText } from '../lib/prices'
import { chainOffer } from '../lib/relayer'
import { sendToken } from '../lib/send-routes'
import { amountFigure } from '../lib/poster-figure'
import { tokenLogo } from '../lib/token-logos'
import { ACTION_ICONS, ExplorerAddr, NetworkMark, RoundAction, Screen, icon } from '../ui'
import { FigureReading, Horizon, PosterFigure, RangeCycle, SubReading } from './safe-home'
import { Change, ExactAmount, TokenMark } from './safe-shared'

/** The sentences of this screen, in one place for the wording read. */
export const TEXTS = {
  /** the screen's title while an unpriced token's symbol is read */
  title: 'Token',
  /** the head's name for a screen reader */
  head: (symbol: string) => `Your ${symbol}`,
  /** the price line's first words: the price of one */
  price: (usd: string, symbol: string) => `$${usd} per ${symbol}`,
  /** the band's scale, for a screen reader and in its tip: the price's lowest and highest over the
   * range (lib/prices.ts, rangeUsdText) */
  band: (lo: string, hi: string) => (lo === hi ? `Steady at $${lo}` : `Range $${lo} to $${hi}`),
  /** a point on the line, read by hover, drag or the arrow keys (47): its time, the last one now */
  now: 'Now',
  /** the band's value for a screen reader at each point: "3 Dec, 14:00: $3,412.50" */
  point: (time: string, usd: string) => `${time}: $${usd}`,
  /** under the amount of a token the chain doesn't price, and on a test network */
  noPrice: 'No price, so not in your dollar balance.',
  testnet: 'Test tokens have no price.',
  network: 'Network',
  contract: 'Contract',
  /** the contract's line for the chain's own coin */
  native: (symbol: string) => `None: ${symbol} is the network’s own coin`,
  /** the foot's quiet button to the account's Activity, filtered to this token on its network */
  activity: 'Activity',
  /** while the head is read, said once for a screen reader (design/components.css, 59) */
  reading: 'Reading…',
  notToken: 'This isn’t a token this page can show.',
  /** the quiet action at the foot (#171): out of Home's list, and back */
  hide: 'Hide this token',
  show: 'Show this token',
  /** over it, where Home lists the token under a fold */
  hidden: 'Hidden from Home and your balance.',
  other: 'Under “Other tokens” on Home, as it looks like spam.',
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
export function TokenScreen(props: {
  chain: number
  safe: Address
  token: string
  on?: number
  /** why Send is off, null where it is on: the host's, where it pays from the page (the flat
   * wallet, screens/wallet-shell.tsx); where none is given, the read-only preview's */
  noSend?: string | null
  /** the foot's Activity, where the host's has no token filter: its route */
  activity?: string
  /** whether the host has an Activity of its own, whether or not Safe's Transaction Service runs on
   * the token's network */
  hasActivity?: boolean
}) {
  const app = useApp()
  const token = routeToken(props.token)
  // the token's network: where it is read, and where Send acts
  const on = props.on ?? props.chain
  const [label, setLabel] = useState(token === undefined ? null : knownLabel(on, token))
  const [balance, setBalance] = useState<bigint | null>(null)
  // the prices: undefined while they are read, null where the token has none here
  const [quotes, setQuotes] = useState<Quotes | null | undefined>(token !== undefined && coinOf(on, token) ? undefined : null)
  const [range, setRange] = useState<Range | undefined>(undefined)
  // the point of the line read (TokenBand): null for now
  const [at, setAt] = useState<number | null>(null)
  const [error, setError] = useState<string | null>(token === undefined ? TEXTS.notToken : null)
  // The token route is a read-only preview unless the host pays from it (`noSend`). Payments use
  // the local flat wallet.
  const noSend = props.noSend === undefined ? 'Signing unavailable here' : props.noSend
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
    return () => {
      live = false
    }
  }, [])

  /** Shows the price over `r`, and keeps it for this browser, as Home does. */
  function choose(r: Range) {
    setRange(r)
    setAt(null)
    putRange(app.env.db, r).catch(() => {})
  }

  // where Home lists the token, once it and the member's choice are read; none for ETH
  const place = token && label && balance !== null && choice && knownHere ? placeOf(on, { token, symbol: label.symbol, decimals: label.decimals, balance, ...(own !== undefined ? { own } : {}) }, knownHere.known, choice, knownHere.originals) : null
  /** Hides the token from Home's list, or shows it there again, as this browser keeps it. */
  function toggle() {
    if (!token || !place) return
    ;(place === 'main' ? hideToken : showToken)(app.env.db, on, props.safe, token).then(setChoice, () => {})
  }

  return <TokenView chain={props.chain} on={on} safe={props.safe} token={token ?? null} label={label} balance={balance} quotes={quotes} range={range} choose={choose} at={at} point={setAt} noSend={noSend} activity={props.activity} hasActivity={props.hasActivity} error={error} place={place} toggle={toggle} />
}

/** A foot button's icon (design/icons.svg), before its words. */
const footIcon = (id: string) => (
  <svg class="btn__icon" aria-hidden="true" focusable="false" data-icon={id}>
    <use href={icon(id)} />
  </svg>
)

/** The point the keys move to from the `i`th of `n` points: Left or Down one back, Right or Up one
 * on, Home the first and End the last (now), none past either end; undefined for any other key. */
export function stepPoint(i: number, key: string, n: number): number | undefined {
  const to = key === 'ArrowLeft' || key === 'ArrowDown' ? i - 1 : key === 'ArrowRight' || key === 'ArrowUp' ? i + 1 : key === 'Home' ? 0 : key === 'End' ? n - 1 : undefined
  return to === undefined ? undefined : Math.min(n - 1, Math.max(0, to))
}

/** The token's band (Horizon, the token's) read at a point (design/components.css, 47; Q142):
 * where it draws a line, a slider over the line's points, named by its range in words (`label`),
 * its value the point read, its time and price, "3 Dec, 14:00: $3,412.50" (`time`, `usd`), now's
 * at rest. A pointer moving over it, the mouse's hover or a finger's press and drag, reads the point
 * nearest it, and the arrow keys step through them once it has the focus (stepPoint); the pointer
 * gone, the finger lifted or the focus moved away, it returns to now (`point(null)`). The point read
 * (`at`) shows a hairline to the band's foot, a dot on the line and its time at the band's top, over
 * the sky above the line's highest point, after the hairline, or before it past the line's middle.
 * The page's price line says its price and change. */
function TokenBand(props: { points: { x: number; y: number }[] | null; range: Range | undefined; label?: string; at: number | null; point?: (i: number | null) => void; time: (i: number) => string; usd: (i: number) => string }) {
  const { points, at, point } = props
  const band = Horizon({ points, range: props.range, token: true, label: props.label }) as VNode<Record<string, unknown>>
  if (!points || !point) return band
  const n = points.length
  const shown = at ?? n - 1
  /** Reads the point nearest the pointer, along the line's box. */
  const read = (e: PointerEvent) => {
    const r = (e.currentTarget as HTMLElement).querySelector('.horizon__line')!.getBoundingClientRect()
    point(nearestPoint((e.clientX - r.left) / r.width, n))
  }
  const p = at === null ? null : points[at]
  return cloneElement(
    band,
    {
      role: 'slider',
      tabIndex: 0,
      'aria-valuemin': 0,
      'aria-valuemax': n - 1,
      'aria-valuenow': shown,
      'aria-valuetext': TEXTS.point(props.time(shown), props.usd(shown)),
      onPointerMove: read,
      onPointerDown: (e: PointerEvent) => {
        // a finger's drag keeps reading past the band's edges until it lifts
        if (e.pointerType !== 'mouse') (e.currentTarget as HTMLElement).setPointerCapture(e.pointerId)
        read(e)
      },
      onPointerUp: (e: PointerEvent) => e.pointerType !== 'mouse' && point(null),
      onPointerCancel: () => point(null),
      onPointerLeave: () => point(null),
      onKeyDown: (e: KeyboardEvent) => {
        const i = stepPoint(shown, e.key, n)
        if (i === undefined) return
        e.preventDefault()
        point(i)
      },
      onBlur: () => point(null),
    },
    ...toChildArray(band.props.children as never),
    p && (
      <div class="horizon__read" aria-hidden="true" style={{ '--read-x': `${p.x}%`, '--read-y': `${p.y}%` }} data-testid="horizon-read" data-at={at}>
        <span class={p.x > 50 ? 'horizon__time horizon__time--before' : 'horizon__time'} data-testid="point-time">
          {props.time(at!)}
        </span>
        <span class="horizon__hair" />
        <svg class="horizon__point" viewBox="0 0 12 12" focusable="false">
          <circle class="horizon__ring" cx="6" cy="6" r="6" />
          <circle class="horizon__dot" cx="6" cy="6" r="4" />
        </svg>
      </div>
    ),
  )
}

/** The page (design/components.css, 47), top to bottom: the bar, back to the account's home on the
 * network it acts on (`chain`), whatever the token's network (`on`, `chain` where none is given); the
 * head, the token's mark, the amount held as the poster and its value, then the price of one with
 * the token's change over `range` and the range's control to step it on (`choose`), and last the
 * price over the range as the horizon on the token's band (lib/prices.ts, TOKEN_BAND), in the
 * alpenglow's duotone, where the chain prices the token (Max's Q124: no time under it, no flag),
 * scaled to the price's own range in steps of 0.01 %, so a stablecoin's tiny moves show, and that
 * range in words for a screen reader and in its tip ("Range $0.9997 to $1.0001"); the line read at
 * a point (TokenBand; `at`, read by `point`, at `now`): the price line says that point's price and
 * its change from the range's start, the last point now's change;
 * Send, the token chosen, and Receive; the facts, the amount held to every digit where the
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
  /** the foot's Activity: its route where the host gives one, else the account's, filtered to
   * the token */
  activity?: string
  /** the host has an Activity of its own (TokenScreen): the foot's stands on any network */
  hasActivity?: boolean
  error?: string | null
  /** where Home lists the token (lib/hidden-tokens.ts): null for ETH and while it is read */
  place?: Place | null
  /** hides it, or shows it again */
  toggle?: () => void
  /** the point of the line read (TokenBand), null or none for now; `point` reads another */
  at?: number | null
  point?: (i: number | null) => void
  /** the time the points' times are counted back from: now where none is given */
  now?: number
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
  const series = q && range && price !== null ? rangeRidgeOf(chain, [one], q, range) : null
  const points = ridgeShape(series, TOKEN_BAND)
  const ends = points && series ? rangeUsdText(series) : null
  const chart = !!coin && props.quotes !== null
  // the point read: its price and its change from the range's start on the price line, the last
  // point (now) with the change shown at rest
  const last = series ? series.length - 1 : -1
  const at = points && props.at != null && props.at >= 0 && props.at <= last ? props.at : null
  const shownChange = at === null || at === last ? change : pointChange(series!, at, coin!)
  const timeText = (i: number) => (i === last ? TEXTS.now : pointTimeText(pointTime(range!, i, props.now ?? Date.now()), range!))
  // a test network: its tokens have no price (Home says the same)
  const testnet = !c.mainnet && !pricedTokens(chain).length
  // where Safe's Transaction Service runs, or the host has its own
  const activity = !!c.service || !!props.hasActivity
  // the poster's figure isn't the amount held (rounded, dust, compact or cut): the facts list it whole
  const inexact = !!props.label && props.balance !== null && amountFigure(props.balance, props.label.decimals, props.label.symbol).rounded
  // Hide this token, from the first frame, off until where Home lists it is read; none for ETH, nor
  // where that can't be read
  const hides = !!token && (!!props.place || !props.error)
  const shows = !!props.place && props.place !== 'main'
  // while the amount or the prices are read (design/components.css, 59): each line of the head held
  // in its place with a placeholder in it, the band flat at its height, the head busy; the mark the
  // token's logo where the route names one, else a disc until the symbol is read
  const amountRead = !!props.label && props.balance !== null
  const loading = !props.error && (!amountRead || (!!coin && (props.quotes === undefined || !range)))
  const lines = loading && !!coin && props.quotes !== null
  const logo = tokenLogo(chain, token)
  return (
    <Screen title={symbol ?? TEXTS.title} back={here} testid="token" data={{ token: token ?? 'native', chain: String(chain) }}>
      {props.error ? (
        <p class="error" data-testid="token-error">
          {props.error}
        </p>
      ) : (
        <section class="poster poster--steady token-head" aria-label={TEXTS.head(symbol ?? TEXTS.title)} data-testid="token-head" aria-busy={loading ? 'true' : undefined}>
          <span class="token-head__mark">{symbol || logo ? <TokenMark symbol={symbol ?? '?'} logo={logo} /> : <span class="placeholder placeholder--disc" aria-hidden="true" />}</span>
          {props.label && props.balance !== null ? <PosterFigure value={props.balance} decimals={props.label.decimals} unit={props.label.symbol} testid="token-amount" /> : <FigureReading />}
          {value !== null ? (
            <p class="poster__sub" data-testid="token-usd" data-usd={value.toFixed(2)}>
              ${usdText(value)}
            </p>
          ) : (
            lines && <SubReading />
          )}
          {!coin && (
            <p class="poster__sub" data-testid="no-price">
              {testnet ? TEXTS.testnet : TEXTS.noPrice}
            </p>
          )}
          {price !== null && range && symbol ? (
            <div class="poster__sub" data-range={range} data-testid="token-price" data-usd={String(at === null ? price : series![at])} data-at={at ?? undefined}>
              {TEXTS.price(at === null ? usdText(price) : pointUsdText(series![at], series!), symbol)}
              {shownChange !== null && (
                <>
                  <span aria-hidden="true"> · </span>
                  <Change pct={shownChange} testid="price-change" />
                </>
              )}
              <span aria-hidden="true"> · </span>
              <RangeCycle value={range} change={change} choose={props.choose} />
            </div>
          ) : (
            lines && <SubReading width="26ch" />
          )}
          {chart && (props.quotes === undefined ? <Horizon points={null} token loading /> : <TokenBand points={points} range={range} label={ends ? TEXTS.band(ends.lo, ends.hi) : undefined} at={at} point={props.point} time={timeText} usd={(i) => pointUsdText(series![i], series!)} />)}
          {loading && (
            <p class="sr-only" role="status" data-testid="token-status">
              {TEXTS.reading}
            </p>
          )}
        </section>
      )}
      <div class="wallet-actions wallet-actions--poster">
        <RoundAction icon="send" label="Send" primary disabled={props.noSend !== null || !!props.error} href={`#${sendToken(chain, props.safe, token, props.chain)}`} testid="token-send" />
        <RoundAction icon="receive" label="Receive" href={`#${here}/receive`} testid="token-receive" />
      </div>
      {props.noSend && (
        <p class="t-small t-muted" data-testid="token-send-why">
          {props.noSend}
        </p>
      )}
      <dl class="kv token-facts" data-testid="token-facts">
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
        {/* last, so once the amount is read it moves neither fact over it */}
        {inexact && (
          <div class="kv__row token-facts__exact">
            <ExactAmount value={props.balance!} decimals={props.label!.decimals} unit={props.label!.symbol} testid="token-exact-amount" />
          </div>
        )}
      </dl>
      {(activity || hides) && (
        <div class="token-foot">
          {props.place && props.place !== 'main' && (
            <p class="t-small t-muted" data-testid="token-place" data-place={props.place}>
              {props.place === 'hidden' ? TEXTS.hidden : TEXTS.other}
            </p>
          )}
          <div class="token-foot__actions">
            {activity && (
              <a class="btn btn--quiet" href={`#${props.activity ?? activityPage(props.chain, props.safe, { chain, token })}`} data-testid="token-activity">
                {footIcon(ACTION_ICONS.activity)}
                {TEXTS.activity}
              </a>
            )}
            {hides && (
              <button type="button" class="btn btn--quiet" data-testid="token-hide" data-place={props.place ?? undefined} disabled={!props.place} onClick={props.toggle}>
                {footIcon(shows ? 'token-show' : 'token-hide')}
                {shows ? TEXTS.show : TEXTS.hide}
              </button>
            )}
          </div>
        </div>
      )}
    </Screen>
  )
}
