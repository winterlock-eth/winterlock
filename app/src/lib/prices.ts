// Prices in dollars for Home (#121), from DefiLlama's public price API (coins.llama.fi), without a
// key: the tokens' values, the total, each token's 24-hour change and the balance's change, and the
// 24 hours and the 30 days the ridge under the balance draws; the range Home shows the change and
// the ridge over (#178: 24h, 1W, 1M), from the same answers, and kept per browser; and a token's
// own price, its change and its line over the range on its page (#170), from the same answers
// again, with the time the service gives its price. Every request asks for the same fixed list of common
// coins (COINS), on every chain and for every member, so the service learns nothing of what this
// browser holds: never a token's contract, never an address, never the network. A token outside the
// list has no price, and a chain PRICED doesn't list (a test network) asks nothing. The app asks
// only while the service is on (services.ts, PRICE_SERVICE_ID, on until switched off).
//
// Its answers, as read on 13 Dec 2026:
//   /prices/current/{coins}             {coins: {coin: {price, symbol, timestamp, confidence}}}
//   /percentage/{coins}                 {coins: {coin: percent}}, over the 24 hours to now
//   /chart/{coins}?start&span&period    {coins: {coin: {symbol, confidence, prices: [{timestamp, price}]}}},
//                                       a point at start + i periods, i from 0 to span - 1 (period 1d
//                                       or 1h); a point it has no price for within searchWidth of its
//                                       time (seconds, 10 % of the period unless given) is left out
//
// Kept in the settings store, each with the time it was asked and the URL it answers:
//   prices:now       the prices and the service's time for each, for PRICE_MINUTES (prices:current
//                    held the prices alone until 14 Dec; nothing reads it now)
//   prices:change    the 24-hour changes, for PRICE_MINUTES
//   prices:history   the last DAYS days' prices, for HISTORY_HOURS (a new day asks again)
//   prices:hours     the last HOURS hours' prices, for HOURLY_MINUTES (a new hour asks again)
//   home:range       the range Home shows (RANGE_KEY), kept until it is changed

import { type Address, formatUnits } from 'viem'
import { putSetting, setting } from './db'
import { PRICE_SERVICE_ID, needService, serviceOn } from './services'

export const PRICE_API = 'https://coins.llama.fi'

/** The coins asked, by DefiLlama's ids, in this order, whatever the wallet holds. */
export const COINS = ['coingecko:ethereum', 'coingecko:tether', 'coingecko:usd-coin', 'coingecko:weth', 'coingecko:dai', 'coingecko:wrapped-bitcoin'] as const
export type Coin = (typeof COINS)[number]

/** Stablecoins: their 24-hour change shows as +0.00%, and counts as none in the balance's. */
export const STABLE: readonly Coin[] = ['coingecko:tether', 'coingecko:usd-coin', 'coingecko:dai']

/** How long the prices and their 24-hour changes are kept, and the history. */
export const PRICE_MINUTES = 5
export const HISTORY_HOURS = 6
/** The days of history the ridge draws, a point a day at 00:00 UTC, then now. */
export const DAYS = 30
/** The hours the ridge draws over 24h, a point on each of the 24 hours before this one (UTC), then
 * now; kept for HOURLY_MINUTES, and a new hour asks again. */
export const HOURS = 24
export const HOURLY_MINUTES = 60

const MINUTE = 60_000
const DAY_S = 86_400
const HOUR_S = 3_600

/** A token a chain prices: its contract (null: the chain's own ETH), symbol, decimals and coin. */
export interface PricedToken {
  token: Address | null
  symbol: string
  decimals: number
  coin: Coin
}

/** Each chain's WETH: WETH9 and equivalents, which can deposit and withdraw without a Transfer
 * event (lib/balance-changes.ts reads both). Priced on a mainnet; on a test network listed at 0. */
export const WETH: Record<number, Address> = {
  1: '0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2',
  11155111: '0xfFf9976782d46CC05630D1f6eBAb18b2324d6B14',
  42161: '0x82aF49447D8a07e3bd95BD0d56f35241523fBab1',
  421614: '0x980B62Da83eFf3D4576C647993b0c1D7faf17c73',
  // Base and Base Sepolia: WETH9 at its OP Stack predeploy, as docs.base.org lists it (Base
  // Contracts, read 15 Dec 2026)
  8453: '0x4200000000000000000000000000000000000006',
  84532: '0x4200000000000000000000000000000000000006',
}

const ETH: PricedToken = { token: null, symbol: 'ETH', decimals: 18, coin: 'coingecko:ethereum' }
/** A chain's priced tokens, in COINS's order: ETH, then those of its contracts given (USDT, USDC,
 * WETH, DAI, WBTC), each left out where the chain has none listed. */
const priced = (t: { usdt?: Address; usdc: Address; weth: Address; dai?: Address; wbtc?: Address }): PricedToken[] => [
  ETH,
  ...(t.usdt ? [{ token: t.usdt, symbol: 'USDT', decimals: 6, coin: 'coingecko:tether' } as const] : []),
  { token: t.usdc, symbol: 'USDC', decimals: 6, coin: 'coingecko:usd-coin' },
  { token: t.weth, symbol: 'WETH', decimals: 18, coin: 'coingecko:weth' },
  ...(t.dai ? [{ token: t.dai, symbol: 'DAI', decimals: 18, coin: 'coingecko:dai' } as const] : []),
  ...(t.wbtc ? [{ token: t.wbtc, symbol: 'WBTC', decimals: 8, coin: 'coingecko:wrapped-bitcoin' } as const] : []),
]

/** The tokens each chain prices, by contract. TOP_COINS are Ethereum's three largest by market cap,
 * ETH, USDT and USDC (Etherscan's token tracker, 13 Dec 2026: USDT $172 bn, USDC $70 bn, then stETH
 * $14 bn; ETH, not a token, ahead of them all): those a chain prices are shown at 0 where a wallet
 * holds nothing. A chain not here, a test network, has no prices.
 *
 * USDC is Circle's native USDC on each chain, as Circle lists it (developers.circle.com, "USDC
 * contract addresses", read 15 Dec 2026). Base lists ETH, USDC and WETH only: no USDT, DAI or WBTC
 * contract on Base was found on their issuers' own pages (Tether's supported protocols, Sky's DAI
 * page, wbtc.network, 15 Dec 2026). */
export const PRICED: Record<number, PricedToken[]> = {
  1: priced({
    usdt: '0xdAC17F958D2ee523a2206206994597C13D831ec7',
    usdc: '0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48',
    weth: WETH[1],
    dai: '0x6B175474E89094C44Da98b954EedeAC495271d0F',
    wbtc: '0x2260FAC5E5542a773Aa44fBCfeDf7C193bc2C599',
  }),
  42161: priced({
    usdt: '0xFd086bC7CD5C481DCC9C85ebE478A1C0b69FCbb9',
    usdc: '0xaf88d065e77c8cC2239327C5EDb3A432268e5831',
    weth: WETH[42161],
    dai: '0xDA10009cBd5D07dd0CeCc66161FC93D7c9000da1',
    wbtc: '0x2f2a2543B76A4166549F7aaB2e75Bef0aefC5B0f',
  }),
  8453: priced({ usdc: '0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913', weth: WETH[8453] }),
}
export const TOP = 3
/** The coins of Ethereum's TOP largest: ETH, USDT and USDC. */
export const TOP_COINS: readonly Coin[] = COINS.slice(0, TOP)

export const pricedTokens = (chain: number): PricedToken[] => PRICED[chain] ?? []

const same = (a: Address | null, b: Address | null) => (a === null || b === null ? a === b : a.toLowerCase() === b.toLowerCase())

/** The coin that prices `token` on `chain` (null: the chain's ETH), or null if none does. */
export function coinOf(chain: number, token: Address | null): Coin | null {
  return pricedTokens(chain).find((p) => same(p.token, token))?.coin ?? null
}

/** A token's symbol as every screen shows it, from `own`, the symbol it gives (its contract's
 * answer, or a service's record of it): that, if it is plain text (printable ASCII, 1 to 16
 * characters), against symbols made to look like another's; else, for a token `chain` prices,
 * whose address is pinned in PRICED, PRICED's symbol (Arbitrum One's USDT answers "USD₮0", #154);
 * else none. */
export function symbolOf(chain: number, token: Address, own: unknown): string | undefined {
  if (typeof own === 'string' && /^[\x20-\x7e]{1,16}$/.test(own)) return own
  return pricedTokens(chain).find((p) => same(p.token, token))?.symbol
}

/** The tokens a wallet that holds nothing lists at 0, besides its ETH: where there are prices, the
 * chain's tokens of TOP_COINS after ETH (USDT and USDC, or USDC alone on Base); on a test network,
 * those the app knows there: the relayer's USDC (`usdc`) and the chain's WETH. */
export function emptyRows(chain: number, usdc: Address | null): { token: Address; symbol: string; decimals: number }[] {
  const p = pricedTokens(chain)
  if (p.length) return p.filter((t) => TOP_COINS.includes(t.coin)).flatMap((t) => (t.token ? [{ token: t.token, symbol: t.symbol, decimals: t.decimals }] : []))
  return [...(usdc ? [{ token: usdc, symbol: 'USDC', decimals: 6 }] : []), ...(WETH[chain] ? [{ token: WETH[chain], symbol: 'WETH', decimals: 18 }] : [])]
}

// --- asking ---

const list = COINS.join(',')
export const currentUrl = () => `${PRICE_API}/prices/current/${list}`
export const changeUrl = () => `${PRICE_API}/percentage/${list}`
/** The history's first day: 00:00 UTC, DAYS days before today's, in seconds; the same for every
 * member asking on the same day. */
export const historyStart = (now: number) => Math.floor(now / 1000 / DAY_S) * DAY_S - DAYS * DAY_S
export const historyUrl = (now: number) => `${PRICE_API}/chart/${list}?start=${historyStart(now)}&span=${DAYS}&period=1d`
/** The hourly prices' first hour: the start of this hour (UTC), HOURS hours back, in seconds; the
 * same for every member asking in the same hour. The points end an hour before this one, so the
 * service has each of them whenever it is asked. */
export const hoursStart = (now: number) => Math.floor(now / 1000 / HOUR_S) * HOUR_S - HOURS * HOUR_S
/** Asks for a price within 10 minutes of each hour: with the service's default, 6 minutes, some of
 * DAI's hours were missing (read on 14 Dec 2026). */
export const hoursUrl = (now: number) => `${PRICE_API}/chart/${list}?start=${hoursStart(now)}&span=${HOURS}&period=1h&searchWidth=600`

/** What Home prices with: each coin's price now, its change over 24 hours in % (null: not read),
 * its price at 00:00 UTC on each of the last DAYS days, and on each of the last HOURS hours, oldest
 * first (null: not read; a coin without every day, or every hour, is left out). */
export interface Quotes {
  usd: Partial<Record<Coin, number>>
  pct: Partial<Record<Coin, number>> | null
  days: Partial<Record<Coin, number[]>> | null
  hours: Partial<Record<Coin, number[]>> | null
}

type Kept<T> = { at: number; url: string; value: T }

/** The answer to `url`: the one kept under `key` while it is younger than `maxAge`, else asked now
 * (only while the service is on) and kept. */
async function kept<T>(db: IDBDatabase, key: string, url: string, maxAge: number, now: number, parse: (body: any) => T): Promise<T> {
  const k = await setting<Kept<T>>(db, key)
  if (k && k.url === url && now >= k.at && now - k.at < maxAge) return k.value
  await needService(db, PRICE_SERVICE_ID)
  const r = await fetch(url)
  if (!r.ok) throw new Error(`The price service answered ${r.status}.`)
  const value = parse(await r.json())
  await putSetting(db, key, { at: now, url, value } satisfies Kept<T>)
  return value
}

const positive = (x: unknown): x is number => typeof x === 'number' && Number.isFinite(x) && x > 0

/** Each coin's price now. */
function parseCurrent(body: any): { usd: Partial<Record<Coin, number>> } {
  const usd: Partial<Record<Coin, number>> = {}
  for (const c of COINS) if (positive(body?.coins?.[c]?.price)) usd[c] = body.coins[c].price
  return { usd }
}

/** The prices now, kept as Home's are. */
const current = (db: IDBDatabase, now: number) => kept(db, 'prices:now', currentUrl(), PRICE_MINUTES * MINUTE, now, parseCurrent)

function parseChange(body: any): Partial<Record<Coin, number>> {
  const out: Partial<Record<Coin, number>> = {}
  for (const c of COINS) if (typeof body?.coins?.[c] === 'number' && Number.isFinite(body.coins[c])) out[c] = body.coins[c]
  return out
}

/** Each coin's `n` prices, a point each `step` seconds from `start`: a coin missing one is left out. */
const parseChart = (start: number, n: number, step: number) => (body: any) => {
  const out: Partial<Record<Coin, number[]>> = {}
  for (const c of COINS) {
    const points: unknown = body?.coins?.[c]?.prices
    if (!Array.isArray(points)) continue
    const at: (number | undefined)[] = new Array(n).fill(undefined)
    for (const p of points) {
      const i = Math.round((Number(p?.timestamp) - start) / step)
      if (i >= 0 && i < n && positive(p?.price)) at[i] = p.price
    }
    if (at.every(positive)) out[c] = at as number[]
  }
  return out
}

/** The quotes for Home on `chain`: null where it has no prices (a test network), while the service
 * is off, or if the prices can't be read. The 24-hour changes, the days and the hours are each null
 * if they can't be read. */
export async function quotesFor(db: IDBDatabase, chain: number, now = Date.now()): Promise<Quotes | null> {
  if (!pricedTokens(chain).length) return null
  if (!(await serviceOn(db, PRICE_SERVICE_ID))) return null
  const [prices, pct, days, hours] = await Promise.all([
    current(db, now).catch(() => null),
    kept(db, 'prices:change', changeUrl(), PRICE_MINUTES * MINUTE, now, parseChange).catch(() => null),
    kept(db, 'prices:history', historyUrl(now), HISTORY_HOURS * 60 * MINUTE, now, parseChart(historyStart(now), DAYS, DAY_S)).catch(() => null),
    kept(db, 'prices:hours', hoursUrl(now), HOURLY_MINUTES * MINUTE, now, parseChart(hoursStart(now), HOURS, HOUR_S)).catch(() => null),
  ])
  if (!prices || !Object.keys(prices.usd).length) return null
  return { usd: prices.usd, pct, days, hours }
}

/** The price in dollars of `chain`'s own coin (its ETH) now, for a fee's value under a review: null
 * where the chain has no prices (a test network), while the service is off, or if it can't be read.
 * Only the prices are asked, the same fixed list, kept as Home's are. */
export async function nativeUsdFor(db: IDBDatabase, chain: number, now = Date.now()): Promise<number | null> {
  const coin = coinOf(chain, null)
  if (!coin || !(await serviceOn(db, PRICE_SERVICE_ID))) return null
  const prices = await current(db, now).catch(() => null)
  return prices?.usd[coin] ?? null
}

// --- valuing what a wallet holds ---

/** A token a wallet holds (token null: the chain's ETH), and how much; `chain`: the network it is
 * held on, where it isn't the chain the functions below are given (Home adds up every network the
 * account is on, lib/account-networks.ts). */
export interface Asset {
  token: Address | null
  symbol: string
  decimals: number
  balance: bigint
  chain?: number
}

const units = (a: Asset) => Number(formatUnits(a.balance, a.decimals))

/** One whole `token` (null: the chain's ETH): its value is the token's price, and its change and
 * its ridge over a range (rangeChangeOf, rangeRidgeOf) the price's, as a token's page shows them. */
export const oneOf = (token: Address | null): Asset => ({ token, symbol: '', decimals: 0, balance: 1n })

/** The asset's value in dollars now, or null if it has no price. */
export function usdOf(chain: number, a: Asset, q: Quotes): number | null {
  const c = coinOf(a.chain ?? chain, a.token)
  const p = c ? q.usd[c] : undefined
  return p === undefined ? null : units(a) * p
}

/** A token's price change over 24 hours, in %: 0 for a stablecoin; null if it has no price, or the
 * changes weren't read. */
export function dayChangeOf(chain: number, token: Address | null, q: Quotes): number | null {
  const c = coinOf(chain, token)
  if (!c || q.usd[c] === undefined) return null
  if (STABLE.includes(c)) return 0
  return q.pct?.[c] ?? null
}

/** The total in dollars of the assets with a price, and the symbols of those held without one,
 * which it leaves out. */
export function totalOf(chain: number, assets: Asset[], q: Quotes): { usd: number; left: string[] } {
  let usd = 0
  const left: string[] = []
  for (const a of assets) {
    const v = usdOf(chain, a, q)
    if (v !== null) usd += v
    else if (a.balance > 0n && !left.includes(a.symbol)) left.push(a.symbol)
  }
  return { usd, left }
}

/** The change of the total over 24 hours, in %, at today's amounts and each token's change (as its
 * row shows it); null where the total is 0, or a token in it has no change. */
export function balanceChangeOf(chain: number, assets: Asset[], q: Quotes): number | null {
  let now = 0
  let before = 0
  for (const a of assets) {
    const v = usdOf(chain, a, q)
    if (v === null || v === 0) continue
    const pct = dayChangeOf(a.chain ?? chain, a.token, q)
    if (pct === null) return null
    now += v
    before += v / (1 + pct / 100)
  }
  return before > 0 ? ((now - before) / before) * 100 : null
}

/** The total of today's assets with a price at each of the last `n` of `points`' prices (each
 * coin's `length` long), oldest first, then at today's. Null where `points` weren't read, a token
 * in the total misses one, or nothing in it is worth anything. */
function seriesOf(chain: number, assets: Asset[], q: Quotes, points: Partial<Record<Coin, number[]>> | null, length: number, n: number): number[] | null {
  if (!points) return null
  const series: number[] = new Array(n + 1).fill(0)
  for (const a of assets) {
    const c = coinOf(a.chain ?? chain, a.token)
    if (!c || q.usd[c] === undefined || a.balance === 0n) continue
    const history = points[c]
    if (!history || history.length !== length) return null
    const amount = units(a)
    history.slice(length - n).forEach((p, i) => (series[i] += amount * p))
    series[n] += amount * q.usd[c]!
  }
  return series.some((v) => v > 0) ? series : null
}

/** The ridge's series: the total of today's assets with a price at each of the last `days` days'
 * prices (DAYS at most), oldest first, then at today's. Null, so the ridge stands flat, where the
 * history wasn't read, a token in the total misses a day, or nothing in it is worth anything. */
export const ridgeOf = (chain: number, assets: Asset[], q: Quotes, days = DAYS): number[] | null => seriesOf(chain, assets, q, q.days, DAYS, Math.min(Math.max(days, 1), DAYS))

/** The ridge's series over 24 hours: the same at each of the last HOURS hours' prices, then at
 * today's; null as ridgeOf is, where the hours weren't read or a token misses one. */
export const hourRidgeOf = (chain: number, assets: Asset[], q: Quotes): number[] | null => seriesOf(chain, assets, q, q.hours, HOURS, HOURS)

/** The change of the total over the last `days` days (DAYS at most), in %: today's amounts at
 * today's prices against the same amounts at the price of the first of those days, 00:00 UTC `days`
 * days before today's. A stablecoin counts as unchanged, as in the 24-hour change. Null where the
 * history wasn't read, the total is 0, or a token in it misses a day. */
export function changeOverDays(chain: number, assets: Asset[], q: Quotes, days: number): number | null {
  if (!q.days) return null
  const n = Math.min(Math.max(days, 1), DAYS)
  let now = 0
  let before = 0
  for (const a of assets) {
    const v = usdOf(chain, a, q)
    if (v === null || v === 0) continue
    const c = coinOf(a.chain ?? chain, a.token)!
    now += v
    if (STABLE.includes(c)) {
      before += v
      continue
    }
    const history = q.days[c]
    if (!history || history.length !== DAYS) return null
    before += units(a) * history[DAYS - n]
  }
  return before > 0 ? ((now - before) / before) * 100 : null
}

// --- the range Home shows (#178) ---

/** The ranges Home shows the balance's change and its ridge over, in the order the switch lists
 * them: the default first. */
export const RANGES = ['24h', '1w', '1m'] as const
export type Range = (typeof RANGES)[number]

/** The days each range spans. 24h's change comes from the 24-hour changes and its ridge from the
 * hourly prices; 1W's and 1M's both from the daily points, as many before now. */
export const RANGE_DAYS: Record<Range, number> = { '24h': 1, '1w': 7, '1m': DAYS }

/** The settings store's key of the range this browser shows. */
export const RANGE_KEY = 'home:range'

export const isRange = (v: unknown): v is Range => typeof v === 'string' && (RANGES as readonly string[]).includes(v)

/** The range this browser shows: the one kept, or 24h. */
export async function rangeSetting(db: IDBDatabase): Promise<Range> {
  const v = await setting<unknown>(db, RANGE_KEY)
  return isRange(v) ? v : RANGES[0]
}

export const putRange = (db: IDBDatabase, r: Range) => putSetting(db, RANGE_KEY, r)

/** The range after `r`, as the range's button steps through them: 24h, 1W, 1M, then 24h again. */
export const nextRange = (r: Range): Range => RANGES[(RANGES.indexOf(r) + 1) % RANGES.length]

/** The balance's change over `range`, in %: over 24 hours from each token's 24-hour change
 * (balanceChangeOf); over a week or a month from the history (changeOverDays). */
export function rangeChangeOf(chain: number, assets: Asset[], q: Quotes, range: Range): number | null {
  return range === '24h' ? balanceChangeOf(chain, assets, q) : changeOverDays(chain, assets, q, RANGE_DAYS[range])
}

/** The ridge's series over `range`: over 24 hours from the hourly prices (hourRidgeOf); over a week
 * or a month from the daily ones (ridgeOf). */
export const rangeRidgeOf = (chain: number, assets: Asset[], q: Quotes, range: Range): number[] | null =>
  range === '24h' ? hourRidgeOf(chain, assets, q) : ridgeOf(chain, assets, q, RANGE_DAYS[range])

/** The ridge's height a series spans at least on Home's band, as a share of its highest value: a
 * stablecoin's cents don't fill the band as if they were a swing. A series that spans it or more
 * fills either band, its own range from top to foot. */
export const MIN_SPAN = 0.02
/** A token's band, its scale in steps of 0.01 % of the price (47; Max, 15 Dec: "a more sensitive
 * line to cover like 0.01% drops"): a series flatter than MIN_SPAN spans its own range rounded up to
 * a whole step, never less than FINE_FLOOR. Ten steps over the band's 32 px from 33 % to its foot
 * (--space-9, 48 px), 3.2 px a step, more than the line's 2 px, so one step reads; a finer scale
 * would make a stablecoin's noise a swing. */
export const FINE_STEP = 0.0001
export const FINE_FLOOR = 10 * FINE_STEP
/** A band a ridge is drawn in: where its highest and its lowest value stand, in % of the band from
 * its top; where a series flatter than MIN_SPAN stands, centred between them or from the lowest's
 * line; and the height such a series spans, as a share of its highest value: at least `floor`, in
 * whole `step`s. Home's horizon (components.css, 30), MIN_SPAN, one step; a token's band, its lowest
 * value on the band's foot, its scale the price's own range in steps of 0.01 % (47). */
export interface Band {
  high: number
  low: number
  flat: 'centre' | 'low'
  floor: number
  step: number
}
export const HOME_BAND: Band = { high: 33, low: 76, flat: 'centre', floor: MIN_SPAN, step: MIN_SPAN }
export const TOKEN_BAND: Band = { high: 33, low: 100, flat: 'low', floor: FINE_FLOOR, step: FINE_STEP }

/** The share of its highest value, `hi`, a series from `lo` spans on `band`: its own where that is
 * MIN_SPAN or more; else its own in whole steps, at least the band's floor. */
export function spanOf(hi: number, lo: number, band: Band): number {
  const own = (hi - lo) / hi
  if (own >= MIN_SPAN) return own
  // a billionth let go, so a float's error never adds a step
  return Math.max(band.floor, Math.ceil(own / band.step - 1e-9) * band.step)
}

/** The ridge's points in `band`, x in % of the line's box and y in % of the band, oldest first;
 * null for a flat ridge (no series). */
export function ridgeShape(series: number[] | null, band: Band = HOME_BAND): { x: number; y: number }[] | null {
  if (!series || series.length < 2) return null
  const hi = Math.max(...series)
  const lo = Math.min(...series)
  if (!(hi > 0)) return null
  const span = hi * spanOf(hi, lo, band)
  const base = hi - lo >= hi * MIN_SPAN || band.flat === 'low' ? lo : (hi + lo) / 2 - span / 2
  const r = (v: number) => Math.round(v * 100) / 100
  return series.map((v, i) => ({ x: r((i / (series.length - 1)) * 100), y: r(band.low - ((v - base) / span) * (band.low - band.high)) }))
}

// --- a point on a token's line, read by hover, drag or the arrow keys (47) ---

/** The time, in ms, of the `i`th point of `range`'s series (rangeRidgeOf) at `now`, oldest first:
 * over 24 hours, the hour of each hourly price (hoursStart, a point an hour); over a week or a
 * month, 00:00 UTC of each daily price's day, the last of them yesterday's. The series' last point,
 * after these, is now. */
export function pointTime(range: Range, i: number, now: number): number {
  if (range === '24h') return (hoursStart(now) + i * HOUR_S) * 1000
  return (historyStart(now) + (DAYS - RANGE_DAYS[range] + i) * DAY_S) * 1000
}

/** The one of `n` points nearest a pointer at `x`, a share of the line's width from its left (0)
 * to its right (1), as ridgeShape spaces them evenly across it; past either end, that end's. */
export const nearestPoint = (x: number, n: number): number => Math.min(n - 1, Math.max(0, Math.round(x * (n - 1))))

/** A point's time in words, in `locale` (the browser's where none is given): over 24 hours its day
 * and hour, "3 Dec, 14:00", in `zone` (the browser's); over a week or a month its day, "3 Dec", the
 * day the price is of, at 00:00 UTC. */
export function pointTimeText(ms: number, range: Range, locale?: string, zone?: string): string {
  const hours = range === '24h'
  return new Intl.DateTimeFormat(locale, { day: 'numeric', month: 'short', ...(hours ? { hour: 'numeric', minute: '2-digit', timeZone: zone } : { timeZone: 'UTC' }) }).format(ms)
}

/** The change in % from `series`' first point to its `i`th, as a token's line reads a point; a
 * stablecoin's 0, as its change over the range counts it unchanged (changeOverDays). */
export const pointChange = (series: number[], i: number, coin: Coin): number => (STABLE.includes(coin) ? 0 : ((series[i] - series[0]) / series[0]) * 100)

// --- in words ---

const USD = new Intl.NumberFormat('en-US', { minimumFractionDigits: 2, maximumFractionDigits: 2 })

/** A value in dollars as Home writes it, after its sign: "5,392.23". */
export const usdText = (v: number) => USD.format(v)

/** Dollars with as many decimals as tell a series' lowest and highest values apart, 2 to 6. */
function rangeFormat(series: number[]): Intl.NumberFormat {
  const hi = Math.max(...series)
  const lo = Math.min(...series)
  // a billionth let go, so 0.0001 apart takes 4 decimals, not 5
  const apart = hi > lo ? Math.ceil(-Math.log10(hi - lo) - 1e-9) : 2
  const d = Math.min(6, Math.max(2, apart))
  return new Intl.NumberFormat('en-US', { minimumFractionDigits: d, maximumFractionDigits: d })
}

/** A series' lowest and highest values in dollars, after their signs, as a token's band says its
 * scale (47): with as many decimals as tell the two apart, 2 to 6, so a stablecoin's week reads
 * "0.9997" to "1.0001" where usdText says "1.00" twice, and ETH's "2,918.30" to "3,214.37". */
export function rangeUsdText(series: number[]): { lo: string; hi: string } {
  const f = rangeFormat(series)
  return { lo: f.format(Math.min(...series)), hi: f.format(Math.max(...series)) }
}

/** A point of `series` in dollars, after its sign, as a token's line reads it (47): with the
 * decimals its band's range takes (rangeUsdText), so a stablecoin's points read "0.9997", not
 * "1.00" each. */
export const pointUsdText = (v: number, series: number[]) => rangeFormat(series).format(v)

/** A value in dollars as Home's poster writes it, after its sign: as usdText, without the cents
 * from $1,000,000 up, cut off, so rounded down ("1,234,567"), as "$1,234,567.89" is 290 px at the
 * poster's long size and the 320 px side panel leaves the figure 288 (#182). */
export function posterUsdText(v: number): string {
  const text = usdText(v)
  const whole = text.slice(0, text.indexOf('.'))
  return Number(whole.replaceAll(',', '')) >= 1_000_000 ? whole : text
}

/** A fee's value in dollars as a review writes it, after its sign: `wei` of the chain's ETH at
 * `price`, rounded up to the cent, as the fee is at most its amount ("0.32", and "0.01" for less
 * than a cent); a billionth of the value is let go first, so a float's error never adds a cent. */
export function feeUsdText(wei: bigint, price: number): string {
  const cents = Number(formatUnits(wei, 18)) * price * 100
  return usdText(Math.max(0, Math.ceil(cents * (1 - 1e-9))) / 100)
}

/** A change in % as Home writes it, with two decimals and its sign ("+1.24%", "−0.50%"), and
 * whether it is up or down; one that rounds to 0 is "+0.00%", neither. */
export function changeText(pct: number): { text: string; sign: 'up' | 'down' | null } {
  const r = Math.round(pct * 100) / 100
  if (r === 0) return { text: '+0.00%', sign: null }
  return r > 0 ? { text: `+${r.toFixed(2)}%`, sign: 'up' } : { text: `−${(-r).toFixed(2)}%`, sign: 'down' }
}
