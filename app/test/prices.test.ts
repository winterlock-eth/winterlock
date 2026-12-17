// Home's prices (lib/prices.ts): the same fixed list asked by every member, kept for a while, nothing
// asked while the service is off or on a test network; the total and what it leaves out, the
// 24-hour changes in words, and the ridge's series from the history, 24h's from the hourly prices;
// the range Home shows them over (#178: 24h, 1W, 1M) and its setting; a token's band's scale, in
// steps of 0.01 % (Max, 15 Dec), and its range in words; a point on a token's line, read by hover,
// drag or the arrow keys (Q142); a review's fee in dollars.

import { type Address, getAddress, parseEther, parseUnits } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { WETH } from '../src/lib/balance-changes'
import { putSetting, setting } from '../src/lib/db'
import {
  type Asset,
  COINS,
  type Coin,
  DAYS,
  FINE_FLOOR,
  FINE_STEP,
  HISTORY_HOURS,
  HOURLY_MINUTES,
  HOURS,
  HOME_BAND,
  MIN_SPAN,
  PRICED,
  PRICE_API,
  PRICE_MINUTES,
  type Quotes,
  type Range,
  RANGES,
  RANGE_DAYS,
  RANGE_KEY,
  TOKEN_BAND,
  TOP,
  TOP_COINS,
  balanceChangeOf,
  changeOverDays,
  changeText,
  changeUrl,
  coinOf,
  currentUrl,
  dayChangeOf,
  emptyRows,
  feeUsdText,
  historyStart,
  historyUrl,
  hourRidgeOf,
  hoursStart,
  hoursUrl,
  nativeUsdFor,
  nearestPoint,
  nextRange,
  oneOf,
  pointChange,
  pointTime,
  pointTimeText,
  pointUsdText,
  putRange,
  quotesFor,
  rangeChangeOf,
  rangeRidgeOf,
  rangeSetting,
  rangeUsdText,
  ridgeOf,
  ridgeShape,
  spanOf,
  totalOf,
  usdOf,
  usdText,
} from '../src/lib/prices'
import { PRICE_SERVICE_ID, SERVICES, setServiceOn } from '../src/lib/services'
import { stubNetwork } from './chain-stand-in'
import { freshDb } from './helpers'
import { PriceStandIn } from './price-stand-in'

afterEach(() => vi.unstubAllGlobals())

const USDC_1 = PRICED[1][2].token!
const USDT_1 = PRICED[1][1].token!
/** A token no list names, and a wallet. */
const OTHER: Address = '0x00000000000000000000000000000000000c0ffe'
const WALLET: Address = '0x53fB19D2A3a5b9cBd8bAb6ec3F0AEbB2C1E701e8'

const NOW = Date.UTC(2026, 11, 13, 11, 56)
const ramp = (from: number, step: number, n = DAYS) => Array.from({ length: n }, (_, i) => from + i * step)
const DATA = {
  usd: { 'coingecko:ethereum': 2000, 'coingecko:tether': 1, 'coingecko:usd-coin': 0.9999, 'coingecko:weth': 2000, 'coingecko:dai': 1, 'coingecko:wrapped-bitcoin': 50_000 },
  pct: { 'coingecko:ethereum': 1.2345, 'coingecko:tether': 0.03, 'coingecko:usd-coin': -0.02, 'coingecko:weth': 1.2, 'coingecko:dai': 0, 'coingecko:wrapped-bitcoin': -0.5 },
  days: { 'coingecko:ethereum': ramp(1700, 10), 'coingecko:tether': ramp(1, 0), 'coingecko:usd-coin': ramp(1, 0), 'coingecko:weth': ramp(1700, 10), 'coingecko:dai': ramp(1, 0), 'coingecko:wrapped-bitcoin': ramp(40_000, 100) },
  // the last 24 hours: ETH from 1977 to 2000, a point an hour
  hours: { 'coingecko:ethereum': ramp(1977, 1, HOURS), 'coingecko:tether': ramp(1, 0, HOURS), 'coingecko:usd-coin': ramp(1, 0, HOURS), 'coingecko:weth': ramp(1977, 1, HOURS), 'coingecko:dai': ramp(1, 0, HOURS), 'coingecko:wrapped-bitcoin': ramp(49_000, 40, HOURS) },
} satisfies { usd: Record<Coin, number>; pct: Record<Coin, number>; days: Record<Coin, number[]>; hours: Record<Coin, number[]> }

const eth = (v: string): Asset => ({ token: null, symbol: 'ETH', decimals: 18, balance: parseEther(v) })
const usdc = (v: string): Asset => ({ token: USDC_1, symbol: 'USDC', decimals: 6, balance: parseUnits(v, 6) })
const other = (v: string): Asset => ({ token: OTHER, symbol: 'COFFEE', decimals: 18, balance: parseEther(v) })
const quotes = (q: Partial<Quotes> = {}): Quotes => ({ usd: DATA.usd, pct: DATA.pct, days: DATA.days, hours: DATA.hours, ...q })

describe('the prices asked', () => {
  it('lists each mainnet’s tokens at their checksummed contracts, ETH, USDT and USDC first; a test network prices nothing', () => {
    expect(Object.keys(PRICED).map(Number).sort((a, b) => a - b)).toEqual([1, 8453, 42161])
    for (const chain of [1, 42161, 8453]) {
      const p = PRICED[chain]
      for (const t of p) if (t.token) expect(getAddress(t.token)).toBe(t.token)
      expect(p.find((t) => t.symbol === 'WETH')?.token).toBe(WETH[chain])
      // in COINS's order, each coin once
      expect(p.map((t) => t.coin)).toEqual(COINS.filter((c) => p.some((t) => t.coin === c)))
    }
    for (const chain of [1, 42161]) {
      expect(PRICED[chain].slice(0, TOP).map((t) => t.symbol)).toEqual(['ETH', 'USDT', 'USDC'])
      expect(new Set(PRICED[chain].map((t) => t.coin))).toEqual(new Set(COINS))
    }
    expect(TOP_COINS).toEqual(['coingecko:ethereum', 'coingecko:tether', 'coingecko:usd-coin'])
    // Base: Circle's native USDC and WETH9's predeploy, no USDT, DAI or WBTC
    expect(PRICED[8453].map((t) => [t.symbol, t.token])).toEqual([
      ['ETH', null],
      ['USDC', '0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913'],
      ['WETH', '0x4200000000000000000000000000000000000006'],
    ])
    expect(emptyRows(8453, null)).toEqual([{ token: '0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913', symbol: 'USDC', decimals: 6 }])
    expect(emptyRows(1, null).map((r) => r.symbol)).toEqual(['USDT', 'USDC'])
    expect(coinOf(1, null)).toBe('coingecko:ethereum')
    expect(coinOf(1, USDC_1.toLowerCase() as Address)).toBe('coingecko:usd-coin')
    expect(coinOf(1, OTHER)).toBeNull()
    expect(coinOf(11155111, null)).toBeNull()
  })

  it('asks the same fixed list for every wallet and chain, never a held token or an address', async () => {
    const urls: string[][] = []
    for (const chain of [1, 42161]) {
      const { db } = await freshDb()
      const llama = new PriceStandIn(DATA)
      stubNetwork(llama)
      expect(await quotesFor(db, chain, NOW)).not.toBeNull()
      urls.push(llama.asked)
    }
    expect(urls[0]).toEqual([currentUrl(), changeUrl(), historyUrl(NOW), hoursUrl(NOW)])
    expect(urls[1]).toEqual(urls[0])
    const list = COINS.join(',')
    expect(urls[0]).toEqual([
      `${PRICE_API}/prices/current/${list}`,
      `${PRICE_API}/percentage/${list}`,
      `${PRICE_API}/chart/${list}?start=${historyStart(NOW)}&span=${DAYS}&period=1d`,
      `${PRICE_API}/chart/${list}?start=${hoursStart(NOW)}&span=24&period=1h&searchWidth=600`,
    ])
    // no contract, no address of any kind, in any of them
    for (const u of urls.flat()) expect(u).not.toMatch(/0x/i)
    for (const u of urls.flat()) for (const a of [OTHER, WALLET, USDC_1, USDT_1]) expect(u.toLowerCase()).not.toContain(a.slice(2).toLowerCase())
    // the history starts at 00:00 UTC, the same all day long
    expect(historyStart(NOW)).toBe(Date.UTC(2026, 10, 13) / 1000)
    expect(historyUrl(Date.UTC(2026, 11, 13, 0, 0, 1))).toBe(historyUrl(Date.UTC(2026, 11, 13, 23, 59)))
  })

  it('keeps the prices for a few minutes and the history for a few hours, and asks again after', async () => {
    const { db } = await freshDb()
    const llama = new PriceStandIn(DATA)
    stubNetwork(llama)
    const first = await quotesFor(db, 1, NOW)
    expect(first?.usd['coingecko:ethereum']).toBe(2000)
    expect(first?.days?.['coingecko:ethereum']).toEqual(DATA.days['coingecko:ethereum'])
    expect(llama.asked).toHaveLength(4)
    // a minute later: nothing asked
    expect(await quotesFor(db, 1, NOW + 60_000)).toEqual(first)
    expect(llama.asked).toHaveLength(4)
    // past the prices' minutes, into the next hour (11:56 to 12:01 UTC): the prices, the changes
    // and the hours again, not the history
    llama.data = { ...DATA, usd: { ...DATA.usd, 'coingecko:ethereum': 2100 } }
    const at = NOW + PRICE_MINUTES * 60_000
    const later = await quotesFor(db, 1, at)
    expect(later?.usd['coingecko:ethereum']).toBe(2100)
    expect(llama.asked.slice(4)).toEqual([currentUrl(), changeUrl(), hoursUrl(at)])
    // past the history's hours, the same day: the history again
    await quotesFor(db, 1, NOW + HISTORY_HOURS * 3_600_000)
    expect(llama.asked.slice(7)).toEqual([currentUrl(), changeUrl(), historyUrl(NOW), hoursUrl(NOW + HISTORY_HOURS * 3_600_000)])
    // a new day: a new history, from the next day on
    const tomorrow = NOW + 86_400_000
    await quotesFor(db, 1, tomorrow)
    expect(llama.asked.slice(-2)).toEqual([historyUrl(tomorrow), hoursUrl(tomorrow)])
    expect(historyStart(tomorrow) - historyStart(NOW)).toBe(86_400)
    expect((await setting<{ url: string }>(db, 'prices:history'))?.url).toBe(historyUrl(tomorrow))
  })

  it('asks the 24 hours before this hour, a point an hour, the same all hour long, and keeps them until the next hour', async () => {
    // 11:56 UTC: from 11:00 the day before to 10:00 today, 24 points; now's price after them
    expect(hoursStart(NOW)).toBe(Date.UTC(2026, 11, 12, 11) / 1000)
    expect(HOURS).toBe(24)
    expect(hoursUrl(Date.UTC(2026, 11, 13, 11, 0, 0))).toBe(hoursUrl(Date.UTC(2026, 11, 13, 11, 59, 59)))
    expect(hoursStart(Date.UTC(2026, 11, 13, 12)) - hoursStart(NOW)).toBe(3_600)
    const { db } = await freshDb()
    const llama = new PriceStandIn(DATA)
    stubNetwork(llama)
    const q = await quotesFor(db, 1, NOW)
    expect(q?.hours?.['coingecko:ethereum']).toEqual(DATA.hours['coingecko:ethereum'])
    expect(Object.keys(q!.hours!)).toEqual([...COINS])
    // three minutes later, the same hour: nothing asked
    await quotesFor(db, 1, NOW + 3 * 60_000)
    expect(llama.asked).toHaveLength(4)
    // the next hour: the hours again, the history kept
    await quotesFor(db, 1, NOW + 4 * 60_000)
    expect(llama.asked.slice(4)).toEqual([hoursUrl(NOW + 4 * 60_000)])
    expect((await setting<{ url: string }>(db, 'prices:hours'))?.url).toBe(hoursUrl(NOW + 4 * 60_000))
    // kept through the hour it was asked in, never past HOURLY_MINUTES; another hour, even back, asks again
    const { db: db2 } = await freshDb()
    stubNetwork(llama)
    await quotesFor(db2, 1, Date.UTC(2026, 11, 13, 11, 0))
    const n = llama.asked.length
    await quotesFor(db2, 1, Date.UTC(2026, 11, 13, 11, 0) + (HOURLY_MINUTES - 1) * 60_000)
    expect(llama.asked.slice(n).filter((u) => u.includes('period=1h'))).toEqual([])
    await quotesFor(db2, 1, Date.UTC(2026, 11, 13, 10, 59))
    expect(llama.asked.slice(n).filter((u) => u.includes('period=1h'))).toEqual([hoursUrl(Date.UTC(2026, 11, 13, 10, 59))])
  })

  it('asks nothing while the service is off, and nothing on a test network', async () => {
    const { db } = await freshDb()
    expect(SERVICES.find((s) => s.id === PRICE_SERVICE_ID)).toMatchObject({ switchable: true, defaultOn: true })
    const net = stubNetwork()
    expect(await quotesFor(db, 11155111, NOW)).toBeNull()
    expect(net.asked).toEqual([])
    await setServiceOn(db, PRICE_SERVICE_ID, false)
    expect(await quotesFor(db, 1, NOW)).toBeNull()
    expect(net.asked).toEqual([])
    // kept answers aren't used while it is off either
    await setServiceOn(db, PRICE_SERVICE_ID, true)
    stubNetwork(new PriceStandIn(DATA))
    expect(await quotesFor(db, 1, NOW)).not.toBeNull()
    await setServiceOn(db, PRICE_SERVICE_ID, false)
    const off = stubNetwork()
    expect(await quotesFor(db, 1, NOW + 1000)).toBeNull()
    expect(off.asked).toEqual([])
  })

  it('without the prices there are none; without the changes or the history, only those are missing', async () => {
    const { db } = await freshDb()
    stubNetwork({ handles: () => true, handle: async () => new Response('busy', { status: 429 }) })
    expect(await quotesFor(db, 1, NOW)).toBeNull()
    const { db: db2 } = await freshDb()
    const llama = new PriceStandIn({ usd: DATA.usd })
    stubNetwork(llama)
    const q = await quotesFor(db2, 1, NOW)
    expect(q?.pct).toEqual({})
    // a coin without every day, or every hour, is left out
    expect(q?.days).toEqual({})
    expect(q?.hours).toEqual({})
  })

  it('on a test network a wallet that holds nothing lists the tokens the app knows there; on a mainnet ETH, USDT and USDC', () => {
    const sepoliaUsdc: Address = '0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238'
    expect(emptyRows(11155111, sepoliaUsdc).map((t) => [t.symbol, t.token])).toEqual([
      ['USDC', sepoliaUsdc],
      ['WETH', WETH[11155111]],
    ])
    expect(emptyRows(11155111, null).map((t) => t.symbol)).toEqual(['WETH'])
    expect(emptyRows(1, USDC_1).map((t) => [t.symbol, t.token])).toEqual([
      ['USDT', USDT_1],
      ['USDC', USDC_1],
    ])
  })
})

describe('valuing a wallet', () => {
  it('totals the tokens with a price and names those it leaves out', () => {
    const t = totalOf(1, [eth('1.5'), usdc('250'), other('3'), other('1'), { ...other('0'), symbol: 'ZERO' }], quotes())
    expect(t.usd).toBeCloseTo(3000 + 249.975, 6)
    expect(t.left).toEqual(['COFFEE'])
    expect(usdText(t.usd)).toBe('3,249.98')
    expect(usdText(0)).toBe('0.00')
    // a test network prices nothing: everything held is left out
    expect(totalOf(11155111, [eth('1'), usdc('5')], quotes())).toEqual({ usd: 0, left: ['ETH', 'USDC'] })
  })

  it('says a 24-hour change with two decimals and its sign; a stablecoin’s is +0.00%', () => {
    expect(changeText(1.2345)).toEqual({ text: '+1.23%', sign: 'up' })
    expect(changeText(4.215)).toEqual({ text: '+4.22%', sign: 'up' })
    expect(changeText(-0.5)).toEqual({ text: '−0.50%', sign: 'down' })
    expect(changeText(0.004)).toEqual({ text: '+0.00%', sign: null })
    expect(changeText(-0.004)).toEqual({ text: '+0.00%', sign: null })
    const q = quotes()
    expect(dayChangeOf(1, null, q)).toBe(1.2345)
    expect(dayChangeOf(1, USDC_1, q)).toBe(0)
    expect(dayChangeOf(1, USDT_1, q)).toBe(0)
    expect(dayChangeOf(1, OTHER, q)).toBeNull()
    expect(dayChangeOf(1, null, quotes({ pct: null }))).toBeNull()
  })

  it('works out the balance’s change from each token’s, at today’s amounts', () => {
    const q = quotes({ pct: { ...DATA.pct, 'coingecko:ethereum': 10 } })
    // 1 ETH at 2000, up 10 %, was 1818.18; 2000 USDC, a stablecoin, unchanged
    const pct = balanceChangeOf(1, [eth('1'), usdc('2000'), other('5')], q)!
    expect(pct).toBeCloseTo(((2000 + 1999.8 - (2000 / 1.1 + 1999.8)) / (2000 / 1.1 + 1999.8)) * 100, 9)
    expect(changeText(pct)).toEqual({ text: '+4.76%', sign: 'up' })
    expect(balanceChangeOf(1, [eth('1')], quotes({ pct: { ...DATA.pct, 'coingecko:ethereum': -2 } }))).toBeCloseTo(-2, 9)
    // nothing worth anything, or a token's change not read: no change
    expect(balanceChangeOf(1, [eth('0'), other('5')], q)).toBeNull()
    expect(balanceChangeOf(1, [eth('1')], quotes({ pct: {} }))).toBeNull()
  })

  it('draws the ridge from today’s holdings at each day’s price, then today’s; flat without every day', () => {
    const q = quotes()
    const s = ridgeOf(1, [eth('2'), usdc('100'), other('9')], q)!
    expect(s).toHaveLength(DAYS + 1)
    expect(s[0]).toBeCloseTo(2 * 1700 + 100, 9)
    expect(s[DAYS - 1]).toBeCloseTo(2 * (1700 + 29 * 10) + 100, 9)
    expect(s[DAYS]).toBeCloseTo(2 * 2000 + 99.99, 9)
    // a day missing for a token it holds: flat; for one it doesn't hold: drawn
    const gap = { ...DATA.days, 'coingecko:ethereum': DATA.days['coingecko:ethereum'].slice(1) }
    expect(ridgeOf(1, [eth('2')], quotes({ days: gap }))).toBeNull()
    expect(ridgeOf(1, [usdc('100')], quotes({ days: gap }))).not.toBeNull()
    expect(ridgeOf(1, [eth('2')], quotes({ days: null }))).toBeNull()
    // nothing held: flat
    expect(ridgeOf(1, [eth('0'), usdc('0')], q)).toBeNull()
  })

  it('places the ridge’s highest value at 33 % of the band and its lowest at 76 %; a stablecoin’s cents stay near flat', () => {
    const shape = ridgeShape([100, 50, 75, 100])!
    expect(shape).toEqual([
      { x: 0, y: 33 },
      { x: 33.33, y: 76 },
      { x: 66.67, y: 54.5 },
      { x: 100, y: 33 },
    ])
    const stable = ridgeShape([1000, 999.9, 1000.1])!
    for (const p of stable) expect(Math.abs(p.y - 54.5)).toBeLessThan(2)
    expect(ridgeShape(null)).toBeNull()
    expect(ridgeShape([0, 0, 0])).toBeNull()
  })

  it('on a token’s band the lowest value stands on its foot, a stablecoin’s too, never at the middle (Q124)', () => {
    expect(ridgeShape([100, 50, 75, 100], TOKEN_BAND)).toEqual([
      { x: 0, y: 33 },
      { x: 33.33, y: 100 },
      { x: 66.67, y: 66.5 },
      { x: 100, y: 33 },
    ])
    // 0.02 % apart: two steps of the finest scale's ten
    const stable = ridgeShape([1000, 999.9, 1000.1], TOKEN_BAND)!
    expect(stable.map((p) => p.y)).toEqual([93.3, 100, 86.6])
    expect(ridgeShape([1, 1, 1], TOKEN_BAND)!.map((p) => p.y)).toEqual([100, 100, 100])
  })

  // Max, 15 Dec: "on the stable coin -> maybe show a more sensetive line to cover like 0.01% drops"
  describe('a token’s band, its scale in steps of 0.01 %', () => {
    // the band's 48 px; the ridge from 33 % to the foot, 32.16 px
    const px = (dy: number) => (dy / 100) * 48

    it('a 0.01 % drop shows: 3.2 px, more than the line’s 2 px, where it lay flat at under 1 px', () => {
      const [a, b] = ridgeShape([1, 0.9999], TOKEN_BAND)!
      expect(px(b.y - a.y)).toBeCloseTo(3.2, 1)
      // Home's band keeps its 2 % floor: there the same drop is a fraction of a pixel
      const [h1, h2] = ridgeShape([1, 0.9999])!
      expect(px(h2.y - h1.y)).toBeLessThan(0.5)
    })

    it('noise stays flat: never finer than ten steps, so 0.001 % stays a third of a pixel', () => {
      const [a, b] = ridgeShape([1, 0.99999], TOKEN_BAND)!
      expect(px(b.y - a.y)).toBeLessThan(0.5)
      expect(spanOf(1, 1, TOKEN_BAND)).toBe(FINE_FLOOR)
      expect(spanOf(1, 0.9996, TOKEN_BAND)).toBe(FINE_FLOOR)
      expect(FINE_FLOOR).toBe(10 * FINE_STEP)
      expect(FINE_STEP).toBe(0.0001)
    })

    it('above the floor, the price’s own range rounded up to a whole step, so the scale moves in steps and its top reaches the band’s 33 % or near it', () => {
      expect(spanOf(1, 0.9985, TOKEN_BAND)).toBeCloseTo(0.0015, 10)
      expect(spanOf(1, 0.99849, TOKEN_BAND)).toBeCloseTo(0.0016, 10)
      expect(spanOf(1, 0.995, TOKEN_BAND)).toBeCloseTo(0.005, 10)
      const ys = ridgeShape([1, 0.9985, 0.999], TOKEN_BAND)!.map((p) => p.y)
      expect([Math.min(...ys), Math.max(...ys)]).toEqual([33, 100])
    })

    it('a coin that moves widely keeps today’s scale: 2 % or more is its own range, top to foot, on either band', () => {
      for (const lo of [98, 90, 50]) {
        expect(spanOf(100, lo, TOKEN_BAND)).toBeCloseTo((100 - lo) / 100, 10)
        expect(spanOf(100, lo, HOME_BAND)).toBeCloseTo((100 - lo) / 100, 10)
      }
      expect(spanOf(100, 99, HOME_BAND)).toBe(MIN_SPAN)
    })

    it('a stablecoin’s week: each 0.01 % a step of 3.2 px, the range in words with as many decimals as tell its ends apart', () => {
      const week = [1.0001, 0.9999, 0.9997, 0.9999, 1.0001, 0.9998, 0.9997, 0.9999]
      const ys = ridgeShape(week, TOKEN_BAND)!.map((p) => p.y)
      expect(ys).toEqual([73.2, 86.6, 100, 86.6, 73.2, 93.3, 100, 86.6])
      expect(rangeUsdText(week)).toEqual({ lo: '0.9997', hi: '1.0001' })
      expect(rangeUsdText([0.9999, 1])).toEqual({ lo: '0.9999', hi: '1.0000' })
      expect(rangeUsdText([0.99995, 0.99999])).toEqual({ lo: '0.99995', hi: '0.99999' })
      expect(rangeUsdText([2918.3, 3214.37, 3100])).toEqual({ lo: '2,918.30', hi: '3,214.37' })
      expect(rangeUsdText([0.9999, 0.9999])).toEqual({ lo: '1.00', hi: '1.00' })
    })
  })

  it('reads the service’s answers as it gives them', async () => {
    const { db } = await freshDb()
    const start = historyStart(NOW)
    const hour = hoursStart(NOW)
    // the shape of its answers on 13 Dec 2026, with one day missing for WBTC
    const body: Record<string, unknown> = {
      [currentUrl()]: { coins: { 'coingecko:ethereum': { price: 1469.98, symbol: 'ETH', timestamp: 1797179775, confidence: 0.999 }, 'coingecko:unknown': { price: 1 } } },
      [changeUrl()]: { coins: { 'coingecko:ethereum': -2.5, 'coingecko:tether': 'n/a' } },
      [historyUrl(NOW)]: {
        coins: {
          'coingecko:ethereum': { symbol: 'ETH', confidence: 0.99, prices: Array.from({ length: DAYS }, (_, i) => ({ timestamp: start + i * 86_400 + 30, price: 1400 + i })) },
          'coingecko:wrapped-bitcoin': { symbol: 'WBTC', confidence: 0.99, prices: Array.from({ length: DAYS - 1 }, (_, i) => ({ timestamp: start + i * 86_400, price: 47_000 })) },
        },
      },
      // as read on 14 Dec 2026: ETH's points a few seconds before the hour, DAI's up to 7 minutes
      // off it; here WBTC misses an hour
      [hoursUrl(NOW)]: {
        coins: {
          'coingecko:ethereum': { symbol: 'ETH', confidence: 0.99, prices: Array.from({ length: HOURS }, (_, i) => ({ timestamp: hour + i * 3_600 - 7, price: 1480 + i })) },
          'coingecko:dai': { symbol: 'DAI', confidence: 0.99, prices: Array.from({ length: HOURS }, (_, i) => ({ timestamp: hour + i * 3_600 + (i % 2 ? 416 : -134), price: 0.9997 })) },
          'coingecko:wrapped-bitcoin': { symbol: 'WBTC', confidence: 0.99, prices: Array.from({ length: HOURS - 1 }, (_, i) => ({ timestamp: hour + i * 3_600, price: 47_800 })) },
        },
      },
    }
    stubNetwork({ handles: (u) => u in body, handle: async (u) => Response.json(body[u]) })
    const q = (await quotesFor(db, 1, NOW))!
    expect(q.usd).toEqual({ 'coingecko:ethereum': 1469.98 })
    expect(q.pct).toEqual({ 'coingecko:ethereum': -2.5 })
    expect(Object.keys(q.days!)).toEqual(['coingecko:ethereum'])
    expect(q.days!['coingecko:ethereum']![29]).toBe(1429)
    expect(Object.keys(q.hours!)).toEqual(['coingecko:ethereum', 'coingecko:dai'])
    expect(q.hours!['coingecko:ethereum']).toEqual(Array.from({ length: HOURS }, (_, i) => 1480 + i))
    expect(q.hours!['coingecko:dai']).toHaveLength(HOURS)
  })
})

describe('the range Home shows (#178)', () => {
  it('works out the change over a week and a month from the daily points, at today’s amounts, a stablecoin unchanged', () => {
    const q = quotes()
    // ETH's days run 1700, 1710 … 1990 (00:00 UTC, 30 days before today to yesterday), 2000 now
    const usdcNow = 100 * 0.9999
    const week = changeOverDays(1, [eth('2'), usdc('100'), other('9')], q, 7)!
    expect(week).toBeCloseTo(((2 * 2000 + usdcNow - (2 * 1930 + usdcNow)) / (2 * 1930 + usdcNow)) * 100, 9)
    const month = changeOverDays(1, [eth('2'), usdc('100')], q, 30)!
    expect(month).toBeCloseTo(((2 * 2000 + usdcNow - (2 * 1700 + usdcNow)) / (2 * 1700 + usdcNow)) * 100, 9)
    expect(changeText(changeOverDays(1, [eth('1')], q, 7)!)).toEqual({ text: '+3.63%', sign: 'up' })
    expect(changeText(changeOverDays(1, [eth('1')], q, 30)!)).toEqual({ text: '+17.65%', sign: 'up' })
    // a fall
    const down = quotes({ days: { ...DATA.days, 'coingecko:ethereum': ramp(2500, -10) } })
    expect(changeText(changeOverDays(1, [eth('1')], down, 30)!)).toEqual({ text: '−20.00%', sign: 'down' })
    // a stablecoin alone: unchanged, as in the 24-hour change, whatever its days' cents
    expect(changeOverDays(1, [usdc('500')], quotes({ days: { ...DATA.days, 'coingecko:usd-coin': ramp(0.98, 0) } }), 7)).toBe(0)
    // no history, a held token missing a day, or nothing worth anything: no change
    expect(changeOverDays(1, [eth('1')], quotes({ days: null }), 7)).toBeNull()
    expect(changeOverDays(1, [eth('1')], quotes({ days: { ...DATA.days, 'coingecko:ethereum': DATA.days['coingecko:ethereum'].slice(1) } }), 7)).toBeNull()
    expect(changeOverDays(1, [eth('0'), other('5')], q, 7)).toBeNull()
  })

  it('takes 24h’s change from the 24-hour changes, 1W’s and 1M’s from the history', () => {
    const q = quotes()
    const assets = [eth('1.5'), usdc('250')]
    expect(RANGES).toEqual(['24h', '1w', '1m'])
    expect(RANGE_DAYS).toEqual({ '24h': 1, '1w': 7, '1m': DAYS })
    expect(rangeChangeOf(1, assets, q, '24h')).toBe(balanceChangeOf(1, assets, q))
    expect(rangeChangeOf(1, assets, q, '1w')).toBe(changeOverDays(1, assets, q, 7))
    expect(rangeChangeOf(1, assets, q, '1m')).toBe(changeOverDays(1, assets, q, 30))
    // the 24-hour change needs no history; the others need no 24-hour changes
    expect(rangeChangeOf(1, assets, quotes({ days: null }), '24h')).not.toBeNull()
    expect(rangeChangeOf(1, assets, quotes({ days: null }), '1w')).toBeNull()
    expect(rangeChangeOf(1, assets, quotes({ pct: null }), '1m')).not.toBeNull()
  })

  it('draws the ridge over the last 24 hourly points and now for 24h, the 7 daily and now for 1W, the 30 and now for 1M', () => {
    const q = quotes()
    const assets = [eth('2'), usdc('100')]
    const week = rangeRidgeOf(1, assets, q, '1w')!
    expect(week).toHaveLength(7 + 1)
    expect(week[0]).toBeCloseTo(2 * 1930 + 100, 9)
    expect(week[6]).toBeCloseTo(2 * 1990 + 100, 9)
    expect(week[7]).toBeCloseTo(2 * 2000 + 99.99, 9)
    // the month's last 8 points
    expect(week).toEqual(ridgeOf(1, assets, q)!.slice(DAYS - 7))
    expect(rangeRidgeOf(1, assets, q, '1m')).toEqual(ridgeOf(1, assets, q))
    expect(rangeRidgeOf(1, assets, q, '1m')).toHaveLength(DAYS + 1)
    // 24h: the hourly prices, ETH from 1977 an hour before 24 hours ago to 2000 an hour ago, then now
    const day = rangeRidgeOf(1, assets, q, '24h')!
    expect(day).toEqual(hourRidgeOf(1, assets, q))
    expect(day).toHaveLength(HOURS + 1)
    expect(day[0]).toBeCloseTo(2 * 1977 + 100, 9)
    expect(day[HOURS - 1]).toBeCloseTo(2 * 2000 + 100, 9)
    expect(day[HOURS]).toBeCloseTo(2 * 2000 + 99.99, 9)
    expect(ridgeShape(day)).toHaveLength(25)
    expect(ridgeShape(week)).toHaveLength(8)
    // each from its own points: no hours, no 24h ridge; no days, no 1W or 1M ridge
    expect(rangeRidgeOf(1, assets, quotes({ days: null }), '1w')).toBeNull()
    expect(rangeRidgeOf(1, assets, quotes({ days: null }), '24h')).not.toBeNull()
    expect(rangeRidgeOf(1, assets, quotes({ hours: null }), '24h')).toBeNull()
    expect(rangeRidgeOf(1, assets, quotes({ hours: null }), '1m')).not.toBeNull()
    // an hour missing for a token it holds: flat; for one it doesn't hold: drawn
    const gap = { ...DATA.hours, 'coingecko:ethereum': DATA.hours['coingecko:ethereum'].slice(1) }
    expect(hourRidgeOf(1, [eth('2')], quotes({ hours: gap }))).toBeNull()
    expect(hourRidgeOf(1, [usdc('100')], quotes({ hours: gap }))).not.toBeNull()
    expect(hourRidgeOf(1, [eth('0'), other('5')], q)).toBeNull()
  })

  it('keeps the range per browser: 24h until one is chosen, and 24h for a value it doesn’t know', async () => {
    const { db } = await freshDb()
    expect(await rangeSetting(db)).toBe('24h')
    await putRange(db, '1w')
    expect(await rangeSetting(db)).toBe('1w')
    expect(await setting(db, RANGE_KEY)).toBe('1w')
    await putRange(db, '1m')
    expect(await rangeSetting(db)).toBe('1m')
    await putSetting(db, RANGE_KEY, '1y')
    expect(await rangeSetting(db)).toBe('24h')
    // nothing asked for it
    const net = stubNetwork()
    await rangeSetting(db)
    expect(net.asked).toEqual([])
  })

  it('the range’s button steps through the ranges in order, round from 1M to 24h', () => {
    expect(RANGES.map(nextRange)).toEqual(['1w', '1m', '24h'])
    let r: Range = RANGES[0]
    const seen = []
    for (let i = 0; i < 6; i++) seen.push((r = nextRange(r)))
    expect(seen).toEqual(['1w', '1m', '24h', '1w', '1m', '24h'])
  })
})

describe('a token’s own price (its page, #170)', () => {
  it('one whole token: its price now, its change and its line over each range, from the same answers', () => {
    const q = quotes()
    expect(usdOf(1, oneOf(null), q)).toBe(2000)
    expect(usdOf(1, oneOf(USDC_1), q)).toBe(0.9999)
    expect(usdOf(1, oneOf(OTHER), q)).toBeNull()
    // 24h: the price's 24-hour change; a stablecoin's shows as none, as on Home's rows
    expect(rangeChangeOf(1, [oneOf(null)], q, '24h')).toBeCloseTo(1.2345, 9)
    expect(rangeChangeOf(1, [oneOf(USDC_1)], q, '24h')).toBe(0)
    // 1W and 1M: today's price against the first day's, 00:00 UTC 7 or 30 days ago
    expect(rangeChangeOf(1, [oneOf(null)], q, '1w')).toBeCloseTo(((2000 - 1930) / 1930) * 100, 9)
    expect(rangeChangeOf(1, [oneOf(null)], q, '1m')).toBeCloseTo(((2000 - 1700) / 1700) * 100, 9)
    expect(rangeChangeOf(1, [oneOf(OTHER)], q, '1m')).toBeNull()
    // the line: the hourly prices then now, the daily then now
    expect(rangeRidgeOf(1, [oneOf(null)], q, '24h')).toEqual([...ramp(1977, 1, HOURS), 2000])
    expect(rangeRidgeOf(1, [oneOf(null)], q, '1w')).toEqual([...ramp(1700, 10).slice(DAYS - 7), 2000])
    expect(rangeRidgeOf(1, [oneOf(null)], q, '1m')).toEqual([...ramp(1700, 10), 2000])
    expect(rangeRidgeOf(1, [oneOf(OTHER)], q, '1m')).toBeNull()
    expect(rangeRidgeOf(1, [oneOf(null)], quotes({ hours: null }), '24h')).toBeNull()
  })

})

describe('a point on a token’s line, read by hover, drag or the arrow keys (its page, 47; Q142)', () => {
  it('the point nearest a pointer, the points evenly across the line; past either end, that end’s', () => {
    // 1W: 7 days and now, 8 points a seventh of the line apart
    expect(nearestPoint(0, 8)).toBe(0)
    expect(nearestPoint(3 / 7 + 0.07, 8)).toBe(3)
    expect(nearestPoint(3 / 7 + 0.075, 8)).toBe(4)
    expect(nearestPoint(0.5, 8)).toBe(4)
    expect(nearestPoint(1, 8)).toBe(7)
    expect(nearestPoint(-0.2, 8)).toBe(0)
    expect(nearestPoint(1.3, 8)).toBe(7)
    // 24h: 24 hours and now
    expect(nearestPoint(0.5, HOURS + 1)).toBe(12)
    expect(nearestPoint(0.98, HOURS + 1)).toBe(HOURS)
  })

  it('each point’s time, as the prices are asked: 24h’s hours, the week’s and the month’s days at 00:00 UTC; the last point now', () => {
    // NOW is 13 Dec, 11:56 UTC
    expect(pointTime('24h', 0, NOW)).toBe(hoursStart(NOW) * 1000)
    expect(pointTime('24h', 0, NOW)).toBe(Date.UTC(2026, 11, 12, 11))
    expect(pointTime('24h', HOURS - 1, NOW)).toBe(Date.UTC(2026, 11, 13, 10))
    expect(pointTime('1w', 0, NOW)).toBe(Date.UTC(2026, 11, 6))
    expect(pointTime('1w', 6, NOW)).toBe(Date.UTC(2026, 11, 12))
    expect(pointTime('1m', 0, NOW)).toBe(historyStart(NOW) * 1000)
    expect(pointTime('1m', DAYS - 1, NOW)).toBe(Date.UTC(2026, 11, 12))
    // the same points the line draws: 1W's first is the 24th of the month's 30 days
    expect(rangeRidgeOf(1, [oneOf(null)], quotes(), '1w')![0]).toBe(DATA.days['coingecko:ethereum'][(pointTime('1w', 0, NOW) / 1000 - historyStart(NOW)) / 86_400])
  })

  it('a point’s time in words, in the browser’s locale: “3 Dec, 14:00” over 24 hours, “3 Dec” over a week or a month', () => {
    const at = Date.UTC(2026, 11, 3, 14)
    expect(pointTimeText(at, '24h', 'en-GB', 'UTC')).toBe('3 Dec, 14:00')
    expect(pointTimeText(at, '24h', 'en-US', 'UTC')).toBe('Dec 3, 2:00 PM')
    // the hour in the browser's time zone
    expect(pointTimeText(at, '24h', 'en-GB', 'Europe/Berlin')).toBe('3 Dec, 15:00')
    // a day's price is of its 00:00 UTC: that day, wherever the browser is
    expect(pointTimeText(Date.UTC(2026, 11, 3), '1w', 'en-GB')).toBe('3 Dec')
    expect(pointTimeText(Date.UTC(2026, 11, 3), '1m', 'en-US')).toBe('Dec 3')
  })

  it('a point’s price with its band’s decimals, and its change from the range’s start; a stablecoin’s none, as over the range', () => {
    const line = rangeRidgeOf(1, [oneOf(null)], quotes(), '1w')!
    expect(line).toEqual([1930, 1940, 1950, 1960, 1970, 1980, 1990, 2000])
    expect(pointUsdText(line[3], line)).toBe('1,960.00')
    expect(pointChange(line, 3, 'coingecko:ethereum')).toBeCloseTo((30 / 1930) * 100, 9)
    expect(pointChange(line, 0, 'coingecko:ethereum')).toBe(0)
    const week = [1.0001, 0.9999, 0.9997, 0.9999, 1.0001, 0.9998, 0.9997, 0.9999]
    expect(pointUsdText(week[2], week)).toBe('0.9997')
    expect(pointUsdText(week[0], week)).toBe('1.0001')
    expect(pointChange(week, 2, 'coingecko:usd-coin')).toBe(0)
  })
})

describe('a fee in dollars', () => {
  it('prices the chain’s ETH from the prices alone, kept as Home’s are; nothing on a test network or with the service off', async () => {
    const { db } = await freshDb()
    const llama = new PriceStandIn(DATA)
    stubNetwork(llama)
    expect(await nativeUsdFor(db, 1, NOW)).toBe(2000)
    expect(await nativeUsdFor(db, 42161, NOW)).toBe(2000)
    // the same fixed list, the prices only, and asked once while they are kept
    expect(llama.asked).toEqual([currentUrl()])
    await quotesFor(db, 1, NOW + 60_000)
    expect(llama.asked).toEqual([currentUrl(), changeUrl(), historyUrl(NOW), hoursUrl(NOW)])
    // a test network: nothing asked
    const net = stubNetwork()
    expect(await nativeUsdFor(db, 11155111, NOW)).toBeNull()
    await setServiceOn(db, PRICE_SERVICE_ID, false)
    expect(await nativeUsdFor(db, 1, NOW)).toBeNull()
    expect(net.asked).toEqual([])
  })

  it('is null where the price can’t be read, or the answer has no ETH', async () => {
    const { db } = await freshDb()
    stubNetwork({ handles: () => true, handle: async () => new Response('busy', { status: 429 }) })
    expect(await nativeUsdFor(db, 1, NOW)).toBeNull()
    const { db: db2 } = await freshDb()
    stubNetwork(new PriceStandIn({ usd: { 'coingecko:usd-coin': 1 } }))
    expect(await nativeUsdFor(db2, 1, NOW)).toBeNull()
  })

  it('writes the fee rounded up to the cent, as the fee is at most its amount', () => {
    expect(feeUsdText(parseEther('0.00022'), 1445.6)).toBe('0.32')
    expect(feeUsdText(parseEther('0.0001'), 2000)).toBe('0.20')
    expect(feeUsdText(1n, 2000)).toBe('0.01')
    expect(feeUsdText(0n, 2000)).toBe('0.00')
    expect(feeUsdText(parseEther('1.5'), 2000)).toBe('3,000.00')
  })
})
