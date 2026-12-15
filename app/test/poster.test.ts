// The poster figure's size on a signing screen (ui.tsx, posterFigureClass): the poster size up to
// six characters of the amount as written, its unit not counted, and the long size past them. Home's
// balance and a token's page measure their line instead (lib/poster-figure.ts,
// test/poster-figure.test.ts); their figures' words are tested here.

import { describe, expect, it } from 'vitest'
import { LEAST_SHOWN, POSTER_LEAST, outUnits, posterUnits, roundUnits, rowUnits } from '../src/lib/amounts'
import { posterUsdText } from '../src/lib/prices'
import { DollarFigure, PosterFigure } from '../src/screens/safe-home'
import { ExactAmount, PosterAmount, RowAmount, TokenList, TxDetails, posterOf } from '../src/screens/safe-shared'
import { POSTER_CHARS, posterFigureClass } from '../src/ui'

const LONG = 'poster__figure poster__figure--long'

describe('the poster figure', () => {
  it(`takes the poster size up to ${POSTER_CHARS} characters and the long size past them`, () => {
    expect(posterFigureClass('0.3')).toBe('poster__figure')
    expect(posterFigureClass('12.345')).toBe('poster__figure')
    expect(posterFigureClass('1,234.5')).toBe(LONG)
    expect(posterFigureClass('0.123456')).toBe(LONG)
  })

  it('counts the amount as the screens write it, its group commas and point too', () => {
    expect(posterFigureClass(roundUnits(1_234_500_000_000_000_000_000n, 18, 'down'))).toBe(LONG)
    expect(posterFigureClass(outUnits(50_000_000_000_000_000n, 18))).toBe('poster__figure')
    expect(posterFigureClass(outUnits(1n, 18))).toBe(LONG)
  })
})

// Home's balance in dollars (#182): from $1,000,000 up the poster drops the cents, so the figure
// keeps to one line in the 288 px the 320 px side panel leaves it at the long size, 48 px:
// "$1,234,567.89" is 290.4 px, "$1,234,567" 225.1, "$12,345,678" 252.9, "$123,456,789" 280.6
// (Bricolage Grotesque, shaped, the sign at half size).
describe('the balance in dollars on the poster', () => {
  type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
  const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'props' in n
  const kids = (n: unknown): unknown[] => (Array.isArray(n) ? n : isNode(n) ? [n.props.children].flat() : [])
  const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(text).join(''))
  const find = (n: unknown, c: string): Node[] => [...(isNode(n) && String(n.props.class ?? '') === c ? [n] : []), ...kids(n).flatMap((x) => find(x, c))]
  const hidden = (n: unknown) => isNode(n) && n.props['aria-hidden'] === 'true'
  /** what a sighted person reads, and what a screen reader reads */
  const seen = (n: unknown): string => (isNode(n) && n.props.class === 'sr-only' ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(seen).join(''))
  const heard = (n: unknown): string => (hidden(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(heard).join(''))
  const figure = (usd: number) => DollarFigure({ usd, left: [] }) as unknown as Node

  it('keeps the cents under $1,000,000 and drops them from it up, cut off, never rounded up', () => {
    expect(posterUsdText(999_999.99)).toBe('999,999.99')
    expect(posterUsdText(1_234_567.89)).toBe('1,234,567')
    expect(posterUsdText(12_345_678.9)).toBe('12,345,678')
    expect(posterUsdText(123_456_789)).toBe('123,456,789')
    // what rounds to $1,000,000.00 at the cent is past the line too
    expect(posterUsdText(999_999.995)).toBe('1,000,000')
    expect(posterUsdText(0)).toBe('0.00')
  })

  it('takes the long size for each of them', () => {
    for (const usd of [999_999.99, 1_234_567.89, 12_345_678.9, 123_456_789]) expect(posterFigureClass(posterUsdText(usd))).toBe(LONG)
  })

  it('shows the figure without cents and keeps the exact one in its title and for a screen reader', () => {
    const big = figure(1_234_567.89)
    expect(seen(big)).toBe('$1,234,567')
    expect(heard(big)).toBe('$1,234,567.89')
    expect(find(big, 'poster__decimals')).toEqual([])
    expect(big.props.class).toBe(LONG)
    expect(big.props.title).toBe('$1,234,567.89')
    expect(big.props['data-usd']).toBe('1234567.89')
    expect(seen(figure(123_456_789))).toBe('$123,456,789')
    expect(heard(figure(123_456_789))).toBe('$123,456,789.00')
    expect(figure(123_456_789).props.title).toBe('$123,456,789.00')
  })

  it('under $1,000,000 mutes the cents and has no title', () => {
    const f = figure(999_999.99)
    expect(text(f)).toBe('$999,999.99')
    expect(find(f, 'poster__decimals').map(text)).toEqual(['.99'])
    expect(f.props.title).toBeUndefined()
  })
})

// An amount held on the poster, Home's balance in ETH and a token's page (#199): every leading zero
// kept broke the figure at any width, "0.000000000001" 370 px and 1 wei 537 px at the long size,
// 48 px. Below 0.00001 it shows "< 0.00001", with its unit on one line in the 288 px the 320 px side
// panel leaves: ETH 263.7 px, USDC 283.7, WETH 287.2 ("< 0.000001" with ETH would be 291.5); and at
// most six decimals, so an amount under 1 is never more than "0.000012", 204 px. Widths at 320 and
// 360 px (288 and 328 of room; Bricolage Grotesque 700, shaped, the unit at half size): "0.00042
// ETH" 231.1, "1,234.56 USDC" 258.9, "12,345,678 DAI" 286.4, on one line at both; "1,234,567,890
// SHIB" is 366 px with its unit at the long size, so it takes the longer one, 24 px, 214.4 px (15
// Dec; lib/poster-figure.ts, test/poster-figure.test.ts).
describe('an amount held on the poster', () => {
  const NB = '\u00a0'
  const DUST = `<${NB}0.00001`
  const E18 = 10n ** 18n

  it('shows an amount below 0.00001 as "< 0.00001", never its leading zeros', () => {
    expect(posterUnits(1_000_000n, 18)).toBe(DUST)
    expect(posterUnits(1n, 18)).toBe(DUST)
    expect(posterUnits(10n ** 13n - 1n, 18)).toBe(DUST)
    expect(posterUnits(10n ** 13n, 18)).toBe('0.00001')
    expect(posterUnits(1n, 6)).toBe(DUST)
    expect(posterUnits(0n, 18)).toBe('0')
    // a token with five decimals or fewer has nothing below 0.00001
    expect(posterUnits(1n, 5)).toBe('0.00001')
    expect(posterUnits(1n, 2)).toBe('0.01')
    expect(posterFigureClass(DUST)).toBe(LONG)
  })

  it('keeps six significant digits, rounded down, and at most six decimals', () => {
    expect(posterUnits(420_000_000_000_000n, 18)).toBe('0.00042')
    expect(posterUnits(123_456_789_000_000_000n, 18)).toBe('0.123456')
    expect(posterUnits(12_345_678_900_000_000n, 18)).toBe('0.012345')
    expect(posterUnits(12_345_600_000_000n, 18)).toBe('0.000012')
    expect(posterUnits(1_234_567_800n, 6)).toBe('1,234.56')
    expect(posterUnits(2n * E18 + E18 / 2n, 18)).toBe('2.5')
  })

  it('keeps every digit of the whole part, with no decimals from 100,000 up', () => {
    expect(posterUnits(123_456_700_000_000_000_000_000n, 18)).toBe('123,456')
    expect(posterUnits(12_345_678_900_000_000_000_000_000n, 18)).toBe('12,345,678')
    expect(posterUnits(1_234_567_890n * E18, 18)).toBe('1,234,567,890')
  })

  type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
  const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'props' in n
  const kids = (n: unknown): unknown[] => (Array.isArray(n) ? n : isNode(n) ? [n.props.children].flat() : [])
  const hidden = (n: unknown) => isNode(n) && n.props['aria-hidden'] === 'true'
  const sr = (n: unknown) => isNode(n) && n.props.class === 'sr-only'
  /** what a sighted person reads, and what a screen reader reads */
  const seen = (n: unknown): string => (sr(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(seen).join(''))
  const heard = (n: unknown): string => (hidden(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(heard).join(''))
  const figure = (value: bigint, decimals: number, unit: string) => PosterFigure({ value, decimals, unit, testid: 'f' }) as unknown as Node

  it('shows dust as "< 0.00001" with its unit, the exact amount in its title and for a screen reader', () => {
    const wei = figure(1n, 18, 'ETH')
    expect(seen(wei)).toBe(`${DUST} ETH`)
    expect(heard(wei)).toBe('0.000000000000000001 ETH')
    expect(wei.props.title).toBe('0.000000000000000001 ETH')
    expect(wei.props['data-value']).toBe('1')
    expect(wei.props.class).toBe(LONG)
    const tiny = figure(1_000_000n, 18, 'ETH')
    expect(seen(tiny)).toBe(`${DUST} ETH`)
    expect(heard(tiny)).toBe('0.000000000001 ETH')
    expect(tiny.props.title).toBe('0.000000000001 ETH')
  })

  it('shows any other amount as written, the exact amount in its title and, where it rounds, for a screen reader', () => {
    for (const [value, decimals, unit, shown, title, cls] of [
      [420_000_000_000_000n, 18, 'ETH', '0.00042 ETH', '0.00042 ETH', LONG],
      [1_234_567_800n, 6, 'USDC', '1,234.56 USDC', '1,234.5678 USDC', LONG],
      [1_234_567_890n * E18, 18, 'SHIB', '1,234,567,890 SHIB', '1,234,567,890 SHIB', 'poster__figure poster__figure--longer'],
      [12_345_678_900_000_000_000_000_000n, 18, 'DAI', '12,345,678 DAI', '12,345,678.9 DAI', LONG],
      [2n * E18 + E18 / 2n, 18, 'ETH', '2.5 ETH', '2.5 ETH', 'poster__figure'],
    ] as const) {
      const f = figure(value, decimals, unit)
      expect(seen(f)).toBe(shown)
      expect(heard(f)).toBe(title)
      expect(f.props.title).toBe(title)
      expect(f.props.class).toBe(cls)
    }
  })
})

// A signing screen's single amount (#202): Send's review, a transaction's screen and a site's
// request put it on the poster at the long size, 48 px, in the 288 px the 320 px side panel leaves
// and the 328 px of 360 px. Before, "less than 0.000001" was 406.3 px without its unit, and Send's
// review showed the typed amount whole: 1 wei 536.9, "0.000000123" and "0.123456789" 287.2 (their
// unit under them at both widths), "1,234.567891" 295.1 (broken at 320). With the posters' rule,
// rounded up as what leaves is (Bricolage Grotesque 700, shaped, the unit at half size): 1 wei and
// 0.000000123 ETH "< 0.00001 ETH" 263.7, "0.123457 ETH" 258.8, "1,234.57 USDC" 258.9, each on one
// line with its unit at both widths; six decimals with WETH, the widest, 282.3. The exact amount: a
// screen reader reads it in the figure's place, and Details lists it, every digit.
describe("a signing screen's poster amount", () => {
  const NB = '\u00a0'
  const DUST = `<${NB}0.00001`
  const E18 = 10n ** 18n
  type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
  const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'props' in n
  const kids = (n: unknown): unknown[] => (Array.isArray(n) ? n : isNode(n) ? [n.props.children].flat() : [])
  const hidden = (n: unknown) => isNode(n) && n.props['aria-hidden'] === 'true'
  const sr = (n: unknown) => isNode(n) && n.props.class === 'sr-only'
  const seen = (n: unknown): string => (sr(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(seen).join(''))
  const heard = (n: unknown): string => (hidden(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(heard).join(''))
  const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(text).join(''))
  const figure = (value: bigint, decimals: number, unit: string) => PosterAmount({ value, decimals, unit }) as unknown as Node

  it('writes the amount by the posters\' rule, rounded up: six significant digits, at most six decimals', () => {
    expect(posterUnits(1n, 18, 'up')).toBe(DUST)
    expect(posterUnits(123_000_000_000n, 18, 'up')).toBe(DUST)
    expect(posterUnits(10n ** 13n - 1n, 18, 'up')).toBe(DUST)
    expect(posterUnits(10n ** 13n, 18, 'up')).toBe('0.00001')
    expect(posterUnits(10n ** 13n + 1n, 18, 'up')).toBe('0.000011')
    expect(posterUnits(123_456_789_000_000_000n, 18, 'up')).toBe('0.123457')
    expect(posterUnits(1_234_567_891n, 6, 'up')).toBe('1,234.57')
    expect(posterUnits(999_999_999_999_999_999n, 18, 'up')).toBe('1')
    expect(posterUnits(5n * E18 / 100n, 18, 'up')).toBe('0.05')
    expect(posterUnits(0n, 18, 'up')).toBe('0')
    // a held amount, as before: down
    expect(posterUnits(123_456_789_000_000_000n, 18)).toBe('0.123456')
  })

  it('shows dust and long decimals short, the exact amount in its title and for a screen reader', () => {
    for (const [value, decimals, unit, shown, exact, cls] of [
      [1n, 18, 'ETH', `${DUST} ETH`, '0.000000000000000001 ETH', LONG],
      [123_000_000_000n, 18, 'ETH', `${DUST} ETH`, '0.000000123 ETH', LONG],
      [123_456_789_000_000_000n, 18, 'ETH', '0.123457 ETH', '0.123456789 ETH', LONG],
      [1_234_567_891n, 6, 'USDC', '1,234.57 USDC', '1,234.567891 USDC', LONG],
    ] as const) {
      const f = figure(value, decimals, unit)
      expect(seen(f)).toBe(shown)
      expect(heard(f)).toBe(exact)
      expect(f.props.title).toBe(exact)
      expect(f.props['data-value']).toBe(value.toString())
      expect(f.props.class).toBe(cls)
    }
  })

  it('shows an amount it doesn\'t round as one text for both', () => {
    for (const [value, decimals, unit, shown, cls] of [
      [5n * E18 / 100n, 18, 'ETH', '0.05 ETH', 'poster__figure'],
      [4_000_000n, 6, 'USDC', '4 USDC', 'poster__figure'],
      [1_234_560_000n, 6, 'USDC', '1,234.56 USDC', LONG],
    ] as const) {
      const f = figure(value, decimals, unit)
      expect(seen(f)).toBe(shown)
      expect(heard(f)).toBe(shown)
      expect(text(f)).toBe(shown)
      expect(f.props.class).toBe(cls)
    }
  })

  it('keeps one floor for each kind of place: "< 0.00001" on a poster, 0.000001 in a line and a row', () => {
    expect(POSTER_LEAST).toBe('0.00001')
    expect(LEAST_SHOWN).toBe('0.000001')
    // 0.000003 ETH, a fee on a cheap network: a line and a row keep its figure, a poster can't
    expect(outUnits(3n * 10n ** 12n, 18)).toBe('0.000003')
    expect(rowUnits(3n * 10n ** 12n, 18)).toBe('0.000003')
    expect(posterUnits(3n * 10n ** 12n, 18, 'up')).toBe(DUST)
    expect(posterUnits(3n * 10n ** 12n, 18)).toBe(DUST)
    // below 0.000001: words in a line of text, the sign on a figure of its own
    expect(outUnits(1n, 18)).toBe(`less than ${LEAST_SHOWN}`)
    expect(rowUnits(1n, 18)).toBe(`<${NB}${LEAST_SHOWN}`)
    expect(posterUnits(1n, 18, 'up')).toBe(`<${NB}${POSTER_LEAST}`)
  })

  it('lists the exact amount under Details, every digit in the mono face, its unit after it', () => {
    const row = ExactAmount({ value: 1n, decimals: 18, unit: 'ETH' }) as unknown as Node
    const [dt, dd] = kids(row) as Node[]
    expect(text(dt)).toBe('Exact amount')
    expect(dd.props['data-testid']).toBe('tx-exact-amount')
    expect(dd.props['data-value']).toBe('1')
    expect(text(dd)).toBe('0.000000000000000001 ETH')
    const code = kids(dd).find((k) => isNode(k) && k.type === 'code') as Node
    expect(text(code)).toBe('0.000000000000000001')
    expect(text(ExactAmount({ value: 1_234_567_891n, decimals: 6, unit: 'USDC' }))).toBe('Exact amount1,234.567891 USDC')
  })

  it("puts the row under the nonce in a review's Details, and nothing where there is no poster amount", () => {
    const find = (n: unknown): Node[] => [...(isNode(n) && n.type === ExactAmount ? [n] : []), ...kids(n).flatMap(find)]
    const amount = { value: 123_456_789_000_000_000n, decimals: 18, unit: 'ETH' }
    const rows = find(TxDetails({ nonce: 3n, amount }))
    expect(rows.map((r) => r.props)).toEqual([amount])
    expect(find(TxDetails({ nonce: 3n }))).toEqual([])
    expect(find(TxDetails({ nonce: 3n, amount: null }))).toEqual([])
  })

  it('takes the amount a signing summary puts on its poster: ETH, or a token it can name', () => {
    const to = '0x000000000000000000000000000000000000dEaD'
    const token = '0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48'
    const tokens = { [token.toLowerCase()]: { symbol: 'USDC', decimals: 6 } }
    expect(posterOf({ kind: 'eth', to, value: 1n }, tokens)).toEqual({ value: 1n, decimals: 18, unit: 'ETH' })
    expect(posterOf({ kind: 'erc20', token, to, amount: 1_234_567_891n }, tokens)).toEqual({ value: 1_234_567_891n, decimals: 6, unit: 'USDC' })
    expect(posterOf({ kind: 'erc20', token, to, amount: 1n }, {})).toBeNull()
    expect(posterOf({ kind: 'cancel' }, tokens)).toBeNull()
  })
})

// Home's token rows (#202): the amount in DM Mono at 14 px, on one line beside the token's symbol,
// which a 320 px side panel leaves 192 px with it. 1 wei was "0.000000000000000001 ETH", 201.6 px,
// under the poster's "< 0.00001 ETH". The line's floor in the poster's form, rounded down, at most
// six decimals: "< 0.000001 ETH" 117.6 (with WETH 126.0), "0.123456 WETH" 109.2.
describe("a token's row on Home", () => {
  const NB = '\u00a0'
  const ROW_DUST = `<${NB}0.000001`
  const E18 = 10n ** 18n
  type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
  const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'props' in n
  const expand = (n: unknown): unknown => {
    if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
    if (!isNode(n)) return n
    if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
    return { ...n, props: { ...n.props, children: expand(n.props.children) } }
  }
  const kids = (n: unknown): unknown[] => (Array.isArray(n) ? n : isNode(n) ? [n.props.children].flat().filter((c) => c != null && c !== false) : [])
  const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...kids(n).flatMap((x) => find(x, f))]
  const hidden = (n: unknown) => isNode(n) && n.props['aria-hidden'] === 'true'
  const sr = (n: unknown) => isNode(n) && n.props.class === 'sr-only'
  const seen = (n: unknown): string => (sr(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(seen).join(''))
  const heard = (n: unknown): string => (hidden(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(heard).join(''))
  const SAFE = '0x7b71987E5462951527235a1567f6fc6cf32A37cC'
  const WETH = '0xfFf9976782d46CC05630D1f6eBAb18b2324d6B14'

  it('writes an amount held rounded down, at most six decimals, and below 0.000001 "< 0.000001"', () => {
    expect(rowUnits(1n, 18)).toBe(ROW_DUST)
    expect(rowUnits(10n ** 12n - 1n, 18)).toBe(ROW_DUST)
    expect(rowUnits(10n ** 12n, 18)).toBe('0.000001')
    expect(rowUnits(1_234_560_000_000n, 18)).toBe('0.000001')
    expect(rowUnits(123_456_789_000_000_000n, 18)).toBe('0.123456')
    expect(rowUnits(1_234_567_800n, 6)).toBe('1,234.56')
    expect(rowUnits(1n, 6)).toBe('0.000001')
    expect(rowUnits(1000n, 0)).toBe('1,000')
    expect(rowUnits(0n, 18)).toBe('0')
  })

  it('shows dust as "< 0.000001" with its unit, the exact amount in its title and for a screen reader', () => {
    const tree = expand(TokenList({ chain: 11155111, safe: SAFE, eth: 1n, usdc: null, usdcToken: null, held: [{ token: WETH, symbol: 'WETH', decimals: 18, balance: 1_000_000n }], read: true }))
    const [eth] = find(tree, (n) => n.props['data-testid'] === 'held-eth')
    expect(seen(eth)).toBe(`${ROW_DUST} ETH`)
    expect(heard(eth)).toBe('0.000000000000000001 ETH')
    expect(eth.props.title).toBe('0.000000000000000001 ETH')
    expect(eth.props['data-value']).toBe('1')
    const [weth] = find(tree, (n) => n.props.class === 'token-row__amount').slice(1)
    expect(seen(weth)).toBe(`${ROW_DUST} WETH`)
    expect(heard(weth)).toBe('0.000000000001 WETH')
    expect(find(weth, (n) => typeof n.props.title === 'string')[0].props.title).toBe(`0.000000000001 WETH, the token at ${WETH}`)
  })

  it('shows any other amount as one text for both, the exact amount in its title', () => {
    for (const [value, decimals, unit, shown, title] of [
      [123_456_789_000_000_000n, 18, 'ETH', '0.123456 ETH', '0.123456789 ETH'],
      [2n * E18 + E18 / 2n, 18, 'ETH', '2.5 ETH', '2.5 ETH'],
      [1_234_567_800n, 6, 'USDC', '1,234.56 USDC', '1,234.5678 USDC'],
      [0n, 6, 'USDC', '0 USDC', '0 USDC'],
    ] as const) {
      const a = expand(RowAmount({ value, decimals, unit })) as Node
      expect(seen(a)).toBe(shown)
      expect(heard(a)).toBe(shown)
      expect(a.props.title).toBe(title)
    }
  })
})
