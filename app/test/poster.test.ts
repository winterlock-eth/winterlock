// The poster figure's size (ui.tsx, posterFigureClass), the one rule the home's balance and a
// signing screen's single amount share: the poster size up to six characters of the amount as
// written, its unit not counted, and the long size past them.

import { describe, expect, it } from 'vitest'
import { outUnits, posterUnits, roundUnits } from '../src/lib/amounts'
import { posterUsdText } from '../src/lib/prices'
import { DollarFigure, PosterFigure } from '../src/screens/safe-home'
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

  it('shows the figure without cents and keeps the exact one in its title', () => {
    const big = figure(1_234_567.89)
    expect(text(big)).toBe('$1,234,567')
    expect(find(big, 'poster__decimals')).toEqual([])
    expect(big.props.class).toBe(LONG)
    expect(big.props.title).toBe('$1,234,567.89')
    expect(big.props['data-usd']).toBe('1234567.89')
    expect(text(figure(123_456_789))).toBe('$123,456,789')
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
// SHIB" is 301.1 without its unit, past 288, and fits at 360 with its unit under it.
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

  it('shows any other amount as before: one text for both, the exact amount in its title', () => {
    for (const [value, decimals, unit, shown, title, cls] of [
      [420_000_000_000_000n, 18, 'ETH', '0.00042 ETH', '0.00042 ETH', LONG],
      [1_234_567_800n, 6, 'USDC', '1,234.56 USDC', '1,234.5678 USDC', LONG],
      [1_234_567_890n * E18, 18, 'SHIB', '1,234,567,890 SHIB', '1,234,567,890 SHIB', LONG],
      [12_345_678_900_000_000_000_000_000n, 18, 'DAI', '12,345,678 DAI', '12,345,678.9 DAI', LONG],
      [2n * E18 + E18 / 2n, 18, 'ETH', '2.5 ETH', '2.5 ETH', 'poster__figure'],
    ] as const) {
      const f = figure(value, decimals, unit)
      expect(seen(f)).toBe(shown)
      expect(heard(f)).toBe(shown)
      expect(f.props.title).toBe(title)
      expect(f.props.class).toBe(cls)
    }
  })
})
