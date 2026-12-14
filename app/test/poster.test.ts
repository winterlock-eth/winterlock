// The poster figure's size (ui.tsx, posterFigureClass), the one rule the home's balance and a
// signing screen's single amount share: the poster size up to six characters of the amount as
// written, its unit not counted, and the long size past them.

import { describe, expect, it } from 'vitest'
import { outUnits, roundUnits } from '../src/lib/amounts'
import { posterUsdText } from '../src/lib/prices'
import { DollarFigure } from '../src/screens/safe-home'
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
