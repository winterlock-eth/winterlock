// The poster's figures on one line (lib/poster-figure.ts; design/components.css, 30 and 35): Home's
// balance, a token's page and a signing screen's single amount step down twice, 72, 48 and 24 px, as Send's amount does, the step reckoned
// from the fonts' advances; past the smallest size's room an amount of a billion or more takes
// compact notation, and a symbol too long for what is left is cut. Each size is read through the
// design copy's cascade, so a rule later in the file can't undo a step.

import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { posterUnits } from '../src/lib/amounts'
import { COMPACT_FROM, POSTER_ROOM, amountFigure, posterWidth, usdFigure } from '../src/lib/poster-figure'
import { usdText } from '../src/lib/prices'
import { STEPS } from '../src/lib/send-amount'
import { DollarFigure, PosterFigure } from '../src/screens/safe-home'
import { PosterAmount } from '../src/screens/safe-shared'

const CSS = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8').replace(/\/\*[\s\S]*?\*\//g, '')
const TOKENS = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8').replace(/\/\*[\s\S]*?\*\//g, '')

/** The design copy's rules at its top level, their selectors and declarations; at-rules left out. */
function topRules(css: string): { selector: string; body: string }[] {
  const rules: { selector: string; body: string }[] = []
  let depth = 0
  let from = 0
  let open = 0
  for (let i = 0; i < css.length; i++) {
    if (css[i] === '{') {
      if (depth++ === 0) open = i
    } else if (css[i] === '}') {
      if (--depth === 0) {
        const selector = css.slice(from, open).trim()
        if (!selector.startsWith('@')) rules.push({ selector, body: css.slice(open + 1, i) })
        from = i + 1
      }
    } else if (css[i] === ';' && depth === 0) from = i + 1
  }
  return rules
}
const RULES = topRules(CSS)

/** A length in px, its tokens resolved through tokens.css, `em` against `em`. */
function px(value: string, em: number): number {
  let v = value.trim()
  for (let i = 0; i < 10 && v.includes('var('); i++) v = v.replace(/var\((--[\w-]+)\)/g, (_, name: string) => new RegExp(`${name}:\\s*([^;]+);`).exec(TOKENS)![1].trim())
  const expr = v.replace(/^calc\((.*)\)$/, '$1').replace(/([\d.]+)rem/g, (_, n) => String(Number(n) * 16)).replace(/([\d.]+)em/g, (_, n) => String(Number(n) * em)).replace(/([\d.]+)px/g, '$1')
  if (!/^[\d.\s/*+-]+$/.test(expr)) throw new Error(`can't size ${value}`)
  return Number(Function(`return (${expr})`)())
}

/** The font size the design copy gives an element of the classes `own` in a parent of the classes
 * `parent`: of the rules whose selector is classes alone or a parent's and a child's, the one of
 * most classes, the last of as many. */
function fontSize(own: string[], parent: string[] = [], em = 16): number {
  const has = (on: string[], compound: string) => compound.split('.').filter(Boolean).every((c) => on.includes(c))
  let best: { weight: number; value: string } | null = null
  for (const r of RULES) {
    const value = /(?:^|;)\s*font-size:\s*([^;]+)/.exec(r.body)?.[1]
    if (!value) continue
    for (const sel of r.selector.split(',').map((x) => x.trim())) {
      const m = /^((?:\.[\w-]+)+)(?:\s*>\s*((?:\.[\w-]+)+))?$/.exec(sel)
      if (!m || !(m[2] ? has(parent, m[1]) && has(own, m[2]) : has(own, m[1]))) continue
      const weight = (sel.match(/\./g) ?? []).length
      if (!best || weight >= best.weight) best = { weight, value }
    }
  }
  if (!best) throw new Error(`no font size for ${own.join('.')}`)
  return px(best.value, em)
}

const stepOf = (cls: string) => STEPS.findIndex((s) => s.cls === cls)
/** The figure's size and its unit's, in px, as the design copy sets them on a poster. */
function sizes(cls: string): [number, number] {
  const own = cls.split(' ')
  const figure = fontSize(own, ['poster'])
  return [figure, fontSize(['poster__unit'], own, figure)]
}

/** 1, 12, 123 … 1,234,567,890,123: a digit more each time. */
const WALK = Array.from({ length: 13 }, (_, i) => BigInt('1234567890123'.slice(0, i + 1)))

describe('a figure on the poster', () => {
  it('reckons a line as the fonts shape it: within a pixel of Bricolage Grotesque Bold, the unit at half the figure', () => {
    // [step, figure, unit, shaped width in px]
    for (const [step, text, unit, shaped] of [
      [0, '0.42', 'ETH', 216.8],
      [0, '320', 'USDC', 231.8],
      [0, '1,500', 'FROST', 299.4],
      [1, '1,500', 'FROST', 204.2],
      [1, '12,345,678', 'DAI', 286.4],
      [1, '< 0.00001', 'WETH', 287.2],
      [1, '1,234,567,890', 'SHIB', 366.0],
      [2, '1,234,567,890', 'SHIB', 214.4],
      [2, '1,234,567,890,123', 'USDC', 270.9],
      [2, '1.23B', 'BABYDOGECOIN', 254.8],
    ] as const)
      expect(Math.abs(posterWidth(step, text, unit) - shaped), `${text} ${unit}`).toBeLessThan(2.5)
    // in dollars, the "$" before the figure at half its size
    expect(Math.abs(posterWidth(1, '123,456,789', '', true) - 280.6)).toBeLessThan(1)
    expect(Math.abs(posterWidth(1, '1,234,567,890', '', true) - 316.2)).toBeLessThan(1)
  })

  it('takes the sizes the design copy sets: 72, 48 and 24 px, the unit 36, 24 and 24, on one line', () => {
    expect(STEPS.map((s) => sizes(s.cls))).toEqual([
      [72, 36],
      [48, 24],
      [24, 24],
    ])
    const line = RULES.find((r) => r.selector.split(',').some((s) => s.trim() === '.poster > .poster__figure'))
    expect(line?.body).toMatch(/white-space:\s*nowrap/)
  })

  // Max, 15 Dec (Q65, Q68): a big figure steps down twice, as Send's amount, then compact notation
  // from a billion; it never wraps onto a second line.
  it('walks 1 to 1,234,567,890,123 at 320 px: one line, the sizes only stepping down', () => {
    for (const [unit, decimals] of [
      ['ETH', 18],
      ['USDC', 6],
      ['SHIB', 18],
      ['FROST', 18],
      ['tokens', 18],
      ['BABYDOGECOIN', 18],
      ['WWWWWWWWWWWWWWWW', 0],
      ['', 2],
    ] as const) {
      const seen: number[] = []
      for (const n of WALK) {
        const value = n * 10n ** BigInt(decimals)
        const dollars = unit === ''
        const fit = dollars ? usdFigure(Number(n), usdText(Number(n))) : amountFigure(value, decimals, unit)
        const what = `${n} ${unit || 'dollars'}: ${fit.text} ${fit.unit} (${fit.cls})`
        const step = stepOf(fit.cls)
        expect(posterWidth(step, fit.text, fit.unit, dollars), what).toBeLessThanOrEqual(POSTER_ROOM)
        const [figure, unitPx] = sizes(fit.cls)
        expect(figure, what).toBe(STEPS[step].px)
        expect(unitPx, what).toBe(STEPS[step].unit)
        seen.push(figure)
        // compact notation only past the smallest size's room, and only from a billion
        if (!dollars && fit.text !== posterUnits(value, decimals)) {
          expect(n, what).toBeGreaterThanOrEqual(BigInt(COMPACT_FROM))
          expect(fit.text, what).toMatch(/^[\d,.]+[BT]$/)
          expect(posterWidth(2, posterUnits(value, decimals), unit), what).toBeGreaterThan(POSTER_ROOM)
        }
      }
      const what = `${unit || 'dollars'}: ${seen.join(' ')}`
      expect(seen.every((v, i) => i === 0 || v <= seen[i - 1]), what).toBe(true)
      if (unit.length <= 6) expect(seen[0], what).toBe(72)
    }
  })

  it('keeps the whole amount where 24 px holds it, and compact notation past that from a billion', () => {
    const shib = 1_234_567_890n * 10n ** 18n
    expect(amountFigure(shib, 18, 'SHIB')).toEqual({ cls: STEPS[2].cls, text: '1,234,567,890', unit: 'SHIB', rounded: false })
    expect(amountFigure(shib, 18, 'BABYDOGECOIN')).toEqual({ cls: STEPS[2].cls, text: '1.23B', unit: 'BABYDOGECOIN', rounded: true })
    // past a thousand trillion, every digit of the T
    const huge = 1_234_567_890_123_456_789n * 10n ** 18n
    expect(amountFigure(huge, 18, 'SHIB').text).toBe('1,234,567T')
    // under a billion no compact notation: a symbol too long is cut instead
    const big = 123_456_789n
    expect(amountFigure(big, 0, 'W'.repeat(16))).toMatchObject({ cls: STEPS[2].cls, text: '123,456,789', unit: `${'W'.repeat(5)}…`, rounded: true })
    // dollars: the cents go from $1,000,000, the figure steps down, compact past a trillion's room
    expect(usdFigure(1_234.5, usdText(1_234.5))).toEqual({ cls: STEPS[1].cls, text: '1,234.50', unit: '', rounded: false })
    expect(usdFigure(1_234_567_890.12, usdText(1_234_567_890.12))).toEqual({ cls: STEPS[2].cls, text: '1,234,567,890', unit: '', rounded: true })
    expect(usdFigure(1.5e18, usdText(1.5e18)).text).toBe('1,500,000T')
  })
})

// A signing screen's single amount (35): Send's review, a transaction's screen and a site's request
// put it on the lead summary's poster line, in the same 288 px, by the same rule, rounded up.
describe('a signing screen’s poster amount', () => {
  it('walks 1 to 1,234,567,890,123 at 320 px, rounded up: one line, the sizes only stepping down', () => {
    const line = RULES.find((r) => r.selector.split(',').some((s) => s.trim() === '.tx-summary__poster > .poster__figure'))
    expect(line?.body).toMatch(/white-space:\s*nowrap/)
    for (const [unit, decimals] of [
      ['ETH', 18],
      ['USDC', 6],
      ['SHIB', 18],
      ['BABYDOGECOIN', 18],
    ] as const) {
      const seen: number[] = []
      for (const n of WALK) {
        const value = n * 10n ** BigInt(decimals)
        const fit = amountFigure(value, decimals, unit, 'up')
        const what = `${n} ${unit}: ${fit.text} ${fit.unit} (${fit.cls})`
        const step = stepOf(fit.cls)
        expect(posterWidth(step, fit.text, fit.unit), what).toBeLessThanOrEqual(POSTER_ROOM)
        const own = fit.cls.split(' ')
        const figure = fontSize(own, ['tx-summary__poster'])
        expect(figure, what).toBe(STEPS[step].px)
        expect(fontSize(['poster__unit'], own, figure), what).toBe(STEPS[step].unit)
        seen.push(figure)
      }
      expect(
        seen.every((v, i) => i === 0 || v <= seen[i - 1]),
        `${unit}: ${seen.join(' ')}`,
      ).toBe(true)
    }
  })

  it('rounds what leaves up, in compact notation too, the exact amount for a screen reader', () => {
    type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
    const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'props' in n
    const kids = (n: unknown): unknown[] => (Array.isArray(n) ? n : isNode(n) ? [n.props.children].flat() : [])
    const seen = (n: unknown): string => (isNode(n) && n.props.class === 'sr-only' ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(seen).join(''))
    const heard = (n: unknown): string => (isNode(n) && n.props['aria-hidden'] === 'true' ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(heard).join(''))
    const value = 1_234_567_890_120_000_000_000_000_000n
    const f = PosterAmount({ value, decimals: 18, unit: 'BABYDOGECOIN' }) as unknown as Node
    expect(seen(f)).toBe('1.24B BABYDOGECOIN')
    expect(heard(f)).toBe('1,234,567,890.12 BABYDOGECOIN')
    expect(f.props.class).toBe(STEPS[2].cls)
    // "1,234,567,890 USDC" broke at the long size, 48 px; now on one line at 24
    const usdc = PosterAmount({ value: 1_234_567_890_000_000n, decimals: 6, unit: 'USDC' }) as unknown as Node
    expect(seen(usdc)).toBe('1,234,567,890 USDC')
    expect(heard(usdc)).toBe('1,234,567,890 USDC')
    expect(usdc.props.class).toBe(STEPS[2].cls)
  })
})

describe('the poster’s markup', () => {
  type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
  const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'props' in n
  const kids = (n: unknown): unknown[] => (Array.isArray(n) ? n : isNode(n) ? [n.props.children].flat() : [])
  const hidden = (n: unknown) => isNode(n) && n.props['aria-hidden'] === 'true'
  const sr = (n: unknown) => isNode(n) && n.props.class === 'sr-only'
  const seen = (n: unknown): string => (sr(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(seen).join(''))
  const heard = (n: unknown): string => (hidden(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(heard).join(''))

  it('shows compact notation and a cut symbol, the exact amount in its title and for a screen reader', () => {
    const value = 1_234_567_890_120_000_000_000_000_000n
    const f = PosterFigure({ value, decimals: 18, unit: 'BABYDOGECOIN', testid: 'f' }) as unknown as Node
    expect(seen(f)).toBe('1.23B BABYDOGECOIN')
    expect(heard(f)).toBe('1,234,567,890.12 BABYDOGECOIN')
    expect(f.props.title).toBe('1,234,567,890.12 BABYDOGECOIN')
    expect(f.props.class).toBe(STEPS[2].cls)
    const cut = PosterFigure({ value: 123_456_789n, decimals: 0, unit: 'W'.repeat(16), testid: 'f' }) as unknown as Node
    expect(seen(cut)).toBe(`123,456,789 ${'W'.repeat(5)}…`)
    expect(heard(cut)).toBe(`123,456,789 ${'W'.repeat(16)}`)
  })

  it('in dollars: "$" and the figure, the exact value with its cents for a screen reader where they go', () => {
    const f = DollarFigure({ usd: 1_234_567_890.12, left: [] }) as unknown as Node
    expect(seen(f)).toBe('$1,234,567,890')
    expect(heard(f)).toBe('$1,234,567,890.12')
    expect(f.props.title).toBe('$1,234,567,890.12')
    expect(f.props.class).toBe(STEPS[2].cls)
  })
})
