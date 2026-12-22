// Send's amount (lib/send-amount.ts, screens/send.tsx): the share slider's stops and the amount
// each sets, Max on the balance's line, dollars and back, the amount field's one size and one
// height as the design copy's rules size them, the amount's line G5 (Max's pick of 16 Dec) with the
// balance in short as "Max: 0.42" and the room it keeps for the other unit, close under the
// amount's rule, and Send's routes.
import { readFileSync } from 'node:fs'
import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { exactUnits } from '../src/lib/amounts'
import { AMOUNT_FIELD, BALANCE_DIGITS, MAX, STOPS, amountAt, balanceUnits, balanceUsd, dollarsOf, shareFill, shareOf, snapShare, tokensFor, unitsOf, usdFor, widestUnits } from '../src/lib/send-amount'
import { sendList, sendPick } from '../src/lib/send-routes'
import { BalanceMax, LineOther, ShareLine, ShareSlider, lineBalanceWords, lineRoom, sendRoute } from '../src/screens/send'

const ETH = 18n
const eth = (n: string) => unitsOf(n, Number(ETH))!

describe('the share slider', () => {
  it('takes a stop, or 0, within three points of it, and keeps any other share whole', () => {
    expect([0, 2, 3, 4, 22, 28, 29, 49, 52, 74.4, 96, 97, 99.6, 100].map(snapShare)).toEqual([0, 0, 0, 4, 25, 25, 29, 50, 50, 75, 96, 100, 100, 100])
    expect([-5, 140].map(snapShare)).toEqual([0, 100])
  })

  it('sets a share of the balance rounded down to six digits, and Max all of it exactly', () => {
    const balance = eth('1.234567890123456789')
    expect(amountAt(balance, 25, 18)).toBe('0.308641')
    expect(amountAt(balance, 50, 18)).toBe('0.617283')
    expect(amountAt(balance, 75, 18)).toBe('0.925925')
    expect(amountAt(balance, 100, 18)).toBe('1.234567890123456789')
    expect(amountAt(balance, 0, 18)).toBe('')
    expect(amountAt(0n, 50, 18)).toBe('')
    expect(amountAt(320_000000n, 25, 6)).toBe('80')
    // six digits, rounded down: never more than the share
    expect(amountAt(1_234_567_000000n, 50, 6)).toBe('617,283')
  })

  it('shows a typed amount as its share of the balance, 100 at and past all of it', () => {
    const balance = eth('0.42')
    expect(shareOf('0.21', balance, 18)).toBe(50)
    expect(shareOf('0.315', balance, 18)).toBe(75)
    expect(shareOf('0.42', balance, 18)).toBe(100)
    expect(shareOf('5', balance, 18)).toBe(100)
    expect(shareOf('0.4199999999', balance, 18)).toBeLessThan(100)
    for (const text of ['', 'abc', '1.2.3']) expect(shareOf(text, balance, 18)).toBe(0)
    expect(shareOf('1', null, 18)).toBe(0)
    expect(shareOf('1', 0n, 18)).toBe(0)
  })
})

describe('dollars and back', () => {
  it('reads dollars as typed, commas aside, and nothing else', () => {
    expect([dollarsOf('812.4'), dollarsOf('1,200'), dollarsOf('.5'), dollarsOf('0')]).toEqual([812.4, 1200, 0.5, 0])
    for (const text of ['', '.', '$5', '1e3', '-1', '1.2.3']) expect(dollarsOf(text)).toBeNull()
  })

  it('turns dollars into the token rounded down to six digits, within its decimals', () => {
    expect(tokensFor('500', 3214.37, 18)).toBe('0.155551')
    expect(tokensFor('100', 0.9999, 6)).toBe('100.01')
    expect(tokensFor('1,000', 1.0002, 6)).toBe('999.8')
    expect(tokensFor('0', 3214.37, 18)).toBe('0')
    expect(tokensFor('', 3214.37, 18)).toBe('')
    expect(tokensFor('abc', 3214.37, 18)).toBe('')
    // less than the token's smallest unit: nothing
    expect(tokensFor('0.000001', 3214.37, 6)).toBe('')
    expect(tokensFor('5', 0, 18)).toBe('')
  })

  it('values a token amount in dollars, two decimals, as a person types them', () => {
    expect(usdFor('0.21', 18, 3214.37)).toBe('675.02')
    expect(usdFor('1,200', 6, 1)).toBe('1200.00')
    expect(usdFor('x', 6, 1)).toBeNull()
  })
})

/** The font size, in px, the design copy's rules give an element with the classes `own`, in a parent
 * with the classes `parent`: by the cascade, of the rules at the top of components.css whose
 * selector is classes alone (`.a.b`) or a parent's and a child's (`.a.b > .c`), every one on the
 * elements, the one of most classes, the last of as many; its value resolved through tokens.css,
 * `em` against `em`. */
const COMPONENTS = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8').replace(/\/\*[\s\S]*?\*\//g, '')
const TOKENS = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8').replace(/\/\*[\s\S]*?\*\//g, '')
function topRules(css: string): { selector: string; body: string }[] {
  const rules: { selector: string; body: string }[] = []
  let depth = 0
  let from = 0
  let open = 0
  for (let i = 0; i < css.length; i++) {
    if (css[i] === '{') {
      if (depth === 0) open = i
      depth++
    } else if (css[i] === '}') {
      depth--
      if (depth === 0) {
        const selector = css.slice(from, open).trim()
        if (!selector.startsWith('@')) rules.push({ selector, body: css.slice(open + 1, i) })
        from = i + 1
      }
    } else if (css[i] === ';' && depth === 0) from = i + 1
  }
  return rules
}
const RULES = topRules(COMPONENTS)
function px(value: string, em: number): number {
  let v = value.trim()
  for (let i = 0; i < 10 && v.includes('var('); i++)
    v = v.replace(/var\((--[\w-]+)\)/g, (_, name: string) => {
      const m = new RegExp(`${name}:\\s*([^;]+);`).exec(TOKENS)
      if (!m) throw new Error(`no token ${name}`)
      return m[1].trim()
    })
  const expr = v.replace(/^calc\((.*)\)$/, '$1').replace(/([\d.]+)rem/g, (_, n) => String(Number(n) * 16)).replace(/([\d.]+)em/g, (_, n) => String(Number(n) * em)).replace(/([\d.]+)px/g, '$1')
  if (!/^[\d.\s/*+-]+$/.test(expr)) throw new Error(`can't size ${value}`)
  return Number(Function(`return (${expr})`)())
}
function fontSize(own: string[], parent: string[] = [], em = 16): number {
  const has = (on: string[], compound: string) => compound.split('.').filter(Boolean).every((c) => on.includes(c))
  let best: { weight: number; value: string } | null = null
  for (const r of RULES) {
    const value = /(?:^|;)\s*font-size:\s*([^;]+)/.exec(r.body)?.[1]
    if (!value) continue
    for (const sel of r.selector.split(',').map((x) => x.trim())) {
      const m = /^((?:\.[\w-]+)+)(?:\s*>\s*((?:\.[\w-]+)+))?$/.exec(sel)
      if (!m) continue
      const fits = m[2] ? has(parent, m[1]) && has(own, m[2]) : has(own, m[1])
      const weight = (sel.match(/\./g) ?? []).length
      if (fits && (!best || weight >= best.weight)) best = { weight, value }
    }
  }
  if (!best) throw new Error(`no font size for ${own.join('.')}`)
  return px(best.value, em)
}

/** The bodies of the design copy's top rules whose selector list holds `selector`, joined. */
const ruleOf = (selector: string) =>
  RULES.filter((r) => r.selector.split(',').map((x) => x.trim()).includes(selector))
    .map((r) => r.body)
    .join(';')

describe('the amount field', () => {
  // Max, 15 Dec: "the slider makes the number jump. so we would need a fixed font size of the amount"
  it('keeps one size, 34 px, between the 24 and 48 px it stepped through, its unit half of it', () => {
    const classes = AMOUNT_FIELD.split(' ')
    expect(classes).toEqual(['amount-field', 'poster__figure'])
    expect(fontSize(classes)).toBe(34)
    expect(fontSize(['poster__unit'], classes, 34)).toBe(17)
    // the size is a step of the type scale: the display size of a narrow window
    expect(/--text-amount:\s*var\(--text-display-floor\);/.test(TOKENS)).toBe(true)
    // no step of its own left: the field never takes the posters' long or longer size
    expect(RULES.filter((r) => /\.amount-field\.poster__figure--/.test(r.selector))).toEqual([])
  })

  it('never changes its size with what the slider sets, from nothing to Max of a balance in full', () => {
    const balance = eth('0.419999999999999999')
    const fills = [0, ...STOPS].map((s) => shareFill(balance, s, 18, 3214.37).amount)
    expect(fills).toEqual(['', '0.104999', '0.209999', '0.314999', '0.419999999999999999'])
    // the class is the field's, whatever it holds: the screen sets AMOUNT_FIELD alone
    expect(new Set(fills.map(() => fontSize(AMOUNT_FIELD.split(' '))))).toEqual(new Set([34]))
  })

  it('scrolls a long amount inside the field, its unit kept whole beside it', () => {
    expect(ruleOf('.amount-field__input')).toMatch(/min-width:\s*0/)
    expect(ruleOf('.amount-field__input')).toMatch(/max-width:\s*100%/)
    expect(ruleOf('.amount-field > .poster__unit')).toMatch(/flex:\s*none/)
    expect(ruleOf('.amount-field > .poster__unit')).toMatch(/white-space:\s*nowrap/)
  })

  // Max, 16 Dec (Q166): "when it is zero to any amount it jumps up a bit". Empty, the input shows its
  // placeholder, whose line Chrome sets at the font's normal height (41 px at 34, measured at 320 px),
  // which no rule of the page changes; sized by what it holds, the field stood 5.6 px taller while
  // empty than with a figure (35.4), so the first digit lifted the figure 3 px and the line under it
  // 5.6. Its height is one line of its own line height, whatever it shows.
  it('keeps one height from empty to an amount: the input one line of the figure’s line height', () => {
    const input = ruleOf('.amount-field__input')
    expect(input).toMatch(/field-sizing:\s*content/)
    expect(input).toMatch(/(?:^|[;\s])height:\s*1lh\s*(?:;|$)/)
    // its line height the figure's, which the input takes with its font
    expect(input).toMatch(/(?:^|[;\s])font:\s*inherit/)
    expect(ruleOf('.poster__figure')).toMatch(/line-height:\s*var\(--leading-display\)/)
    // nothing else sizes the field's height, the placeholder's included
    expect(RULES.filter((r) => /amount-field/.test(r.selector) && /(?:^|[;\s])(?:min-|max-)?height:|line-height:/.test(r.body)).map((r) => r.selector)).toEqual(['.amount-field__input'])
  })
})

// the balance on a line of the slider, short enough to share the line with the amount in the other
// unit and the switch (Q119)
describe('the balance in short', () => {
  it('writes the balance in at most four digits, rounded down, a thousand and up in K, M, B or T', () => {
    expect(BALANCE_DIGITS).toBe(4)
    expect(balanceUnits(320_000000n, 6)).toBe('320')
    expect(balanceUnits(eth('0.42'), 18)).toBe('0.42')
    expect(balanceUnits(eth('0.419934'), 18)).toBe('0.4199')
    expect(balanceUnits(999_990000n, 6)).toBe('999.9')
    expect(balanceUnits(1_000_000000n, 6)).toBe('1K')
    expect(balanceUnits(1_234_567890n, 6)).toBe('1.234K')
    // down, as a balance is: never 2K for less than 2,000
    expect(balanceUnits(1_999_999999n, 6)).toBe('1.999K')
    expect(balanceUnits(12_345_670000n, 6)).toBe('12.34K')
    expect(balanceUnits(123_456_000000n, 6)).toBe('123.4K')
    expect(balanceUnits(1_234_567_000000n, 6)).toBe('1.234M')
    expect(balanceUnits(eth('1234567890'), 18)).toBe('1.234B')
    // past 999T, T with every digit
    expect(balanceUnits(eth('12345678901234567'), 18)).toBe('12,345T')
    // nothing, dust and a small balance as a row writes them, never past six decimals
    expect(balanceUnits(0n, 6)).toBe('0')
    expect(balanceUnits(1n, 18)).toBe('<\u00a00.000001')
    expect(balanceUnits(eth('0.000012345'), 18)).toBe('0.000012')
  })

  it('writes the balance in dollars to the cent below $1,000, in short from it', () => {
    expect(balanceUsd(0)).toBe('0.00')
    expect(balanceUsd(239.98)).toBe('239.98')
    expect(balanceUsd(1350.04)).toBe('1.35K')
    expect(balanceUsd(12_345.67)).toBe('12.34K')
    expect(balanceUsd(2_500_000)).toBe('2.5M')
  })
})

// G4 keeps room for the amount in the other unit, so a drag never moves the slider's end (Q129)
describe('the room G4’s line keeps', () => {
  it('is the longest amount any share below Max sets', () => {
    expect(widestUnits(320_000000n, 6)).toBe('102.4')
    expect(widestUnits(0n, 6)).toBe('')
    for (const [balance, decimals] of [
      [eth('0.42'), 18],
      [eth('0.419934567890123456'), 18],
      [eth('1.5'), 18],
      [320_000000n, 6],
      [12_345_670000n, 6],
    ] as const) {
      const widest = widestUnits(balance, decimals)
      const all = Array.from({ length: 101 }, (_, s) => snapShare(s))
        .filter((s) => s < MAX)
        .map((s) => amountAt(balance, s, decimals))
      expect(all).toContain(widest)
      expect(Math.max(...all.map((a) => a.length))).toBe(widest.length)
    }
  })
})

// Max, 16 Dec: the amount's line G5, from G4 (Q129: "use "Max: XXXX amount" put the switcher to
// the very right. make the slider wider with the remaining space"), close under the amount (Q133)
describe('the amount’s line, G5', () => {
  type V = { type: unknown; props: Record<string, unknown> & { children?: unknown } }
  const kids = (v: V) => [v.props.children].flat(Infinity).filter((k) => k !== false && k !== null && k !== undefined) as V[]

  it('draws the slider, the other unit, "Max" and the switch on one row, the line close under the amount', () => {
    const line = ShareLine({ slider: 'slider', other: 'other', unitSwitch: 'switch', balance: 'balance' }) as unknown as V
    expect(line.props).toMatchObject({ class: 'send-line send-line--half-max send-line--tight', 'data-testid': 'send-line' })
    const [row] = kids(line)
    expect(row.props.class).toBe('send-line__row')
    expect(kids(row)).toEqual(['slider', 'other', 'balance', 'switch'])
  })

  it('draws the slider as a hairline and a needle, no stops’ words, the row a 44 px target', () => {
    const g = ShareSlider({ share: 50, onShare: () => {} }) as unknown as V
    expect(g.props).toMatchObject({ class: 'share-slider share-slider--half', 'data-testid': 'share-slider', 'data-share': 50 })
    const [input, track] = kids(g)
    expect(input.props).toMatchObject({ class: 'share-slider__input', type: 'range', min: 0, max: 100, 'aria-valuetext': '50 %' })
    expect(kids(track).map((k) => k.props.class)).toEqual(['share-slider__fill', 'share-slider__thumb'])
    expect(kids(g)).toHaveLength(2)
    expect(ruleOf('.share-slider--half')).toMatch(/grid-template-rows:\s*var\(--target\)/)
    // a drag near a stop takes it; just under all of it isn't Max
    const onShare = vi.fn()
    ;(kids(ShareSlider({ share: 0, onShare }) as unknown as V)[0].props.onInput as (e: unknown) => void)({ target: { value: '98' } })
    expect(onShare).toHaveBeenCalledWith(100)
    expect((kids(ShareSlider({ share: 99.9, onShare }) as unknown as V)[0].props as Record<string, unknown>)['aria-valuetext']).toBe('99 %')
  })

  it('writes the balance as "Max: " and its figure, the unit in the field over it; "Balance: " and every digit in its title and name', () => {
    expect(lineBalanceWords(eth('0.42'), 18, 'ETH', null)).toEqual({ label: 'Max: 0.42', exact: 'Balance: 0.42 ETH' })
    expect(lineBalanceWords(12_345_670000n, 6, 'USDC', null)).toEqual({ label: 'Max: 12.34K', exact: 'Balance: 12,345.67 USDC' })
    expect(lineBalanceWords(eth('0.419934567'), 18, 'ETH', null)).toEqual({ label: 'Max: 0.4199', exact: 'Balance: 0.419934567 ETH' })
    // in dollars, its value
    expect(lineBalanceWords(eth('0.42'), 18, 'ETH', 1350.04)).toEqual({ label: 'Max: $1.35K', exact: 'Balance: $1,350.04' })
    expect(lineBalanceWords(320_000000n, 6, 'USDC', 319.94)).toEqual({ label: 'Max: $319.94', exact: 'Balance: $319.94' })
    // the button says what it does, with every digit
    const b = BalanceMax({ label: 'Max: 0.42', exact: 'Balance: 0.42 ETH', id: 'balance', onMax: () => {} }) as unknown as V
    expect(b.props['aria-label']).toBe('Balance: 0.42 ETH, set the amount to Max')
    expect(b.props.title).toBe('Balance: 0.42 ETH')
  })

  it('shows the balance in short, and says it in full in its title and to a screen reader', () => {
    const b = BalanceMax({ label: 'Max: 12.34K', exact: 'Balance: 12,345.67 USDC', id: 'balance', onMax: vi.fn() }) as unknown as V
    const [shown, heard] = kids(kids(b)[0])
    expect(shown.props).toMatchObject({ 'aria-hidden': 'true', children: 'Max: 12.34K' })
    // the words the field and the slider are described by: the exact balance
    expect(heard.props).toMatchObject({ id: 'balance', class: 'sr-only', children: 'Balance: 12,345.67 USDC' })
  })

  it('keeps the other unit in a box as wide as the widest the slider sets, its words unseen and unread', () => {
    const g5 = LineOther({ text: '≈ $675.02', room: '≈ $1,350.04' }) as unknown as V
    expect(g5.props.class).toBe('send-share__other-amount send-line__steady')
    const [shown, room] = kids(g5)
    expect(shown.props).toMatchObject({ 'data-testid': 'amount-other', children: '≈ $675.02' })
    expect(room.props).toMatchObject({ class: 'send-line__room', 'aria-hidden': 'true', children: '≈ $1,350.04' })
    // no balance read yet: no room
    expect(kids(LineOther({ text: '≈ $0.00', room: null }) as unknown as V)).toHaveLength(1)
  })

  it('makes room for the balance’s value at Max, or in dollars for the longest amount a share sets', () => {
    // 0.42 ETH at $3,214.37: what the slider sets at Max, the most it sets
    expect(lineRoom(eth('0.42'), 18, 'ETH', 3214.37, false)).toBe('≈ $1,350.04')
    // in dollars the field shows the token's amount: each share's below Max, the longest of them
    expect(lineRoom(eth('0.42'), 18, 'ETH', 3214.37, true)).toBe('0.0168 ETH')
  })

  it('lets the slider take the room left, at least 36 px; the other unit as wide as its room; 16 px before "Max"', () => {
    expect(ruleOf('.send-share--lines')).toMatch(/grid-template-columns:\s*minmax\(0, 1fr\)/)
    const row = ruleOf('.send-line__row')
    expect(row).toMatch(/display:\s*flex/)
    expect(row).toMatch(/gap:\s*var\(--space-2\)/)
    expect(ruleOf('.send-line__row > .send-share__balance')).toMatch(/white-space:\s*nowrap/)
    expect(ruleOf('.send-line--half-max > .send-line__row > .share-slider')).toMatch(/flex:\s*1 1 0/)
    expect(ruleOf('.send-line--half-max > .send-line__row > .share-slider')).toMatch(/min-width:\s*var\(--space-8\)/)
    expect(px('var(--space-8)', 16)).toBe(36)
    expect(ruleOf('.send-line--half-max > .send-line__row > .send-share__other-amount')).toMatch(/flex:\s*none/)
    // the row's 8 px and 8 more: 16 px, --space-4, between the amount in the other unit and "Max"
    const gap = px(/gap:\s*([^;]+)/.exec(row)![1], 16)
    const before = px(/margin-inline-start:\s*([^;]+)/.exec(ruleOf('.send-line--half-max > .send-line__row > .send-share__balance'))![1], 16)
    expect(gap + before).toBe(px('var(--space-4)', 16))
    // the room: one cell for the words and their room, the room unseen
    expect(ruleOf('.send-line__steady')).toMatch(/display:\s*inline-grid/)
    expect(ruleOf('.send-line__steady > *')).toMatch(/grid-area:\s*1 \/ 1/)
    expect(ruleOf('.send-line__room')).toMatch(/visibility:\s*hidden/)
  })

  it('keeps one line in the 288 px of Chrome’s 320 px side panel, the slider never under its least', () => {
    // measured in Chrome at the small size, 13 px, tabular figures ("≈" the body face’s own, #203)
    const SMALL: Record<string, number> = { '≈ $1,350.04': 73.3, '≈ $319.94': 62.4, '≈ $12,343.20': 81.5, '0.0168 ETH': 71.3, 'Max: 0.42': 57.5, 'Max: 320': 54.8, 'Max: 12.34K': 74, 'Max: $1.35K': 73.4 }
    const gap = px('var(--space-2)', 16)
    const wide = px('var(--space-4)', 16)
    const slider = (room: string, max: string) => 288 - (gap + SMALL[room] + wide + SMALL[max] + gap + px('var(--target)', 16))
    // 0.42 ETH, 320 USDC, 12,345.67 USDC, and 0.42 ETH in dollars
    const widths = [slider('≈ $1,350.04', 'Max: 0.42'), slider('≈ $319.94', 'Max: 320'), slider('≈ $12,343.20', 'Max: 12.34K'), slider('0.0168 ETH', 'Max: $1.35K')]
    expect(widths.map((w) => Math.round(w * 10) / 10)).toEqual([81.2, 94.8, 56.5, 67.3])
    expect(Math.min(...widths)).toBeGreaterThanOrEqual(px('var(--space-8)', 16))
  })

  it('stands the line’s first mark 8 px under the amount’s rule; the targets never over the figure', () => {
    const value = (selector: string, prop: string) => px(new RegExp(`(?:^|;)\\s*${prop}:\\s*([^;]+)`).exec(ruleOf(selector))![1], 16)
    // the rule to a line's row: the field's gap and the share's margin
    const row = value('.field', 'gap') + value('.send-share', 'margin-top')
    expect(row).toBe(12)
    // in the row's 44 px the switch's 20 px icon, and the slider's 16 px needle, centred
    const target = px('var(--target)', 16)
    const icon = value('.menu-button__icon', 'width')
    const needle = value('.share-slider__thumb', 'height')
    expect([target, icon, needle]).toEqual([44, 20, 16])
    expect(ruleOf('.send-line__row')).toMatch(/align-items:\s*center/)
    // close: the line pulled up 16 px, its first mark 8 px under the rule, the needle 10
    const pull = value('.send-line--tight', 'margin-top')
    expect(pull).toBe(-px('var(--space-4)', 16))
    const top = row + pull
    expect(top + (target - icon) / 2).toBe(px('var(--space-2)', 16))
    expect(top + (target - needle) / 2).toBe(10)
    // the targets' top 4 px lie over the field's padding and its rule alone, never over the figure
    expect(-top).toBe(4)
    expect(-top).toBeLessThanOrEqual(value('.amount-field', 'padding-bottom') + px('var(--rule-w)', 16))
    // a target tall with no switch too (a token with no price), so the words stand where they would
    expect(ruleOf('.send-line--tight > .send-line__row')).toMatch(/min-height:\s*var\(--target\)/)
  })
})

describe('Max on the balance’s line', () => {
  it('fills in all of the balance, as the slider’s last stop does, in dollars too', () => {
    const balance = 320_000000n
    expect(MAX).toBe(100)
    const max = shareFill(balance, MAX, 6, 0.9998)
    expect(max).toEqual({ amount: exactUnits(balance, 6), usd: '319.94', max: true })
    expect(max.amount).toBe('320')
    // the slider dragged near its end takes Max: the same fill
    expect(shareFill(balance, snapShare(98), 6, 0.9998)).toEqual(max)
    expect(shareFill(eth('0.42'), MAX, 18, null)).toEqual({ amount: '0.42', usd: '', max: true })
    expect(shareFill(balance, 75, 6, null)).toEqual({ amount: '240', usd: '', max: false })
    expect(shareFill(0n, MAX, 6, 1)).toEqual({ amount: '', usd: '', max: false })
  })

  it('is a button with the balance’s words, named for what it does, that asks for Max', () => {
    const onMax = vi.fn()
    const b = BalanceMax({ label: 'Max: 320', id: 'balance', onMax }) as unknown as { type: string; props: Record<string, unknown> & { children: { props: { id: string; children: string } } } }
    expect(b.type).toBe('button')
    expect(b.props.type).toBe('button')
    expect(b.props['data-testid']).toBe('balance-max')
    expect(b.props['aria-label']).toBe('Max: 320, set the amount to Max')
    // the words keep the id the field and the slider are described by
    expect(b.props.children.props).toMatchObject({ id: 'balance', children: 'Max: 320' })
    ;(b.props.onClick as () => void)()
    expect(onMax).toHaveBeenCalledTimes(1)
  })

  // Max, 15 Dec: "don't underline the Balance but make it still clickable"
  it('draws the balance without an underline, a quiet hover on its words, still a button', () => {
    const rule = ruleOf('.send-share__max')
    expect(rule).not.toMatch(/text-decoration/)
    expect(rule).toMatch(/cursor:\s*pointer/)
    expect(RULES.find((r) => r.selector === '.send-share__max:not(:disabled):is(:hover, .is-hover)')?.body).toMatch(/background:\s*var\(--tint-hover\)/)
  })
})

describe('Send’s routes', () => {
  const token = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
  it('opens the list, the form on a token from its page or the list, the Home’s network after it', () => {
    expect(sendRoute([])).toEqual({})
    expect(sendRoute(['token', 'native'])).toEqual({ token: null, from: 'token' })
    expect(sendRoute(['token', token.toLowerCase()])).toEqual({ token, from: 'token' })
    expect(sendRoute(['pick', 'native'])).toEqual({ token: null, from: 'list' })
    expect(sendRoute(['pick', token, 'home', '1'])).toEqual({ token, from: 'list', home: 1 })
    expect(sendRoute(['pick', token, 'home', 'x'])).toEqual({ token, from: 'list' })
    // anything else: the list
    expect(sendRoute(['pick', 'nonsense'])).toEqual({})
    expect(sendRoute(['token'])).toEqual({})
    expect(sendRoute(['7', 'pick', token])).toEqual({})
  })

  it('writes the list’s and the picked token’s routes', () => {
    const safe = getAddress('0x7b71987e5462951527235a1567f6fc6cf32a37cc')
    expect(sendList(1, safe)).toBe(`/safe/1/${safe}/send`)
    expect(sendPick(1, safe, null)).toBe(`/safe/1/${safe}/send/pick/native`)
    expect(sendPick(1, safe, token, 4)).toBe(`/safe/1/${safe}/send/4/pick/${token}`)
  })
})
