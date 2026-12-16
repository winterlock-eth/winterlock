// Send's amount (lib/send-amount.ts, screens/send.tsx): the share slider's
// stops and the amount each sets, Max on the balance's line, dollars and back, the amount field's
// one size as the design copy's rules size it, slider G's lines and the balance in short on them,
// G4's "Max: 0.42" and the room it keeps for the other unit, G5 and B close under the amount's rule,
// Send's routes, and the looks the play page compares (lib/send-looks.ts).
import { readFileSync } from 'node:fs'
import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { putSetting } from '../src/lib/db'
import { exactUnits } from '../src/lib/amounts'
import { AMOUNT_FIELD, BALANCE_DIGITS, MAX, STOPS, amountAt, balanceUnits, balanceUsd, dollarsOf, shareFill, shareOf, snapShare, tokensFor, unitsOf, usdFor, widestUnits } from '../src/lib/send-amount'
import { BOOK_CLOSES, BOOK_CLOSE_KEY, BOOK_LOOKS, BOOK_LOOK_KEY, FIRST_LOOKS, LINE_LOOKS, SLIDER_LOOKS, SLIDER_LOOK_KEY, SLIDER_SETS, type SliderLook, isLine, isTight, lineOf, sendLooks } from '../src/lib/send-looks'
import { sendList, sendPick } from '../src/lib/send-routes'
import { BalanceMax, LineOther, ShareLine, ShareSlider, lineBalanceWords, lineRoom, sendRoute } from '../src/screens/send'
import { freshDb } from './helpers'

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
})

describe('the balance’s line and the slider G', () => {
  // Max, 15 Dec: "don't underline the Balance but make it still clickable"
  it('draws the balance without an underline, a quiet hover on its words, still a button', () => {
    const rule = ruleOf('.send-share__max')
    expect(rule).not.toMatch(/text-decoration/)
    expect(rule).toMatch(/cursor:\s*pointer/)
    // the hover tint round its words, the margin keeping them where they stood
    expect(rule).toMatch(/padding:\s*var\(--space-1\)/)
    expect(rule).toMatch(/margin:\s*calc\(-1 \* var\(--space-1\)\)/)
    expect(RULES.find((r) => r.selector === '.send-share__max:not(:disabled):is(:hover, .is-hover)')?.body).toMatch(/background:\s*var\(--tint-hover\)/)
  })

  it('G: no stops’ words, D’s hairline and needle, the row a 44 px target', () => {
    const g = ShareSlider({ look: 'half', share: 50, onShare: () => {} }) as unknown as { props: { children: { props: Record<string, unknown> }[] } }
    const kids = g.props.children.filter(Boolean)
    expect(kids.map((k) => k.props.class)).toEqual(['share-slider__input', 'share-slider__track'])
    const d = ShareSlider({ look: 'hairline', share: 50, onShare: () => {} }) as unknown as { props: { children: { props: Record<string, unknown> }[] } }
    expect(d.props.children.filter(Boolean).map((k) => k.props.class)).toEqual(['share-slider__input', 'share-slider__track', 'share-slider__stops'])
    expect(ruleOf('.share-slider--half')).toMatch(/grid-template-rows:\s*var\(--target\)/)
    expect(ruleOf('.share-slider--half .share-slider__thumb')).toBe(ruleOf('.share-slider--hairline .share-slider__thumb'))
    expect(ruleOf('.send-share__half')).toMatch(/grid-template-columns:\s*minmax\(0, 1fr\) minmax\(max-content, 1fr\)/)
  })
})

// Max, 15 Dec, Q119: "can we put the Balance and only show max 4 digits and use k or m for short
// [...] so it fits together with the dollar estimate and the switcher in one line"; Q120, B
describe('slider G’s lines', () => {
  type V = { props: Record<string, unknown> & { children?: unknown } }
  const kids = (v: V) => [v.props.children].flat(Infinity).filter((k) => k !== false && k !== null && k !== undefined)
  /** A line's parts in order, a row as the list of its own. */
  const shape = (look: SliderLook) => kids(ShareLine({ look, slider: 'slider', other: 'other', unitSwitch: 'switch', balance: 'balance' }) as unknown as V).map((k) => (typeof k === 'string' ? k : kids(k as V)))

  it('puts the balance over the line (G1), under it (G2) or after the switch on it (G3); B the switch first, the balance at the end, A’s track under it', () => {
    expect(shape('half-over')).toEqual(['balance', ['slider', 'other', 'switch']])
    expect(shape('half-under')).toEqual([['slider', 'other', 'switch'], 'balance'])
    expect(shape('half-line')).toEqual([['slider', 'other', 'switch', 'balance']])
    expect(shape('track-line')).toEqual([['switch', 'other', 'balance'], 'slider'])
    // G4: the balance, "Max: 0.42", before the switch, which ends the line (Q129)
    expect(shape('half-max')).toEqual([['slider', 'other', 'balance', 'switch']])
    const line = ShareLine({ look: 'half-line', slider: null, other: null, unitSwitch: null, balance: null }) as unknown as V
    expect(line.props).toMatchObject({ class: 'send-line send-line--half-line', 'data-testid': 'send-line', 'data-look': 'half-line' })
    expect(LINE_LOOKS).toEqual(['half-over', 'half-under', 'half-line', 'half-max', 'track-line', 'half-max-tight', 'track-line-tight'])
    expect(SLIDER_LOOKS.filter(isLine)).toEqual(LINE_LOOKS)
  })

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

  it('shows the balance in short, and says it in full in its title and to a screen reader', () => {
    const onMax = vi.fn()
    const b = BalanceMax({ label: '12.34K USDC', exact: 'Balance: 12,345.67 USDC', id: 'balance', onMax }) as unknown as V
    expect(b.props['aria-label']).toBe('Balance: 12,345.67 USDC, set the amount to Max')
    expect(b.props.title).toBe('Balance: 12,345.67 USDC')
    const [shown, heard] = kids(b.props.children as V) as V[]
    expect(shown.props).toMatchObject({ 'aria-hidden': 'true', children: '12.34K USDC' })
    // the words the field and the slider are described by: the exact balance
    expect(heard.props).toMatchObject({ id: 'balance', class: 'sr-only', children: 'Balance: 12,345.67 USDC' })
    // the same words short and in full: one span, as before
    const same = BalanceMax({ label: 'Balance: 320 USDC', exact: 'Balance: 320 USDC', id: 'balance', onMax }) as unknown as V
    expect((same.props.children as V).props).toMatchObject({ id: 'balance', children: 'Balance: 320 USDC' })
    expect(same.props.title).toBe('Balance: 320 USDC')
  })

  it('G1 to G3: the slider 64 px at the line’s start, the other unit taking the room left; B’s track the row less 72 px', () => {
    expect(ruleOf('.send-share--lines')).toMatch(/grid-template-columns:\s*minmax\(0, 1fr\)/)
    expect(ruleOf('.send-line')).toMatch(/flex-direction:\s*column/)
    expect(ruleOf('.send-line')).toMatch(/gap:\s*var\(--space-1\)/)
    const row = ruleOf('.send-line__row')
    expect(row).toMatch(/display:\s*flex/)
    expect(row).toMatch(/flex-wrap:\s*wrap/)
    expect(row).toMatch(/gap:\s*var\(--space-2\)/)
    const slider = /width:\s*([^;]+)/.exec(ruleOf('.send-line__row > .share-slider'))![1]
    expect(px(slider, 16)).toBe(64)
    expect(ruleOf('.send-line__row > .share-slider')).toMatch(/flex:\s*none/)
    expect(ruleOf('.send-line__row > .send-share__other-amount')).toMatch(/flex:\s*1 1 auto/)
    expect(ruleOf('.send-line__row > .send-share__balance')).toMatch(/white-space:\s*nowrap/)
    expect(ruleOf('.send-line--track-line > .share-slider')).toMatch(/width:\s*calc\(100% - var\(--space-10\)\)/)
  })

  it('G3 keeps one line in the 288 px of Chrome’s 320 px side panel, measured with the font', () => {
    // the amount in the other unit and the balance, Atkinson Hyperlegible Next at the small size,
    // 13 px, tabular figures, with the font's kerning
    const SMALL: Record<string, number> = { '≈ $675.02': 62.0, '≈ $1,350.04': 72.9, '≈ $239.98': 62.0, '≈ $0.00': 45.6, '≈ $9,258.42': 72.9, '0.42 ETH': 54.8, '0.4199 ETH': 71.3, '320 USDC': 62.0, '12.34K USDC': 80.9 }
    const slider = px(/width:\s*([^;]+)/.exec(ruleOf('.send-line__row > .share-slider'))![1], 16)
    const gap = px('var(--space-2)', 16)
    const line = (other: string, balance: string) => slider + gap + SMALL[other] + gap + px('var(--target)', 16) + gap + SMALL[balance]
    // 0.21 and all 0.42 ETH, 240 of 320 USDC, a balance of 0.4199 ETH at Max, 12,345.67 USDC at none and at 75 %
    const lines = [line('≈ $675.02', '0.42 ETH'), line('≈ $1,350.04', '0.42 ETH'), line('≈ $239.98', '320 USDC'), line('≈ $1,350.04', '0.4199 ETH'), line('≈ $0.00', '12.34K USDC'), line('≈ $9,258.42', '12.34K USDC')]
    expect(lines.map((w) => Math.round(w * 10) / 10)).toEqual([248.8, 259.7, 256, 276.2, 258.5, 285.8])
    expect(Math.max(...lines)).toBeLessThanOrEqual(288)
  })
})

// Max, 16 Dec, Q129: "make another version with G3: use "Max: XXXX amount" put the switcher to the
// very right. make the slider wider with the remaining space - but still that there is a visual gap
// between the dollar amount and the "Max" amount"
describe('slider G4’s line', () => {
  type V = { type: unknown; props: Record<string, unknown> & { children?: unknown } }
  const kids = (v: V) => [v.props.children].flat(Infinity).filter((k) => k !== false && k !== null && k !== undefined) as V[]

  it('writes the balance as "Max: " and its figure, the unit in the field over it; "Balance: " and every digit in its title and name', () => {
    expect(lineBalanceWords('half-max', eth('0.42'), 18, 'ETH', null)).toEqual({ label: 'Max: 0.42', exact: 'Balance: 0.42 ETH' })
    expect(lineBalanceWords('half-max', 12_345_670000n, 6, 'USDC', null)).toEqual({ label: 'Max: 12.34K', exact: 'Balance: 12,345.67 USDC' })
    expect(lineBalanceWords('half-max', eth('0.419934567'), 18, 'ETH', null)).toEqual({ label: 'Max: 0.4199', exact: 'Balance: 0.419934567 ETH' })
    // in dollars, its value
    expect(lineBalanceWords('half-max', eth('0.42'), 18, 'ETH', 1350.04)).toEqual({ label: 'Max: $1.35K', exact: 'Balance: $1,350.04' })
    expect(lineBalanceWords('half-max', 320_000000n, 6, 'USDC', 319.94)).toEqual({ label: 'Max: $319.94', exact: 'Balance: $319.94' })
    // the other lines as they were
    expect(lineBalanceWords('half-line', eth('0.42'), 18, 'ETH', null).label).toBe('0.42 ETH')
    expect(lineBalanceWords('half-over', eth('0.42'), 18, 'ETH', null).label).toBe('Balance: 0.42 ETH')
    expect(lineBalanceWords('track-line', 12_345_670000n, 6, 'USDC', null).label).toBe('Balance: 12.34K USDC')
    // the button says what it does, with every digit
    const b = BalanceMax({ label: 'Max: 0.42', exact: 'Balance: 0.42 ETH', id: 'balance', onMax: () => {} }) as unknown as V
    expect(b.props['aria-label']).toBe('Balance: 0.42 ETH, set the amount to Max')
    expect(b.props.title).toBe('Balance: 0.42 ETH')
  })

  it('keeps the other unit in a box as wide as the widest the slider sets, its words unseen and unread', () => {
    const g4 = LineOther({ look: 'half-max', text: '≈ $675.02', room: '≈ $1,350.04' }) as unknown as V
    expect(g4.props.class).toBe('send-share__other-amount send-line__steady')
    const [shown, room] = kids(g4)
    expect(shown.props).toMatchObject({ 'data-testid': 'amount-other', children: '≈ $675.02' })
    expect(room.props).toMatchObject({ class: 'send-line__room', 'aria-hidden': 'true', children: '≈ $1,350.04' })
    // the other lines: the amount alone, as before
    const g3 = LineOther({ look: 'half-line', text: '≈ $675.02', room: '≈ $1,350.04' }) as unknown as V
    expect(g3.props).toMatchObject({ class: 'send-share__other-amount', 'data-testid': 'amount-other', children: '≈ $675.02' })
  })

  it('makes room for the balance’s value at Max, or in dollars for the longest amount a share sets', () => {
    // 0.42 ETH at $3,214.37: what the slider sets at Max, the most it sets
    expect(lineRoom(eth('0.42'), 18, 'ETH', 3214.37, false)).toBe('≈ $1,350.04')
    // in dollars the field shows the token's amount: each share's below Max, the longest of them
    expect(lineRoom(eth('0.42'), 18, 'ETH', 3214.37, true)).toBe('0.0168 ETH')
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

  it('lets the slider take the room left, at least 36 px; the other unit as wide as its room; 16 px before "Max"', () => {
    expect(ruleOf('.send-line--half-max > .send-line__row > .share-slider')).toMatch(/flex:\s*1 1 0/)
    expect(ruleOf('.send-line--half-max > .send-line__row > .share-slider')).toMatch(/min-width:\s*var\(--space-8\)/)
    expect(px('var(--space-8)', 16)).toBe(36)
    expect(ruleOf('.send-line--half-max > .send-line__row > .send-share__other-amount')).toMatch(/flex:\s*none/)
    // the row's 8 px and 8 more: 16 px, --space-4, between the amount in the other unit and "Max"
    const gap = px(/gap:\s*([^;]+)/.exec(ruleOf('.send-line__row'))![1], 16)
    const before = px(/margin-inline-start:\s*([^;]+)/.exec(ruleOf('.send-line--half-max > .send-line__row > .send-share__balance'))![1], 16)
    expect(gap + before).toBe(px('var(--space-4)', 16))
    // the room: one cell for the words and their room, the room unseen
    expect(ruleOf('.send-line__steady')).toMatch(/display:\s*inline-grid/)
    expect(ruleOf('.send-line__steady > *')).toMatch(/grid-area:\s*1 \/ 1/)
    expect(ruleOf('.send-line__room')).toMatch(/visibility:\s*hidden/)
  })

  it('keeps one line in the 288 px of Chrome’s 320 px side panel, the slider wider than G3’s where the balance’s value is under $10,000', () => {
    // measured in Chrome at the small size, 13 px, tabular figures ("≈" from the fallback font)
    const SMALL: Record<string, number> = { '≈ $1,350.04': 77, '≈ $319.94': 66, '≈ $12,343.20': 85.2, '0.0168 ETH': 71.3, 'Max: 0.42': 57.5, 'Max: 0.42 ETH': 85, 'Max: 320': 54.8, 'Max: 12.34K': 74, 'Max: $1.35K': 73.4 }
    const gap = px('var(--space-2)', 16)
    const wide = px('var(--space-4)', 16)
    const slider = (room: string, max: string) => 288 - (gap + SMALL[room] + wide + SMALL[max] + gap + px('var(--target)', 16))
    const g3 = px(/width:\s*([^;]+)/.exec(ruleOf('.send-line__row > .share-slider'))![1], 16)
    // 0.42 ETH, 320 USDC, 12,345.67 USDC, 0.42 ETH in dollars, and with the unit after "Max: 0.42"
    const widths = [slider('≈ $1,350.04', 'Max: 0.42'), slider('≈ $319.94', 'Max: 320'), slider('≈ $12,343.20', 'Max: 12.34K'), slider('0.0168 ETH', 'Max: $1.35K'), slider('≈ $1,350.04', 'Max: 0.42 ETH')]
    expect(widths.map((w) => Math.round(w * 10) / 10)).toEqual([77.5, 91.2, 52.8, 67.3, 50])
    expect(widths.slice(0, 2).every((w) => w > g3)).toBe(true)
    expect(widths[3]).toBeGreaterThan(g3)
    // with "Max: 0.42 ETH" the slider would be shorter than G3's: the unit stays in the field
    expect(widths[4]).toBeLessThan(g3)
    // every one on one line, the slider never under its least
    expect(Math.min(...widths)).toBeGreaterThanOrEqual(px('var(--space-8)', 16))
  })
})

// Max, 16 Dec, Q133: "make another version where you reduce the gap to the horizontal line of the
// amount and the one line of G4. so it looks more connected to each other. make also another
// version of B and put it on a seperate screen not in a list of all compared."
describe('G5 and B close under the amount', () => {
  type V = { props: Record<string, unknown> & { children?: unknown } }
  const kids = (v: V) => [v.props.children].flat(Infinity).filter((k) => k !== false && k !== null && k !== undefined)
  const shape = (look: SliderLook) => kids(ShareLine({ look, slider: 'slider', other: 'other', unitSwitch: 'switch', balance: 'balance' }) as unknown as V).map((k) => (typeof k === 'string' ? k : kids(k as V)))
  const line = (look: SliderLook) => (ShareLine({ look, slider: null, other: null, unitSwitch: null, balance: null }) as unknown as V).props

  it('draws G5 as G4 and B close as B, with the modifier that brings each under the amount', () => {
    expect(shape('half-max-tight')).toEqual(shape('half-max'))
    expect(shape('track-line-tight')).toEqual(shape('track-line'))
    expect(line('half-max-tight')).toMatchObject({ class: 'send-line send-line--half-max send-line--tight', 'data-look': 'half-max-tight' })
    expect(line('track-line-tight')).toMatchObject({ class: 'send-line send-line--track-line send-line--tight', 'data-look': 'track-line-tight' })
    // G4 and B as they were
    expect(line('half-max').class).toBe('send-line send-line--half-max')
    expect(line('track-line').class).toBe('send-line send-line--track-line')
    expect([lineOf('half-max-tight'), lineOf('track-line-tight'), lineOf('half-max')]).toEqual(['half-max', 'track-line', 'half-max'])
    expect(SLIDER_LOOKS.filter(isTight)).toEqual(['half-max-tight', 'track-line-tight'])
    // G5's words and room are G4's
    expect(lineBalanceWords('half-max-tight', eth('0.42'), 18, 'ETH', null)).toEqual({ label: 'Max: 0.42', exact: 'Balance: 0.42 ETH' })
    expect(lineBalanceWords('track-line-tight', 12_345_670000n, 6, 'USDC', null).label).toBe('Balance: 12.34K USDC')
    const g5 = LineOther({ look: 'half-max-tight', text: '≈ $675.02', room: '≈ $1,350.04' }) as unknown as V
    expect(g5.props.class).toBe('send-share__other-amount send-line__steady')
  })

  it('shows each alone: the comparison of the lines keeps G1 to G4 and B', () => {
    expect(SLIDER_SETS.lines).toEqual(['half-over', 'half-under', 'half-line', 'half-max', 'track-line'])
  })

  it('stands the line’s first mark 8 px under the amount’s rule, where G4’s and B’s stand 24; the targets never over the figure', () => {
    const value = (selector: string, prop: string) => px(new RegExp(`(?:^|;)\\s*${prop}:\\s*([^;]+)`).exec(ruleOf(selector))![1], 16)
    // the rule to a line's row: the field's gap and the share's margin
    const row = value('.field', 'gap') + value('.send-share', 'margin-top')
    expect(row).toBe(12)
    // in the row's 44 px the switch's 20 px icon, and the slider's 16 px needle, centred
    const target = px('var(--target)', 16)
    const icon = value('.menu-button__icon', 'width')
    const needle = value('.share-slider--half .share-slider__thumb', 'height')
    expect([target, icon, needle]).toEqual([44, 20, 16])
    expect(ruleOf('.send-line__row')).toMatch(/align-items:\s*center/)
    expect(row + (target - icon) / 2).toBe(24)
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
    // the modifier moves the line up and nothing across: G5's widths are G4's, B close's B's
    for (const sel of ['.send-line--tight', '.send-line--tight > .send-line__row']) expect(ruleOf(sel)).not.toMatch(/width|gap|inline|left|right|flex/)
  })

  it('keeps B close on one line in the 288 px of Chrome’s 320 px side panel', () => {
    // at the small size, 13 px, tabular figures, with the font's kerning; "≈" from Chrome's
    // fallback font, 10.9 px, as G4's measures
    const SMALL: Record<string, number> = { '≈ $675.02': 66, '≈ $1,350.04': 77, '≈ $319.94': 66, '≈ $9,258.42': 77, '≈ $12,343.20': 85.2, '0.21 ETH': 54.8, 'Balance: 0.42 ETH': 106.7, 'Balance: 320 USDC': 114, 'Balance: 12.34K USDC': 132.8, 'Balance: $1.35K': 95.2 }
    const gap = px('var(--space-2)', 16)
    const b = (other: string, balance: string) => px('var(--target)', 16) + gap + SMALL[other] + gap + SMALL[balance]
    // 0.21 and all of 0.42 ETH, all of 320 USDC, 75 % and all of 12,345.67 USDC, 0.21 ETH in dollars
    const widths = [b('≈ $675.02', 'Balance: 0.42 ETH'), b('≈ $1,350.04', 'Balance: 0.42 ETH'), b('≈ $319.94', 'Balance: 320 USDC'), b('≈ $9,258.42', 'Balance: 12.34K USDC'), b('≈ $12,343.20', 'Balance: 12.34K USDC'), b('0.21 ETH', 'Balance: $1.35K')]
    expect(widths.map((w) => Math.round(w * 10) / 10)).toEqual([232.7, 243.7, 240, 269.8, 278, 210])
    expect(Math.max(...widths)).toBeLessThanOrEqual(288)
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
    const b = BalanceMax({ label: 'Balance: 320 USDC', id: 'balance', onMax }) as unknown as { type: string; props: Record<string, unknown> & { children: { props: { id: string; children: string } } } }
    expect(b.type).toBe('button')
    expect(b.props.type).toBe('button')
    expect(b.props['data-testid']).toBe('balance-max')
    expect(b.props['aria-label']).toBe('Balance: 320 USDC, set the amount to Max')
    // the words keep the id the field and the slider are described by
    expect(b.props.children.props).toMatchObject({ id: 'balance', children: 'Balance: 320 USDC' })
    ;(b.props.onClick as () => void)()
    expect(onMax).toHaveBeenCalledTimes(1)
  })
})

describe('Send’s routes', () => {
  const token = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
  it('opens the list, the form on a token from its page or the list, and a replacement', () => {
    expect(sendRoute([])).toEqual({})
    expect(sendRoute(['7'])).toEqual({ nonce: 7 })
    expect(sendRoute(['7', `0x${'ab'.repeat(32)}`])).toEqual({ nonce: 7, replaces: `0x${'ab'.repeat(32)}` })
    expect(sendRoute(['token', 'native'])).toEqual({ token: null, from: 'token' })
    expect(sendRoute(['token', token.toLowerCase()])).toEqual({ token, from: 'token' })
    expect(sendRoute(['pick', 'native'])).toEqual({ token: null, from: 'list' })
    expect(sendRoute(['3', 'pick', token])).toEqual({ nonce: 3, token, from: 'list' })
    // anything else: the list
    expect(sendRoute(['pick', 'nonsense'])).toEqual({})
    expect(sendRoute(['token'])).toEqual({})
  })

  it('writes the list’s and the picked token’s routes as it reads them', () => {
    const safe = getAddress('0x7b71987e5462951527235a1567f6fc6cf32a37cc')
    expect(sendList(1, safe)).toBe(`/safe/1/${safe}/send`)
    expect(sendPick(1, safe, null)).toBe(`/safe/1/${safe}/send/pick/native`)
    expect(sendPick(1, safe, token, 4)).toBe(`/safe/1/${safe}/send/4/pick/${token}`)
    expect(sendRoute(sendPick(1, safe, token, 4).split('/').slice(5))).toEqual({ nonce: 4, token, from: 'list' })
  })
})

describe('the looks the play page compares', () => {
  it('takes the first of each where none is set; "all" the first three sliders, "quiet" the quieter three, "quiet-half" them and G, "lines" G’s five lines', async () => {
    const { db } = await freshDb()
    expect(await sendLooks(db)).toEqual(FIRST_LOOKS)
    expect(FIRST_LOOKS).toEqual({ sliders: ['track'], book: 'box', close: 'corner' })
    await putSetting(db, SLIDER_LOOK_KEY, 'half')
    await putSetting(db, BOOK_LOOK_KEY, 'pictures')
    await putSetting(db, BOOK_CLOSE_KEY, 'foot')
    expect(await sendLooks(db)).toEqual({ sliders: ['half'], book: 'pictures', close: 'foot' })
    await putSetting(db, SLIDER_LOOK_KEY, 'all')
    await putSetting(db, BOOK_LOOK_KEY, 'nowhere')
    await putSetting(db, BOOK_CLOSE_KEY, 'nowhere')
    expect(await sendLooks(db)).toEqual({ sliders: ['track', 'bands', 'chars'], book: 'box', close: 'corner' })
    await putSetting(db, SLIDER_LOOK_KEY, 'quiet')
    expect((await sendLooks(db)).sliders).toEqual(['hairline', 'segments', 'underline'])
    await putSetting(db, SLIDER_LOOK_KEY, 'quiet-half')
    expect((await sendLooks(db)).sliders).toEqual(['hairline', 'segments', 'underline', 'half'])
    await putSetting(db, SLIDER_LOOK_KEY, 'lines')
    expect((await sendLooks(db)).sliders).toEqual(['half-over', 'half-under', 'half-line', 'half-max', 'track-line'])
    await putSetting(db, SLIDER_LOOK_KEY, 'track-line')
    expect((await sendLooks(db)).sliders).toEqual(['track-line'])
    await putSetting(db, SLIDER_LOOK_KEY, 'half-max')
    expect((await sendLooks(db)).sliders).toEqual(['half-max'])
    // G5 and B close, each alone (Q133)
    await putSetting(db, SLIDER_LOOK_KEY, 'half-max-tight')
    expect((await sendLooks(db)).sliders).toEqual(['half-max-tight'])
    await putSetting(db, SLIDER_LOOK_KEY, 'track-line-tight')
    expect((await sendLooks(db)).sliders).toEqual(['track-line-tight'])
    expect([...SLIDER_SETS.all, ...SLIDER_SETS.quiet, 'half', ...SLIDER_SETS.lines, 'half-max-tight', 'track-line-tight']).toEqual([...SLIDER_LOOKS])
    expect([BOOK_LOOKS, BOOK_CLOSES]).toEqual([['box', 'pictures', 'fold', 'layer'], ['corner', 'toggle', 'foot']])
    // the logo's place is decided: no setting reads it
    await putSetting(db, 'send:logoPlace', 'head')
    expect(Object.keys(await sendLooks(db))).toEqual(['sliders', 'book', 'close'])
  })
})
