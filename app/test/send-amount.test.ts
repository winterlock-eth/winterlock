// Send's amount (lib/send-amount.ts, screens/send.tsx): the share slider's
// stops and the amount each sets, Max on the balance's line, dollars and back, the amount field's
// one size as the design copy's rules size it, slider G's lines and the balance in short on them,
// Send's routes, and the looks the play page compares (lib/send-looks.ts).
import { readFileSync } from 'node:fs'
import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { putSetting } from '../src/lib/db'
import { exactUnits } from '../src/lib/amounts'
import { AMOUNT_FIELD, BALANCE_DIGITS, MAX, STOPS, amountAt, balanceUnits, balanceUsd, dollarsOf, shareFill, shareOf, snapShare, tokensFor, unitsOf, usdFor } from '../src/lib/send-amount'
import { BOOK_CLOSES, BOOK_CLOSE_KEY, BOOK_LOOKS, BOOK_LOOK_KEY, FIRST_LOOKS, LINE_LOOKS, SLIDER_LOOKS, SLIDER_LOOK_KEY, SLIDER_SETS, type SliderLook, isLine, sendLooks } from '../src/lib/send-looks'
import { sendList, sendPick } from '../src/lib/send-routes'
import { BalanceMax, ShareLine, ShareSlider, sendRoute } from '../src/screens/send'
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
    const line = ShareLine({ look: 'half-line', slider: null, other: null, unitSwitch: null, balance: null }) as unknown as V
    expect(line.props).toMatchObject({ class: 'send-line send-line--half-line', 'data-testid': 'send-line', 'data-look': 'half-line' })
    expect(LINE_LOOKS).toEqual(['half-over', 'half-under', 'half-line', 'track-line'])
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
  it('takes the first of each where none is set; "all" the first three sliders, "quiet" the quieter three, "quiet-half" them and G, "lines" G’s four lines', async () => {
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
    expect((await sendLooks(db)).sliders).toEqual(['half-over', 'half-under', 'half-line', 'track-line'])
    await putSetting(db, SLIDER_LOOK_KEY, 'track-line')
    expect((await sendLooks(db)).sliders).toEqual(['track-line'])
    expect([...SLIDER_SETS.all, ...SLIDER_SETS.quiet, 'half', ...SLIDER_SETS.lines]).toEqual([...SLIDER_LOOKS])
    expect([BOOK_LOOKS, BOOK_CLOSES]).toEqual([['box', 'pictures', 'fold', 'layer'], ['corner', 'toggle', 'foot']])
    // the logo's place is decided: no setting reads it
    await putSetting(db, 'send:logoPlace', 'head')
    expect(Object.keys(await sendLooks(db))).toEqual(['sliders', 'book', 'close'])
  })
})
