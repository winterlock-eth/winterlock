// Send's amount (lib/send-amount.ts): the share slider's stops and the amount each sets, Max on the
// balance's line, dollars and back, the amount field's one size as the design copy's rules size it,
// the balance in short, the room G4's line keeps for the other unit, Send's routes, and the looks the
// play page compares (lib/send-looks.ts).
import { readFileSync } from 'node:fs'
import { getAddress } from 'viem'
import { describe, expect, it } from 'vitest'
import { putSetting } from '../src/lib/db'
import { exactUnits } from '../src/lib/amounts'
import { AMOUNT_FIELD, BALANCE_DIGITS, MAX, STOPS, amountAt, balanceUnits, balanceUsd, dollarsOf, shareFill, shareOf, snapShare, tokensFor, unitsOf, usdFor, widestUnits } from '../src/lib/send-amount'
import { BOOK_CLOSES, BOOK_CLOSE_KEY, BOOK_LOOKS, BOOK_LOOK_KEY, FIRST_LOOKS, LINE_LOOKS, SLIDER_LOOKS, SLIDER_LOOK_KEY, SLIDER_SETS, isLine, isTight, lineOf, sendLooks } from '../src/lib/send-looks'
import { sendList, sendPick } from '../src/lib/send-routes'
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

describe('the lines', () => {
  it('G1 to G4 and B, then G5 and B close, each drawn as the line it comes from', () => {
    expect(LINE_LOOKS).toEqual(['half-over', 'half-under', 'half-line', 'half-max', 'track-line', 'half-max-tight', 'track-line-tight'])
    expect(SLIDER_LOOKS.filter(isLine)).toEqual(LINE_LOOKS)
    expect([lineOf('half-max-tight'), lineOf('track-line-tight'), lineOf('half-max')]).toEqual(['half-max', 'track-line', 'half-max'])
    expect(SLIDER_LOOKS.filter(isTight)).toEqual(['half-max-tight', 'track-line-tight'])
  })

  it('shows G5 and B close alone: the comparison of the lines keeps G1 to G4 and B', () => {
    expect(SLIDER_SETS.lines).toEqual(['half-over', 'half-under', 'half-line', 'half-max', 'track-line'])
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
})

describe('Send’s routes', () => {
  const token = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
  it('writes the list’s and the picked token’s routes', () => {
    const safe = getAddress('0x7b71987e5462951527235a1567f6fc6cf32a37cc')
    expect(sendList(1, safe)).toBe(`/safe/1/${safe}/send`)
    expect(sendPick(1, safe, null)).toBe(`/safe/1/${safe}/send/pick/native`)
    expect(sendPick(1, safe, token, 4)).toBe(`/safe/1/${safe}/send/4/pick/${token}`)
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
