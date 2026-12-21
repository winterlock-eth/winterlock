// Route decisions for the flat wallet and the independent V-43 design asset.
import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { passwordFirst } from '../src/screens/intro'

it('asks for a password only on supported development setup routes', () => {
  for (const path of ['/setup/start/create', '/setup/start/phone', '/flat', '/flat/chains', '/flat/guardian']) expect(passwordFirst(path)).toBe(true)
  for (const path of ['/', '/settings', '/install', '/setup', '/setup/key', '/setup/start/safe', '/setup/start/wallet'])
    expect(passwordFirst(path)).toBe(false)
})

const signerLabel = 'Your Winterlock signer'

// The picture (V-43; A3 since 18 Dec), read from the design system's copy (design/): intro.js run on
// a stand-in of the page, its box's CSS and the tokens it sizes by, and where the intro sets it in
// src/styles.css.
const read = (path: string) => readFileSync(new URL(path, import.meta.url), 'utf8')
const tokens = read('../../design/tokens.css')
const css = read('../../design/components.css')
const kit = read('../../design/visuals/kit.js')

/** A CSS rule of `text`, its declarations. */
const ruleIn = (text: string, selector: string) => {
  const at = text.indexOf(`\n${selector} {`)
  expect(at, selector).toBeGreaterThan(-1)
  return text.slice(at, text.indexOf('}', at))
}
/** A length token in px, through the var() it names (1rem: 16 px). */
function px(name: string): number {
  const v = tokens.match(new RegExp(`\\n\\s*${name}: ([^;]+);`))![1].trim()
  const ref = v.match(/^var\((--[a-z0-9-]+)\)$/)
  if (ref) return px(ref[1])
  const len = v.match(/^([\d.]+)(rem|px)?$/)
  if (!len) throw new Error(`a length this test doesn't read: ${v}`)
  return Number(len[1]) * (len[2] === 'rem' ? 16 : 1)
}
/** A unitless token: a leading. */
const unitless = (name: string) => Number(tokens.match(new RegExp(`\\n\\s*${name}: ([\\d.]+);`))![1])
/** A calc() of tokens, worked out: each var() its px, or its number for a leading. */
const calc = (expr: string) =>
  Function(`return ${expr.replace(/^calc/, '').replace(/var\((--[a-z0-9-]+)\)/g, (_, n: string) => String(n.startsWith('--leading') ? unitless(n) : px(n)))}`)() as number
const minHeight = (selector: string) => calc(ruleIn(css, selector).match(/min-height: (calc\(.*\));/)![1])

/** An element of the stand-in page: its class, its text, its children, its attributes. */
class Box {
  className = ''
  dataset: Record<string, string> = {}
  attrs: Record<string, string> = {}
  children: Box[] = []
  text = ''
  constructor(public tag = '') {}
  classList = { contains: (c: string) => this.className.split(' ').includes(c) }
  appendChild(c: Box) {
    this.children.push(c)
    return c
  }
  append(...cs: Box[]) {
    this.children.push(...cs)
  }
  setAttribute(name: string, value: string) {
    this.attrs[name] = value
  }
  set textContent(t: string) {
    this.text = t
    this.children = []
  }
  get textContent(): string {
    return this.children.length ? this.children.map((c) => c.textContent).join('') : this.text
  }
  /** Every element under it, in order. */
  all(): Box[] {
    return this.children.flatMap((c) => [c, ...c.all()])
  }
  find(cls: string) {
    return this.all().filter((c) => (c.className || c.attrs.class || '').split(' ').includes(cls))
  }
}

/** The picture drawn into a box of `kind`, and its frame at beat `beat` of the loop (with reduced
 * motion, the still frame): the box, what the frame returned, and the times kit.js's mountAll ran. */
function drawn(kind: 'wallet' | 'safe', opts: { beat?: number; reduced?: boolean; kit?: boolean } = {}) {
  const got: { mount?: (el: Box) => void; frame?: (t: number) => unknown } = {}
  const mounted: Box[] = []
  const WLV = {
    register: (_: string, fn: (el: Box) => void) => (got.mount = fn),
    reduced: () => !!opts.reduced,
    loop: (_: Box, fn: (t: number) => unknown) => (got.frame = fn),
    ...(opts.kit !== false && { mountAll: (root: Box) => mounted.push(root) }),
  }
  const document = {
    createElement: (tag: string) => new Box(tag),
    createElementNS: (_: string, tag: string) => new Box(tag),
    createTextNode: (t: string) => Object.assign(new Box('#text'), { text: t }),
  }
  new Function('window', 'document', read('../../design/visuals/intro.js'))({ WLV }, document)
  const box = new Box('div')
  box.className = `intro-pic intro-pic--${kind}`
  box.dataset = kind === 'safe' ? { signer: signerLabel } : {}
  got.mount!(box)
  const next = got.frame!((opts.beat ?? 0) * 0.34 + 0.01)
  return { box, next, mounted }
}

/** A pulse's cells: each character and its ink. */
const cells = (art: Box) => art.children.filter((c) => c.tag === 'span').map((s) => [s.text, s.className])

describe('the intro’s picture (V-43), A3', () => {
  it('draws the wallet: your wallet and the new one on two plates, linked by Send', () => {
    const { box } = drawn('wallet')
    expect(box.children.map((c) => c.className)).toEqual(['intro-pic__plate', 'intro-pic__send', 'intro-pic__plate intro-pic__plate--new'])
    const [from, send, to] = box.children
    expect([...from.find('intro-pic__title'), ...from.find('intro-pic__sub')].map((c) => c.textContent)).toEqual(['Your wallet', 'Stays untouched'])
    expect([...to.find('intro-pic__title'), ...to.find('intro-pic__sub')].map((c) => c.textContent)).toEqual(['Winterlock', 'New wallet'])
    expect(send.find('intro-pic__send-word')[0].textContent).toBe('Send')
    // your wallet in dotted characters, 19 by 9, framed in dots
    const glyph = from.find('intro-pic__glyph')[0].textContent.split('\n')
    expect(glyph).toHaveLength(9)
    expect(new Set(glyph.map((r) => r.length))).toEqual(new Set([19]))
    expect(glyph[0]).toBe('· · · · · · · · · ·')
    expect(glyph.at(-1)).toBe(glyph[0])
    // the new wallet: the turning mark (V-42) small, as on the panel over Home
    const mark = to.find('intro-pic__mark')[0]
    expect(mark.className).toBe('hero-mark intro-pic__mark')
    expect(mark.dataset.v).toBe('V-42')
    const markRule = ruleIn(css, '.intro-pic__mark')
    expect(markRule).toContain('--turn-char: var(--mark-ready-char);')
    expect(markRule).toContain('width: var(--mark-ready);')
    expect([px('--mark-ready'), px('--mark-ready-char')]).toEqual([72, 3])
    expect(ruleIn(css, '.intro-pic--wallet')).toContain('grid-template-columns: minmax(0, 1fr) auto minmax(0, 1fr);')
    expect(ruleIn(css, '.intro-pic__plate--new')).toContain('border-top: var(--rule-w-strong) solid var(--state-amber);')
  })

  it('mounts the turning mark it draws once it is in the page, and draws without kit.js’s mountAll', () => {
    const { box, mounted } = drawn('wallet')
    expect(mounted).toEqual([box])
    expect(drawn('safe').mounted).toEqual([])
    const bare = drawn('wallet', { kit: false })
    expect(bare.box.find('intro-pic__mark')).toHaveLength(1)
  })

  it('draws the Safe: Safe and Signers over three signers’ bands and a dashed place for a fourth, never Safe’s logo', () => {
    const { box } = drawn('safe')
    expect(box.children.map((c) => c.className)).toEqual(['intro-pic__box', 'intro-pic__under', 'intro-pic__chip'])
    expect([...box.find('intro-pic__name'), ...box.find('intro-pic__role')].map((c) => c.textContent)).toEqual(['Safe', 'Signers'])
    const bandsBox = box.find('intro-pic__bands')[0]
    const bands = bandsBox.textContent.split('\n')
    expect(bands).toHaveLength(6)
    expect(Math.max(...bands.map((r) => r.length))).toBe(62)
    for (const [r, row] of bands.entries()) {
      // three bands, shaded snow to violet, leaning as the slant does
      expect(row.match(/#{2,3}%{2,3}\*\*\+\+=-:/g), row).toHaveLength(3)
      if (r) expect(row.indexOf('#')).toBeLessThanOrEqual(bands[r - 1].indexOf('#'))
    }
    expect(bands[0].indexOf('#') - bands[5].indexOf('#')).toBe(3)
    expect(bands[0].trimEnd().endsWith('- - - - - -')).toBe(true)
    expect(bands[1].trimEnd().endsWith('| · · · · |')).toBe(true)
    expect(new Set(bandsBox.children.map((c) => c.className).filter(Boolean))).toEqual(new Set(['g-i', 'g-f', 'g-v', 'g-a', 'g-r']))
    // the chip: the brand mark's own paths, from kit.js, and the page's label
    const chip = box.children[2]
    expect(chip.textContent).toBe(signerLabel)
    const svg = chip.find('intro-pic__chip-mark')[0]
    expect(svg.tag).toBe('svg')
    expect(svg.attrs.viewBox).toBe('0 0 32 32')
    const path = (name: string) => kit.match(new RegExp(`const ${name} = "([^"]+)"`))![1]
    expect(svg.children.map((p) => [p.attrs.class, p.attrs.d])).toEqual([
      ['mark__ink', path('MARK_INK')],
      ['mark__light', path('MARK_LIGHT')],
    ])
  })

  it('rises from the chip under the empty place: the bands’ cells under the box, the pulse centred in the place’s lowest row', () => {
    const { box } = drawn('safe')
    const bands = box.find('intro-pic__bands')[0].textContent.split('\n')
    const lowest = bands.at(-1)!
    // the place's lowest row, 11 cells from cell 48 of the 62, as the CSS sets the columns under it
    expect(lowest.indexOf('- - - - - -')).toBe(48)
    const under = ruleIn(css, '.intro-pic__under')
    expect(under).toContain('grid-template-columns: 48ch 11ch;')
    expect(under).toContain('width: 62ch;')
    expect(under).toContain('font-size: var(--text-glyph-fine);')
    expect(ruleIn(css, '.intro-pic__bands')).toContain('font-size: var(--text-glyph-fine);')
    expect(ruleIn(css, '.intro-pic__rise')).toMatch(/grid-column: 2;\n {2}justify-self: center;/)
    expect(box.children[1].children.map((c) => c.className)).toEqual(['intro-pic__art intro-pic__rise'])
    expect(ruleIn(css, '.intro-pic__chip')).toContain('align-self: flex-end;')
  })

  it('pulses on the 0.34 s beat, a loop of 20 beats, 6.8 s, and rests between; a cell changes at most once a beat', () => {
    const send = (beat: number) => cells(drawn('wallet', { beat }).box.find('intro-pic__pulse')[0])
    expect(send(0)).toEqual([['*', 'g-a'], ['·', 'g-m'], ['·', 'g-m'], ['·', 'g-m'], ['>', 'g-f']])
    expect(send(3).map((c) => c[0]).join('')).toBe('···*>')
    for (const beat of [4, 5, 19]) expect(send(beat), `beat ${beat}`).toEqual([['·', 'g-m'], ['·', 'g-m'], ['·', 'g-m'], ['·', 'g-m'], ['>', 'g-a']])
    expect(send(20)).toEqual(send(0))
    const rise = (beat: number) => cells(drawn('safe', { beat }).box.find('intro-pic__rise')[0])
    expect(rise(0)).toEqual([['^', 'g-f'], ['·', 'g-m'], [':', 'g-a']])
    expect(rise(1)).toEqual([['^', 'g-f'], [':', 'g-a'], ['·', 'g-m']])
    for (const beat of [2, 3, 19]) expect(rise(beat), `beat ${beat}`).toEqual([['^', 'g-a'], ['·', 'g-m'], ['·', 'g-m']])
    expect(rise(20)).toEqual(rise(0))
    expect(20 * 0.34).toBeGreaterThanOrEqual(6)
    // each frame sleeps until the next beat
    for (const beat of [0, 7]) expect(drawn('wallet', { beat }).next).toBeCloseTo(0.33, 2)
    expect(1 / 0.34).toBeLessThan(3)
  })

  it('stays on its still frame with reduced motion', () => {
    const wallet = drawn('wallet', { reduced: true })
    expect(wallet.next).toBe(false)
    expect(cells(wallet.box.find('intro-pic__pulse')[0])).toEqual([['·', 'g-m'], ['*', 'g-a'], ['·', 'g-m'], ['·', 'g-m'], ['>', 'g-f']])
    const safe = drawn('safe', { reduced: true })
    expect(safe.next).toBe(false)
    expect(cells(safe.box.find('intro-pic__rise')[0])).toEqual([['^', 'g-f'], ['·', 'g-m'], [':', 'g-a']])
  })

  it('is decoration a screen reader skips', () => {
    // kit.js hides every visual it mounts, the picture's words and the turning mark in it too
    expect(kit).toMatch(/querySelectorAll\("\[data-v\]"\)\.forEach\(\(el\) => \{[^}]*el\.setAttribute\("aria-hidden", "true"\);/)
  })

  it('takes its values from the tokens alone, and gives the plates and the box less side space at 320 px', () => {
    const at = css.indexOf('\n.intro-pic {')
    const section = css.slice(at, css.indexOf('/* ====', at))
    // no colour and no length of its own: only var()s, cells (ch) of the characters, and the
    // container's width
    const values = section.replace(/\/\*[\s\S]*?\*\//g, '').replace('@container (width <= 18rem)', '')
    expect(values).not.toMatch(/#[0-9a-fA-F]{3,8}\b|\d(px|rem|em)\b/)
    expect(section).toMatch(/@container \(width <= 18rem\) \{\n {2}\.intro-pic__plate,\n {2}\.intro-pic__box \{\n {4}padding-inline: var\(--space-2\);/)
    // 18rem is Chrome's side panel less its sides: 320 - 2 × 16
    expect(18 * 16).toBe(px('--panel-narrow') - 2 * px('--screen-side'))
    expect(ruleIn(css, '.intro-pic')).toContain('container-type: inline-size;')
    // the bands, 62 cells of DM Mono at 7 px, fit the box's room there with 8 px at its sides
    expect(62 * 0.6 * px('--text-glyph-fine')).toBeLessThanOrEqual(18 * 16 - 2 * px('--rule-w') - 2 * px('--space-2'))
    expect(62 * 0.6 * px('--text-glyph-fine')).toBeGreaterThan(18 * 16 - 2 * px('--rule-w') - 2 * px('--space-4'))
  })

  it('keeps the drawn picture’s height before the script draws, and both intros fit 320 × 600 and 360 × 600', () => {
    // the wallet: the new plate, its amber top, the mark, the title and the line under it
    const plate = px('--rule-w-strong') + px('--rule-w') + 2 * px('--space-4') + px('--mark-ready') + 2 * px('--space-2') + (px('--text-label') + px('--text-small')) * unitless('--leading-tight')
    expect(minHeight('.intro-pic--wallet')).toBeCloseTo(plate)
    expect(plate).toBeCloseTo(156.9)
    // the Safe: its box (the top row and 6 rows of bands), the pulse's 3 rows, the chip
    const safeBox = 2 * px('--rule-w') + 3 * px('--space-4') + 2 * px('--space-1') + (px('--text-body') + 6 * px('--text-glyph-fine')) * unitless('--leading-tight')
    const chip = 2 * px('--rule-w') + 2 * px('--space-2') + px('--space-4')
    const safe = safeBox + px('--space-1') + px('--space-1') + 3 * px('--text-label') + px('--space-1') + chip
    expect(minHeight('.intro-pic--safe')).toBeCloseTo(safe)
    expect(safe).toBeCloseTo(217.6)
    const styles = read('../src/styles.css')
    // the foot at the panel's foot; only the Safe's picture takes room above it
    expect(styles).toMatch(/\n\.body > \.intro-pic--safe:first-child,\n\.intro__lines \+ \.screen-foot \{\n {2}margin-top: auto;\n\}/)
    expect(ruleIn(styles, '.body:has(> .intro-pic)')).toContain('gap: var(--space-7);')
    expect(ruleIn(styles, '.body:has(> .intro-pic--wallet)')).toContain('padding-top: var(--space-7);')
    expect(styles).toMatch(/\n\.intro__lines \{\n {2}margin-bottom: calc\(var\(--space-4\) - var\(--space-7\)\);\n\}/)
    // top to bottom: the bar, the body's top, the picture, the gap, three lines 8 px apart in `rows`
    // rows, at least 16 px, the foot with Create wallet
    const bar = px('--screen-bar-h') + px('--rule-w')
    const lines = (rows: number) => rows * px('--text-body') * unitless('--leading-body') + 2 * px('--space-2')
    const foot = px('--rule-w') + 2 * px('--space-3') + px('--action-disc')
    const height = (top: number, picture: number, rows: number) => bar + top + picture + px('--space-7') + lines(rows) + px('--space-4') + foot
    // the rows as Chrome sets the lines in 288 px (320) and 328 px (360): the wallet's 2, 1, 2 at
    // both; the Safe's 2, 2, 1 and 2, 1, 1
    expect(height(px('--space-7'), plate, 5)).toBeCloseTo(504.7, 1)
    expect(height(px('--space-4'), safe, 5)).toBeCloseTo(553.4, 1)
    expect(height(px('--space-4'), safe, 4)).toBeCloseTo(528.4, 1)
    for (const h of [height(px('--space-7'), plate, 5), height(px('--space-4'), safe, 5), height(px('--space-4'), safe, 4)]) expect(h).toBeLessThanOrEqual(600)
  })

  it('sets the intro’s words 16 px from the panel’s edges, a step of 4 and 8 px, as every screen’s, with no rule of its own', () => {
    const styles = read('../src/styles.css')
    // the intro's own rule sets its gap only, no side space
    expect(ruleIn(styles, '.body:has(> .intro-pic)')).not.toMatch(/padding|margin/)
    expect(styles).not.toMatch(/\.body:has\(> \.intro-pic\) > \.screen-foot/)
    expect(ruleIn(styles, '.body')).toContain('padding: var(--space-4) var(--screen-side);')
    expect(ruleIn(styles, '.body .screen-foot')).toContain('margin-inline: calc(-1 * var(--screen-side));')
    expect(px('--screen-side')).toBe(16)
    expect(px('--screen-side') % 8).toBe(0)
    expect(px('--screen-side-wide')).toBe(20)
  })
})
