// The intro before the password (src/screens/intro.tsx): which routes show it, where its Back and
// Next go, where the password's Back goes after it, and the step bar the password keeps. The routes
// are the welcome's (src/screens/onboarding.tsx): create, wallet and safe under /setup/start/. Then
// its picture (V-43), where it stands, and its side space.

import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { TEXTS, introAt, introWays, passwordBack, passwordFirst } from '../src/screens/intro'
import { passwordSteps } from '../src/screens/setup'

const start = (intent: string) => `/setup/start/${intent}`

describe('the intro before the password', () => {
  it('"I have a wallet" and "I have a Safe" open on the intro, not on the password', () => {
    expect(introAt(start('wallet'))).toBe('wallet')
    expect(introAt(start('safe'))).toBe('safe')
    expect(passwordFirst(start('wallet'))).toBe(false)
    expect(passwordFirst(start('safe'))).toBe(false)
  })

  it('"Create a new wallet" goes straight to the password, as do More options and the rest of the setup', () => {
    for (const path of [start('create'), '/setup/device/phone', '/setup/device/companion', '/setup', '/setup/key', start('wallet') + '/next', start('safe') + '/next']) {
      expect(introAt(path)).toBeNull()
      expect(passwordFirst(path)).toBe(true)
    }
    for (const path of ['/', '/settings', '/install']) {
      expect(introAt(path)).toBeNull()
      expect(passwordFirst(path)).toBe(false)
    }
  })

  it('Back goes to the welcome, Next on to the password, and the password’s Back to the intro', () => {
    for (const kind of ['wallet', 'safe'] as const) {
      const { back, next } = introWays(kind)
      expect(back).toBe('/')
      expect(next).toBe(`${start(kind)}/next`)
      expect(introAt(next)).toBeNull()
      expect(passwordFirst(next)).toBe(true)
      expect(passwordBack(next)).toBe(start(kind))
      expect(introAt(passwordBack(next))).toBe(kind)
    }
    for (const path of [start('create'), '/setup/device/browser', '/setup', undefined]) expect(passwordBack(path)).toBe('/')
  })

  it('the intro is no step: the password stays step 1 of the setup, which ends as the choice does', () => {
    const wallet = passwordSteps(introWays('wallet').next)
    const safe = passwordSteps(introWays('safe').next)
    expect(wallet).toEqual(passwordSteps(start('wallet')))
    expect(safe).toEqual(passwordSteps(start('safe')))
    expect(wallet.at).toBe(0)
    expect(wallet.steps[0]).toBe('Choose a password')
    expect(wallet.steps.at(-1)).toBe('Move your funds in')
    expect(safe.steps.at(-1)).toBe('Join your Safe')
    expect(passwordSteps(start('create')).steps).toHaveLength(wallet.steps.length)
  })

  it('its words claim nothing stronger than hash-based keys', () => {
    const words = JSON.stringify(TEXTS)
    expect(words).toContain('hash-based keys')
    expect(words).not.toMatch(/quantum-proof|audited|swap|protect/i)
  })
})

// The picture (V-43), read from the design system's copy (design/): intro.js run on a stand-in of
// the page, its box's CSS and the tokens it sizes by, and where the intro sets it and its side space
// in src/styles.css.
const read = (path: string) => readFileSync(new URL(path, import.meta.url), 'utf8')
const tokens = read('../../design/tokens.css')
const css = read('../../design/components.css')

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
/** The wallet's picture's height: its icons' 22 small rows and the column's 4 mono rows. */
const pictureHeight = () => (22 * px('--text-glyph-fine') + 4 * px('--text-mono')) * unitless('--leading-tight')

/** An element of the stand-in page: its class, its text, its children. */
class Box {
  className = ''
  dataset: Record<string, string> = {}
  children: Box[] = []
  text = ''
  classList = { contains: (c: string) => this.className.split(' ').includes(c) }
  appendChild(c: Box) {
    this.children.push(c)
    return c
  }
  append(...cs: Box[]) {
    this.children.push(...cs)
  }
  set textContent(t: string) {
    this.text = t
    this.children = []
  }
  get textContent(): string {
    return this.children.length ? this.children.map((c) => c.textContent).join('') : this.text
  }
}

/** The picture drawn into a box of `kind`: its parts at beat `beat` of the loop, each a class and
 * its rows, the light's cells marked by `g-a`. */
function drawn(kind: 'wallet' | 'safe', beat = 0) {
  const got: { mount?: (el: Box) => void; frame?: (t: number) => unknown } = {}
  const WLV = { register: (_: string, fn: (el: Box) => void) => (got.mount = fn), reduced: () => false, loop: (_: Box, fn: (t: number) => unknown) => (got.frame = fn) }
  const document = {
    createElement: () => new Box(),
    createTextNode: (t: string) => Object.assign(new Box(), { text: t }),
  }
  new Function('window', 'document', read('../../design/visuals/intro.js'))({ WLV }, document)
  const box = new Box()
  box.className = `intro-pic intro-pic--${kind}`
  box.dataset = kind === 'safe' ? { signer: TEXTS.safe.signer } : {}
  got.mount!(box)
  got.frame!(beat * 0.34 + 0.01)
  return box.children.map((c) => ({
    cls: c.className,
    rows: c.textContent.split('\n'),
    lit: c.children.filter((s) => s.className === 'g-a').length,
  }))
}

describe('the intro’s picture (V-43)', () => {
  it('draws the wallet with no words, its icons in one centred column', () => {
    const parts = drawn('wallet')
    expect(parts.map((p) => p.cls)).toEqual(['intro-pic__art intro-pic__wallet', 'intro-pic__art intro-pic__flow', 'intro-pic__art intro-pic__mark'])
    expect(parts.flatMap((p) => p.rows).join('')).not.toMatch(/[A-Za-z]{2}/)
    const wallet = ruleIn(css, '.intro-pic--wallet')
    expect(wallet).toContain('grid-template-columns: max-content;')
    expect(wallet).toContain('justify-items: center;')
    expect(ruleIn(css, '.intro-pic__label')).not.toContain('grid-column')
  })

  it('is decoration a screen reader skips, the lines saying what it shows', () => {
    // kit.js hides every visual it mounts, so the titles were never read either
    expect(read('../../design/visuals/kit.js')).toMatch(/querySelectorAll\("\[data-v\]"\)\.forEach\(\(el\) => \{[^}]*el\.setAttribute\("aria-hidden", "true"\);/)
    const lines = TEXTS.wallet.lines.join(' ')
    expect(lines).toContain('new wallet')
    expect(lines).toContain('your wallet now')
  })

  it('draws its icons in the small characters, and the column of funds, which moves, at the mono size as before', () => {
    expect(px('--text-glyph-fine')).toBe(7)
    expect(px('--text-mono')).toBe(14)
    expect(ruleIn(css, '.intro-pic')).toContain('font-size: var(--text-mono);')
    expect(css).toMatch(/\n\.intro-pic__wallet,\n\.intro-pic__mark \{\n {2}font-size: var\(--text-glyph-fine\);/)
    const [wallet, flow, mark] = drawn('wallet')
    expect(flow.rows).toEqual(['$', '·', '·', 'v'])
    expect(wallet.rows).toHaveLength(8)
    expect(mark.rows).toHaveLength(14)
    // the box keeps the drawn picture's height before the script draws: 22 small rows, 4 mono rows
    expect(ruleIn(css, '.intro-pic--wallet')).toContain('min-height: calc((22 * var(--text-glyph-fine) + 4 * var(--text-mono)) * var(--leading-tight));')
    expect(wallet.rows.length + mark.rows.length).toBe(22)
    expect(pictureHeight()).toBeCloseTo(252)
  })

  it('draws a plain wallet: its outline, the fold along its top and its clasp with one snap, nothing more inside', () => {
    const wallet = drawn('wallet')[0].rows
    expect(new Set(wallet.map((r) => r.length))).toEqual(new Set([30]))
    expect(wallet[0]).toBe('.' + '-'.repeat(28) + '.')
    expect(wallet[1]).toBe('|' + '_'.repeat(28) + '|')
    expect(wallet.at(-1)).toBe("'" + '-'.repeat(28) + "'")
    // under the fold only the clasp's edges and its snap: no cards, no stitching
    const inside = wallet.slice(2, -1).map((r) => r.slice(1, -1)).join('')
    expect(inside.replace(/[ .'|o-]/g, '')).toBe('')
    expect(inside.split('o')).toHaveLength(2)
    expect(inside).not.toContain('. .')
  })

  it('draws the # mark in the brand mark’s shape: a column a unit of its 32, a row two, its bars two rows, its strokes at its lean', () => {
    const mark = drawn('wallet')[2].rows
    // 32 columns of the small characters are the 134.4 px the mark had in 16 at the mono size
    expect(32 * 0.6 * px('--text-glyph-fine')).toBeCloseTo(16 * 0.6 * px('--text-mono'))
    expect(new Set(mark.map((r) => r.length))).toEqual(new Set([30]))
    // the bars, 4 of its units: two whole rows each, edge to edge; a blank row either side
    for (const r of [3, 4, 9, 10]) expect(mark[r]).toBe('#'.repeat(30))
    for (const r of [2, 5, 8, 11]) expect(mark[r].trim()).toBe('')
    // the strokes: two in each of the other rows, leaning right as they go up, 0.331 across a unit
    // up: the left strokes' first "#" from the top row to the last, 13 rows or 26 units apart
    const first = (r: number) => mark[r].indexOf('#')
    for (const r of [0, 1, 6, 7, 12, 13]) expect(mark[r].match(/#+/g)).toHaveLength(2)
    for (const [a, b] of [[0, 1], [1, 6], [6, 7], [7, 12], [12, 13]]) expect(first(b)).toBeLessThan(first(a))
    expect(first(0) - first(13)).toBeGreaterThanOrEqual(Math.floor(0.331 * 26))
    expect(first(0) - first(13)).toBeLessThanOrEqual(Math.ceil(0.331 * 26))
  })

  it('lights the middle stroke on the right with hex as the funds arrive, and nothing else', () => {
    const still = drawn('wallet', 0)[2]
    const lit = drawn('wallet', 3)[2]
    expect(still.lit).toBe(11)
    expect(lit.lit).toBe(11)
    const changed = still.rows.flatMap((row, r) => [...row].flatMap((ch, c) => (ch === lit.rows[r][c] ? [] : [[r, c]])))
    expect(changed.length).toBeGreaterThan(0)
    // the right stroke of rows 6 and 7 starts after the row's last space
    const right = (row: string) => row.trimEnd().lastIndexOf(' ') + 1
    for (const [r, c] of changed) {
      expect([6, 7]).toContain(r)
      expect(c).toBeGreaterThanOrEqual(right(still.rows[r]))
      expect(lit.rows[r][c]).toMatch(/[0-9a-f]/)
    }
  })

  it('keeps the Safe’s picture at the mono size, its label laid in it beside the signer', () => {
    const parts = drawn('safe')
    expect(parts.map((p) => p.cls)).toEqual(['intro-pic__art', 'intro-pic__beside'])
    expect(parts[1].rows).toEqual([TEXTS.safe.signer])
    expect(parts[0].rows).toHaveLength(8)
    expect(ruleIn(css, '.intro-pic--safe')).toContain('min-height: calc(8em * var(--leading-tight));')
  })

  it('stands the wallet’s picture 28 px under the bar, the Safe’s in the middle, the lines 28 px under either, and fits 360 × 600', () => {
    const styles = read('../src/styles.css')
    // the foot at the panel's foot; only the Safe's picture takes room above it
    expect(styles).toMatch(/\n\.body > \.intro-pic--safe:first-child,\n\.intro__lines \+ \.screen-foot \{\n {2}margin-top: auto;\n\}/)
    expect(styles).not.toMatch(/\.intro-pic(--wallet)?:first-child/)
    // one gap for both intros, a step up from the wallet's 24 px and the Safe's 20 (the body's)
    expect(ruleIn(styles, '.body:has(> .intro-pic)')).toContain('gap: var(--space-7);')
    expect(px('--space-7')).toBe(28)
    expect(px('--space-7')).toBeGreaterThan(px('--space-6'))
    expect(ruleIn(styles, '.body')).toContain('gap: var(--space-5);')
    // air over the wallet's picture: the body's top as far as the lines stand under the picture,
    // where it was the body's 16 px; its own rule sets that alone
    const wallet = ruleIn(styles, '.body:has(> .intro-pic--wallet)')
    expect(wallet).toContain('padding-top: var(--space-7);')
    expect(wallet).not.toMatch(/gap|padding:|padding-inline|margin/)
    expect(ruleIn(styles, '.body')).toContain('padding: var(--space-4) var(--screen-side);')
    expect(px('--space-7')).toBeGreaterThan(px('--space-4'))
    // top to bottom: the bar, the body's top, the picture, the gap, the lines 8 px apart, the gap,
    // the foot with Next
    const bar = px('--screen-bar-h') + px('--rule-w')
    const lines = (n: number) => n * px('--text-body') * unitless('--leading-body') + px('--space-2')
    const foot = px('--rule-w') + 2 * px('--space-3') + px('--action-disc')
    const height = (top: number, picture: number, n: number) => bar + top + picture + px('--space-7') + lines(n) + px('--space-7') + foot
    // the wallet's four lines (478 and 380 px of Atkinson Hyperlegible Next at 16 px, in 328 px at
    // 360 and 288 in Chrome's 320 px side panel): 567 px with the picture 16 px under the bar, 559
    // with the 24 px gap
    expect(height(px('--space-7'), pictureHeight(), 4)).toBeCloseTo(578.84, 1)
    expect(height(px('--space-4'), pictureHeight(), 4)).toBeCloseTo(566.84, 1)
    // the Safe's 8 rows of 16.8 px and three lines (486 and 308 px) at 360, four at 320: 408 px with
    // the 20 px gap
    const safe = 8 * px('--text-mono') * unitless('--leading-tight')
    expect(height(px('--space-4'), safe, 3)).toBeCloseTo(424.28, 1)
    expect(height(px('--space-4'), safe, 4)).toBeCloseTo(449.24, 1)
    for (const h of [height(px('--space-7'), pictureHeight(), 4), height(px('--space-4'), safe, 3), height(px('--space-4'), safe, 4)]) expect(h).toBeLessThanOrEqual(600)
    // the Safe's picture, centred in the room left at 360 × 600, already stands far more than 28 px
    // under the bar: the body's 16 and half the room (its foot takes the other half)
    const safeTop = (n: number) => px('--space-4') + (600 - height(px('--space-4'), safe, n)) / 2
    expect(safeTop(3)).toBeCloseTo(103.86, 1)
    expect(safeTop(4)).toBeCloseTo(91.38, 1)
    expect(safeTop(4)).toBeGreaterThan(px('--space-7'))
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
