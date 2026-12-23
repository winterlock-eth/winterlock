// The top bar, from Max's notes of 16 Dec (design/components.css, 9, 27 and 44): it sticks on every
// screen, a note inside a dialog (the bar menu's Feedback) no longer unsticking it, over the
// screen's flow, the page's scroll padding at the top its height (ui.tsx, stuckPadding); the
// switcher's two lines a step smaller; the address line one copy target, a button of its own laid
// over the toggle's second line (screens/switcher.tsx, CopyAddress); the menu control two stacked
// bars (ui.tsx, BarMenu).

import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { FeedbackDialog } from '../src/feedback'
import { COPY_TEXTS, accountLines } from '../src/lib/account-menu'
import { STATES } from '../src/play/states'
import { CopyAddress, Who } from '../src/screens/switcher'
import { BAR_TEXTS, stuckPadding } from '../src/ui'
import { randAddress } from './helpers'

const read = (path: string) => readFileSync(new URL(path, import.meta.url), 'utf8')
const css = read('../../design/components.css')
const sprite = read('../../design/icons.svg')

/** A rule of the design system's copy, its declarations. */
const rule = (selector: string) => {
  const at = css.indexOf(`\n${selector} {`)
  expect(at, selector).toBeGreaterThan(-1)
  return css.slice(at, css.indexOf('}', at))
}
const zOf = (selector: string) => Number(rule(selector).match(/z-index: (\d+);/)![1])

/** A component's tree with every function component called; the elements whose class list has
 * `c`; an element's children; its text. Nothing here renders preact. */
type Node = { type: unknown; props: Record<string, unknown> & { children?: unknown; class?: string } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, c: string): Node[] => [...(isNode(n) && String(n.props.class ?? '').split(' ').includes(c) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, c))]
const byType = (n: unknown, t: string): Node[] => [...(isNode(n) && n.type === t ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => byType(x, t))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))

describe('the bar sticks (Max: “make the top bar with the address frozen”)', () => {
  it('on every screen: a note unsticks it only outside a dialog, and the Feedback dialog in the bar’s menu holds its note inside the dialog', () => {
    expect(rule('.screen-bar--sticky')).toMatch(/position: sticky;\s+top: 0;/)
    expect(rule('.screen-bar--sticky:has(.note:not(dialog .note, .bar-sheet .note))')).toContain('position: relative;')
    // the rule that matched every bar from 14 Dec, through the dialog's note, is gone
    expect(css).not.toContain('\n.screen-bar--sticky:has(.note) {')
    const dialog = expand(FeedbackDialog({ dialog: { current: null } }))
    expect((dialog as Node).type).toBe('dialog')
    expect(find(dialog, 'note').length).toBeGreaterThan(0)
    // the dialog stands in the bar, in its menu's anchor, on every screen
    const ui = read('../src/ui.tsx')
    expect(ui).toContain('<div ref={bar} class="screen-bar screen-bar--sticky stratum--night stratum--grain">')
    expect(ui).toContain('<FeedbackDialog dialog={dialog} />')
  })

  it('over the screen’s flow, Activity’s network logos and the sticky foot going under it; on its own ground, with no rule under it', () => {
    expect(zOf('.screen-bar--sticky')).toBeGreaterThan(zOf('.activity-art__net'))
    expect(zOf('.screen-bar--sticky')).toBeGreaterThan(zOf('.screen-foot'))
    expect(rule('.screen-bar')).toContain('background: var(--surface);')
    // no rule in its box on night (17 Dec): a transparent one showed a line 1 px darker at its foot
    expect(rule('.screen-bar.stratum--night')).toContain('border-bottom-width: 0;')
  })

  it('the page’s scroll padding at the top is the stuck bar’s height, so focus never lands behind it; none while it scrolls away; a hidden screen’s leaves the shown one’s', () => {
    expect(rule('html:has(.screen-bar--sticky)')).toContain('scroll-padding-top: var(--screen-bar-stuck, 0);')
    expect(stuckPadding({ offsetHeight: 56 }, 'sticky')).toBe('56px')
    expect(stuckPadding({ offsetHeight: 140 }, 'relative')).toBe('0px')
    expect(stuckPadding({ offsetHeight: 0 }, 'sticky')).toBeNull()
    expect(read('../src/ui.tsx')).toContain("document.documentElement.style.setProperty('--screen-bar-stuck', pad)")
    // while the board's dock holds the window's foot, the pages scroll in their own box: its padding too
    const styles = read('../src/styles.css')
    const pages = styles.slice(styles.indexOf('\n  .with-dock .dock-pages {'))
    expect(pages.slice(0, pages.indexOf('}'))).toMatch(/overflow-y: auto;\s+scroll-padding-top: var\(--screen-bar-stuck, 0\);/)
  })
})

describe('the switcher’s two lines a step smaller (Max: “reduce the font size of the wallet name and address on top”)', () => {
  it('the name at the body’s size in the display face, the short address at the mono size in DM Mono, line 2’s words at the small size', () => {
    const name = rule('.switcher__name')
    expect(name).toContain('font-family: var(--font-display);')
    expect(name).toContain('font-size: var(--text-body);')
    expect(rule('.switcher__meta')).toContain('font-size: var(--text-small);')
    const short = rule('.addr-short')
    expect(short).toContain('font-family: var(--font-mono);')
    expect(short).toContain('font-size: var(--text-mono);')
    // 13 Dec's step up on the toggle is gone
    expect(css).not.toContain('\n.switcher__toggle .switcher__meta {')
    expect(css).not.toContain('\n.switcher__toggle .addr-short {')
  })
})

describe('the address line one copy target (“make the clickable part of the copy address to the entire address … one block”)', () => {
  const owner = randAddress()
  const safe = randAddress()
  const lines = accountLines({ chain: 11155111, safe }, owner)
  const short = `${safe.slice(0, 8)}…${safe.slice(-6)}`

  it('the toggle holds no second line of its own, only its words for a screen reader, so it reads as before; a row of the menu keeps its line', () => {
    const who = (copy?: boolean) => expand(Who({ lines, address: safe, title: 'switcher__name', chevron: true, copy }))
    expect(find(who(true), 'switcher__meta')).toHaveLength(0)
    expect(text(find(who(true), 'sr-only')[0])).toBe(`Sepolia · ${short}`)
    expect(text(who(true))).toBe(text(who()))
    expect(text(find(who(), 'switcher__meta')[0])).toBe(`Sepolia · ${short}`)
    expect(css).not.toContain('switcher__copy-room')
  })

  it('one button named “Copy address” over the networks’ logos, the short address and the copy icon; copied, the check in the icon’s place and “Copied” said', () => {
    const copy = () => {}
    const at = (done: boolean) => {
      const tree = expand(CopyAddress({ address: safe, chains: [11155111], done, copy }))
      const [button] = byType(tree, 'button')
      return { button, parts: kids(button) as Node[], use: byType(button, 'use')[0], said: text(find(tree, 'sr-only')[0]) }
    }
    const rest = at(false)
    expect(rest.button.props).toMatchObject({ type: 'button', class: 'switcher__meta switcher__copy', 'aria-label': 'Copy address', title: 'Copy address', 'data-testid': 'switcher-copy', 'data-value': safe, onClick: copy })
    expect(COPY_TEXTS.copy).toBe('Copy address')
    expect(rest.parts.map((p) => p.props.class ?? p.props['data-testid'])).toEqual(['net-mark net-mark--sepolia', 'switcher-address', 'switcher__copy-icon'])
    expect(text(rest.parts[1])).toBe(short)
    expect(String(rest.use.props.href)).toMatch(/#addr-copy$/)
    expect(rest.said).toBe('')
    const done = at(true)
    expect(done.button.props.class).toBe('switcher__meta switcher__copy is-done')
    expect(done.button.props['aria-label']).toBe('Copy address')
    expect(String(done.use.props.href)).toMatch(/#state-yes$/)
    expect(text(done.parts[1])).toBe(short)
    expect(done.said).toBe('Copied')
  })

  it('beside the toggle, never in it, after the menu so Tab reaches the open menu first; the toggle keeps its room where it names an account', () => {
    const src = read('../src/screens/switcher.tsx')
    const toggleEnd = src.indexOf('</button>', src.indexOf('switcher__toggle--copy'))
    const menu = src.indexOf('data-testid="safe-menu"')
    const copy = src.indexOf('<AddressCopy key={shown.safe}')
    expect(src).toContain("class={`switcher__toggle${shown ? ' switcher__toggle--copy' : ''}`}")
    expect(toggleEnd).toBeGreaterThan(-1)
    expect(menu).toBeGreaterThan(toggleEnd)
    expect(copy).toBeGreaterThan(menu)
    expect(src).toContain('chains={lines(shown, shownOn).chains}')
  })

  it('in the design copy: one grid cell, the copy over the toggle’s last 24 px where its line stood, one tint on hover and focus, the check in amber; no anchor positioning', () => {
    expect(sprite).toContain('<symbol id="addr-copy" viewBox="0 0 24 24">')
    expect(rule('.switcher')).toMatch(/display: grid;\s+grid-template-columns: minmax\(0, 1fr\);/)
    expect(rule('.switcher__toggle')).toContain('grid-area: 1 / 1;')
    // the toggle keeps the copy's 24 px under the name, so the picture stays centred on the two lines
    expect(rule('.switcher__toggle--copy')).toContain('padding-block-end: 0;')
    expect(rule('.switcher__toggle--copy .switcher__who')).toContain('padding-block-end: var(--space-6);')
    const button = rule('.switcher__copy')
    for (const d of ['grid-area: 1 / 1;', 'align-self: end;', 'justify-self: start;', 'height: var(--space-6);', 'margin-inline-start: calc(var(--space-2) + var(--picture) + var(--space-1));', 'padding: 0 var(--space-1);', 'background: transparent;']) expect(button).toContain(d)
    // its words where the toggle's line stood: the toggle's side space, the picture, 8 px, less its own 4 px
    expect(rule('.switcher__toggle')).toContain('padding: var(--space-1) var(--space-2);')
    expect(rule('.switcher__toggle')).toContain('gap: var(--space-2);')
    expect(rule('.screen-bar > .switcher .switcher__copy')).toContain('margin-inline-start: calc(var(--screen-side) + var(--picture) + var(--space-1));')
    expect(css).toMatch(/\n {2}\.screen-bar > \.switcher \.switcher__copy \{\s+margin-inline-start: calc\(var\(--screen-side-wide\) \+ var\(--picture\) \+ var\(--space-1\)\);/)
    const lit = rule('.switcher__copy:is(:hover, :focus-visible:is(:root[data-input="keys"] *), :active, .is-hover, .is-focus, .is-pressed)')
    expect(lit).toContain('background: var(--tint-hover);')
    expect(lit).toContain('color: var(--text-main);')
    // the address takes the button's ink, so the block brightens as one; at rest the line's muted ink
    expect(rule('.switcher__copy .addr-short')).toContain('color: inherit;')
    expect(rule('.switcher__meta')).toContain('color: var(--text-muted);')
    const icon = rule('.switcher__copy-icon')
    for (const d of ['width: 1em;', 'height: 1em;', 'margin-inline-start: var(--space-1);', 'font-size: var(--text-mono);']) expect(icon).toContain(d)
    // with the line's 4 px gap, 8 px after the address
    expect(rule('.switcher__meta')).toContain('gap: var(--space-1);')
    expect(rule('.switcher__copy.is-done .switcher__copy-icon')).toContain('color: var(--text-amber);')
    expect(css).not.toMatch(/anchor-name|position-anchor|anchor\(/)
  })
})

describe('the menu control two stacked bars (“two stacked”)', () => {
  it('nav-menu-2 on every screen’s bar, named “Menu”, its 44 px target; the setting and the upright bars gone', () => {
    const ui = read('../src/ui.tsx')
    expect(ui).toContain('<Menu label={BAR_TEXTS.menu} icon="nav-menu-2" ')
    expect(BAR_TEXTS.menu).toBe('Menu')
    expect(ui).not.toContain('bar:menuIcon')
    const symbol = (id: string) => sprite.match(new RegExp(`<symbol id="${id}" viewBox="0 0 24 24">([\\s\\S]*?)</symbol>`))?.[1]
    expect(symbol('nav-menu-2')).toMatch(/d="M3 8h18M3 16h18"[^>]*stroke-width="3"/)
    expect(symbol('nav-menu-2v')).toBeUndefined()
    const target = rule('.menu-button')
    expect(target).toContain('min-width: var(--target);')
    expect(target).toContain('min-height: var(--target);')
  })

  it('a play state of the bar on the team Safe’s Home, and the bar stuck over a long Home; the three drawings’ states gone', () => {
    expect(STATES.find((x) => x.id === 'bar-copy')).toMatchObject({ route: '/' })
    for (const gone of ['bar-menu-three', 'bar-menu-stacked', 'bar-menu-upright']) expect(STATES.find((x) => x.id === gone)).toBeUndefined()
    const sticky = STATES.find((x) => x.id === 'bar-sticky')!
    expect(sticky).toMatchObject({ route: '/' })
    expect(sticky.then).toBeTypeOf('function')
  })
})
