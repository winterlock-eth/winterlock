// The top bar, from Max's notes of 16 Dec (design/components.css, 9, 27 and 44): it sticks on every
// screen, a note inside a dialog (the bar menu's Feedback) no longer unsticking it, over the
// screen's flow, the page's scroll padding at the top its height (ui.tsx, stuckPadding); the
// switcher's two lines a step smaller; the short address's quiet copy, a button of its own beside
// the toggle (screens/switcher.tsx, CopyAddress); the menu control's three drawings, this
// browser's setting bar:menuIcon (ui.tsx, menuIconLook), each on a play state of its own.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { FeedbackDialog } from '../src/feedback'
import { TEXTS, accountLines } from '../src/lib/account-menu'
import { openDb, putSetting } from '../src/lib/db'
import { STATES } from '../src/play/states'
import { network, standIns } from '../src/play/world'
import { CopyAddress, Who } from '../src/screens/switcher'
import { MENU_ICONS, MENU_ICON_KEY, menuIconLook, stuckPadding } from '../src/ui'
import { freshDb, randAddress } from './helpers'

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
    expect(rule('.screen-bar--sticky:has(.note:not(dialog .note))')).toContain('position: relative;')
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
    expect(rule('.screen-bar.stratum--night')).toContain('border-bottom-color: transparent;')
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

describe('the short address’s copy (Max: “a small low priority look copy icon right next to it”)', () => {
  const owner = randAddress()
  const safe = randAddress()
  const lines = accountLines({ chain: 11155111, safe }, owner)

  it('its room right after the address on the toggle only, empty and hidden from a screen reader; the line reads as before', () => {
    const meta = (copy?: boolean) => find(expand(Who({ lines, address: safe, title: 'switcher__name', chevron: true, copy })), 'switcher__meta')[0]
    const parts = kids(meta(true)).filter(isNode)
    const room = parts.findIndex((p) => p.props.class === 'switcher__copy-room')
    expect(room).toBeGreaterThan(-1)
    expect(text(parts[room - 1])).toBe(`${safe.slice(0, 8)}…${safe.slice(-6)}`)
    expect(parts[room].props['aria-hidden']).toBe('true')
    expect(text(parts[room])).toBe('')
    expect(text(meta(true))).toBe(text(meta()))
    // a row of the menu has none
    expect(find(meta(), 'switcher__copy-room')).toHaveLength(0)
  })

  it('a quiet icon button of its own, named “Copy address”, the copy icon; copied, the check and “Copied” said', () => {
    const copy = () => {}
    const at = (done: boolean) => {
      const tree = expand(CopyAddress({ address: safe, done, copy }))
      const [button] = byType(tree, 'button')
      return { button, use: byType(button, 'use')[0], said: text(find(tree, 'sr-only')[0]) }
    }
    const rest = at(false)
    expect(rest.button.props).toMatchObject({ type: 'button', class: 'switcher__copy', 'aria-label': 'Copy address', title: 'Copy address', 'data-testid': 'switcher-copy', 'data-value': safe, onClick: copy })
    expect(TEXTS.copy).toBe('Copy address')
    expect(String(rest.use.props.href)).toMatch(/#addr-copy$/)
    expect(rest.said).toBe('')
    const done = at(true)
    expect(done.button.props.class).toBe('switcher__copy is-done')
    expect(String(done.use.props.href)).toMatch(/#state-yes$/)
    expect(done.said).toBe('Copied')
  })

  it('beside the toggle, never in it, after the menu so Tab reaches the open menu first', () => {
    const src = read('../src/screens/switcher.tsx')
    const toggleEnd = src.indexOf('</button>', src.indexOf('class="switcher__toggle"'))
    const menu = src.indexOf('data-testid="safe-menu"')
    const copy = src.indexOf('<AddressCopy key={shown.safe}')
    expect(toggleEnd).toBeGreaterThan(-1)
    expect(menu).toBeGreaterThan(toggleEnd)
    expect(copy).toBeGreaterThan(menu)
  })

  it('in the design copy: 8 px after the address, a 24 px target anchored over its room, muted, the check in amber; none without anchor positioning', () => {
    expect(sprite).toContain('<symbol id="addr-copy" viewBox="0 0 24 24">')
    const room = rule('.switcher__copy-room')
    for (const d of ['anchor-name: --switcher-copy;', 'width: 1em;', 'margin-inline-start: var(--space-1);', 'font-size: var(--text-mono);']) expect(room).toContain(d)
    // with the line's 4 px gap, 8 px: an item, not the address's own glyph
    expect(rule('.switcher__meta')).toContain('gap: var(--space-1);')
    const button = rule('.switcher__copy')
    for (const d of ['position: absolute;', 'position-anchor: --switcher-copy;', 'top: anchor(center);', 'left: anchor(center);', 'width: var(--space-6);', 'height: var(--space-6);', 'color: var(--text-muted);', 'background: transparent;']) expect(button).toContain(d)
    expect(rule('.switcher__copy.is-done')).toContain('color: var(--text-amber);')
    expect(rule('.switcher__copy-icon')).toMatch(/width: 1em;\s+height: 1em;/)
    expect(css).toMatch(/@supports not \(anchor-name: --switcher-copy\) \{\s+\.switcher__copy,\s+\.switcher__copy-room \{\s+display: none;/)
  })
})

describe('the menu control three ways (Max: “two bigger vertical line instead of three small ones”)', () => {
  it('three bars, two stacked or two upright, from the sprite, the two a stroke heavier', () => {
    expect(MENU_ICONS).toEqual({ three: 'nav-menu', stacked: 'nav-menu-2', upright: 'nav-menu-2v' })
    const symbol = (id: string) => sprite.match(new RegExp(`<symbol id="${id}" viewBox="0 0 24 24">([\\s\\S]*?)</symbol>`))![1]
    expect(symbol('nav-menu')).toContain('d="M4 6h16M4 12h16M4 18h16"')
    expect(symbol('nav-menu-2')).toMatch(/d="M3 8h18M3 16h18"[^>]*stroke-width="3"/)
    expect(symbol('nav-menu-2v')).toMatch(/d="M8 3v18M16 3v18"[^>]*stroke-width="3"/)
  })

  it('as this browser’s setting chooses, three bars where none is set or it is unknown', async () => {
    const { db } = await freshDb()
    expect(await menuIconLook(db)).toBe('three')
    for (const look of ['stacked', 'upright', 'three'] as const) {
      await putSetting(db, MENU_ICON_KEY, look)
      expect(await menuIconLook(db)).toBe(look)
    }
    for (const odd of ['four', 'toString', '']) {
      await putSetting(db, MENU_ICON_KEY, odd)
      expect(await menuIconLook(db)).toBe('three')
    }
  })

  it('a play state for each, on the team Safe’s Home; and the bar stuck over a long Home', async () => {
    for (const look of ['three', 'stacked', 'upright'] as const) {
      const s = STATES.find((x) => x.id === `bar-menu-${look}`)!
      expect(s.route).toBe('/')
      const w = standIns()
      network(w)
      const db = await openDb(new IDBFactory())
      await s.seed!(db, w)
      expect(await menuIconLook(db)).toBe(look)
    }
    const sticky = STATES.find((x) => x.id === 'bar-sticky')!
    expect(sticky).toMatchObject({ route: '/' })
    expect(sticky.then).toBeTypeOf('function')
  })
})
