// The account bar on top of every screen (Max's note of 16 Dec, Q162: "the current wallet stays on
// top as it does on home"; design/components.css, 9): wherever the switcher shows, the sticky bar's
// row is the switcher and the bar's menu, and the back control and the title stand under the row in
// the screen's head, the bar's last part, so they stick with it (Max, 17 Dec, Q171: "make the back
// button section stick on top"; Q168); the site bar on the home alone (Q194); the home unchanged; screens
// without the switcher (the local wallet's, a token's page, a Safe's check, a site's request) keep
// the back control and the title in the bar's row. Nothing here renders preact: Screen is called as a function, its contexts given
// by a stand-in for preact's hooks, its tree walked.

import { readFileSync } from 'node:fs'
import { Fragment } from 'preact'
import { afterEach, describe, expect, it, vi } from 'vitest'

const H = vi.hoisted(() => ({ contexts: new Map<unknown, unknown>() }))

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useLayoutEffect: () => {},
  useRef: (current: unknown) => ({ current }),
  useId: () => 'bar-id',
  useContext: (c: unknown) => (H.contexts.has(c) ? H.contexts.get(c) : null),
}))

import { HeaderAlerts, HeaderExtra, HeaderSheet, InBar, Screen, SiteSlot } from '../src/ui'

type Node = { type: unknown; props: Record<string, unknown> & { children?: unknown; class?: string } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat(Infinity).filter((c) => c !== undefined && c !== null && c !== false) : [])
const all = (n: unknown, ok: (n: Node) => boolean): Node[] => [...(isNode(n) && ok(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => all(x, ok))]
/** A node's children, a fragment's taken in its place. */
const parts = (n: unknown): Node[] => (kids(n) as Node[]).flatMap((c) => (isNode(c) && c.type === Fragment ? parts(c) : [c]))
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))

const SAFE = '0x00000000000000000000000000000000000000a1'
const switcher = { type: 'switcher-stand-in', props: {} }
const siteBar = { type: 'site-bar-stand-in', props: {} }
const alerts = { type: 'alerts-stand-in', props: {} }
const sheet = { type: 'sheet-stand-in', props: {} }

/** A screen at a route, with the switcher, the alerts and the site bar given, or none (the local
 * wallet's screens); its main element's parts. */
function screen(hash: string, props: Partial<Parameters<typeof Screen>[0]>, given = true, over?: unknown) {
  vi.stubGlobal('location', { hash })
  H.contexts = new Map<unknown, unknown>(given ? [[HeaderExtra, switcher], [HeaderAlerts, alerts], [SiteSlot, { bar: siteBar }]] : [])
  if (over) H.contexts.set(HeaderSheet, over)
  const tree = Screen({ title: 'Activity', children: 'body', ...props })
  const [main] = all(tree, (n) => n.type === 'main')
  const [bar] = all(main, classed('screen-bar'))
  const [row] = all(bar, classed('screen-bar__row'))
  return { main, bar, row, parts: parts(main), inRow: parts(row), head: all(main, classed('screen-head'))[0] }
}
const isBack = (n: Node) => classed('screen-bar__back')(n)
const h1 = (n: unknown) => all(n, (x) => x.type === 'h1')

afterEach(() => vi.unstubAllGlobals())

describe('the account bar on top, the title and back under it (Q162)', () => {
  const routes = ['activity', 'receive', 'send/token/native', 'owners', 'waiting', `tx/0x${'ab'.repeat(32)}`].map((r) => `#/safe/1/${SAFE}/${r}`)

  it('on every screen that shows the switcher: the bar’s row is the switcher and the menu, no back control and no title', () => {
    for (const hash of [...routes, '#/settings']) {
      const s = screen(hash, { back: `/safe/1/${SAFE}` })
      const [provider] = s.inRow
      expect(provider.type, hash).toBe(InBar.Provider)
      expect(provider.props.value).toBe(true)
      expect(kids(provider)).toEqual([switcher])
      expect((s.inRow.at(-1)!.type as { name: string }).name).toBe('BarMenu')
      expect(s.inRow, hash).toHaveLength(2)
      expect(all(s.row, isBack)).toHaveLength(0)
      expect(h1(s.row)).toHaveLength(0)
      // the alerts stay in the bar, under its row, and the head under them, the bar's last part
      expect(kids(s.bar)).toEqual([s.row, alerts, s.head])
    }
  })

  it('the back control and the title in the screen’s head, in the sticky bar under its row, then the body, no site bar (Q194): the same link and the same heading as in the bar', () => {
    for (const hash of [...routes, '#/settings']) {
      const s = screen(hash, { back: `/safe/1/${SAFE}` })
      expect(s.parts.map((p) => p.props.class ?? p.type), hash).toEqual(['screen-bar screen-bar--sticky stratum--night stratum--grain', 'body'])
    }
    const s = screen(routes[0], { back: `/safe/1/${SAFE}` })
    expect(kids(s.bar).at(-1)).toBe(s.head)
    expect(s.head.props['data-testid']).toBe('screen-head')
    const [back, heading] = parts(s.head)
    expect(back.props).toMatchObject({ class: 'screen-bar__back', href: `#/safe/1/${SAFE}`, 'aria-label': 'Back' })
    expect(heading.props.class).toBe('screen-bar__heading')
    const [title] = h1(heading)
    expect(title.props.class).toBe('screen-bar__title')
    expect(text(title)).toBe('Activity')
  })

  it('a screen with no way back: the title alone in its head', () => {
    const s = screen(routes[0], {})
    expect(parts(s.head).map((n) => n.props.class)).toEqual(['screen-bar__heading'])
  })

  it('the home: the title for screen readers, the switcher and the menu in the row, no head; the connected site bar pinned inside the sticky bar, there alone (Q194)', () => {
    const s = screen('#/', { title: 'Home', switcher: true })
    expect(s.inRow.map((n) => n.props.class ?? n.type)).toEqual(['sr-only', InBar.Provider, expect.anything()])
    expect(text(s.inRow[0])).toBe('Home')
    expect(s.head).toBeUndefined()
    expect(parts(s.bar).map((n) => n.props?.class ?? n.type)).toEqual(['screen-bar__row', alerts.type, 'site-bar-stand-in'])
    expect(s.parts.map((p) => p.props.class ?? p.type)).toEqual(['screen-bar screen-bar--sticky stratum--night stratum--grain', 'body'])
  })

  it('no switcher (the local wallet’s screens), a token’s page, a Safe’s check, a site’s request: the back control, the title and the menu in the bar, as before, no head', () => {
    const cases: [string, boolean][] = [
      ['#/flat', false],
      [`#/safe/1/${SAFE}/token/native`, true],
      [`#/safe/1/${SAFE}/check`, true],
      ['#/dapp', true],
    ]
    for (const [hash, given] of cases) {
      const s = screen(hash, { back: '/' }, given)
      expect(s.head, hash).toBeUndefined()
      expect(isBack(s.inRow[0]), hash).toBe(true)
      expect(s.inRow[1].props.class).toBe('screen-bar__heading')
      expect(text(h1(s.row)[0])).toBe('Activity')
      expect(all(s.main, (n) => n === (switcher as unknown))).toHaveLength(0)
    }
  })
})

describe('what opens over the screen from the bar’s row (HeaderSheet; components.css, 57)', () => {
  it('stands in the row after the bar’s menu, as the switcher’s menu hangs from the row, on every screen; the bar’s own parts stay as they are', () => {
    for (const hash of [`#/safe/1/${SAFE}/activity`, '#/settings']) {
      const s = screen(hash, { back: '/' }, true, sheet)
      expect((s.inRow.at(-2)!.type as { name: string }).name, hash).toBe('BarMenu')
      expect(s.inRow.at(-1), hash).toBe(sheet)
      expect(kids(s.bar), hash).toEqual([s.row, alerts, s.head])
    }
    const home = screen('#/', { title: 'Home', switcher: true }, true, sheet)
    expect(home.inRow.at(-1)).toBe(sheet)
    expect(parts(home.bar).map((n) => n.props?.class ?? n.type)).toEqual(['screen-bar__row', alerts.type, 'site-bar-stand-in'])
    // the local wallet's screens, without the switcher
    const local = screen('#/flat', { back: '/' }, false, sheet)
    expect(local.inRow.at(-1)).toBe(sheet)
  })
})

describe('in the design copy (components.css, 9)', () => {
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const rule = (selector: string) => {
    const at = css.indexOf(`\n${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return css.slice(at, css.indexOf('}', at))
  }

  it('the head a row of the back control and the title, the screen’s side space in, right under the bar’s row (its own 4 px), sticking as the bar’s part, not by itself', () => {
    const head = rule('.screen-head')
    for (const d of ['display: flex;', 'align-items: center;', 'gap: 0;', 'min-height: var(--target);', 'padding-inline: var(--screen-side);']) expect(head).toContain(d)
    expect(head).not.toContain('padding:')
    expect(head).not.toContain('padding-top')
    expect(head).not.toContain('sticky')
    expect(css).toMatch(/\n {2}\.screen-bar__row,\n {2}\.screen-head \{\s+padding-inline: var\(--screen-side-wide\);/)
  })

  it('the back arrow centred under the account’s picture, the title right after its box, 8 px closer than in the row (Q194)', () => {
    // the box's centre on the picture's: its start half the difference of the two before the side space
    expect(rule('.screen-head > .screen-bar__back')).toContain('margin-inline-start: calc((var(--picture) - var(--target)) / 2);')
    // from 28rem, where the row's gap is 12, the head's is 4
    expect(css).toMatch(/\n {2}\.screen-head \{\s+gap: var\(--space-1\);\s+\}/)
    // the row's own back control keeps its place
    expect(rule('.screen-bar__back')).toContain('margin-inline-start: calc(-1 * var(--space-1));')
  })

  it('the body 8 px under a bar with its head, Activity’s 4 and its foot 12 (styles.css; Q194)', () => {
    const styles = readFileSync(new URL('../src/styles.css', import.meta.url), 'utf8')
    const block = (selector: string) => {
      const at = styles.indexOf(`\n${selector} {`)
      expect(at, selector).toBeGreaterThan(-1)
      return styles.slice(at, styles.indexOf('}', at))
    }
    expect(block('.screen:has(> .screen-bar > .screen-head) > .body')).toContain('padding-top: var(--space-2);')
    expect(block('.screen:has(> .screen-bar > .screen-head) > .body:has(> .activity)')).toContain('padding-top: var(--space-1);')
    expect(block('.screen > .body:has(> .activity)')).toContain('padding-bottom: var(--space-3);')
  })

  it('the stuck bar over the layers that open from the screen, a tip, a menu and the address book, so one scrolled under it goes under it (#286)', () => {
    const z = (selector: string) => Number(rule(selector).match(/z-index: (\d+);/)![1])
    for (const layer of ['.term__tip', '.menu', '.to-field > .recipient-book']) expect(z('.screen-bar--sticky'), layer).toBeGreaterThan(z(layer))
  })
})
