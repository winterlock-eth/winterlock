// Home's range on the change's line (#178; screens/safe-home.tsx, ChangeLine; design/components.css,
// 46), in its two looks while they are compared: A, the switch's three after the change, a radio
// group; B, the range in the change's words, a button that opens a menu of the three, its keys as a
// menu's. Nothing here renders preact: the hooks are a first render's, without its effects, so the
// components are called as functions and their trees walked.

import { readFileSync } from 'node:fs'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { ChangeLine, RangeMenu, RangeSwitch, rangeMenuKey } from '../src/screens/safe-home'
import { Term } from '../src/ui'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useRef: (current: unknown) => ({ current }),
  useContext: () => ({ env: {} }),
  useId: () => 'menu-id',
}))

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
/** A component's tree with every function component called; a term's tip left out of its text. */
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (n.type === Term) return expand((n.props as { children: unknown }).children)
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
const byTestid = (id: string) => (n: Node) => n.props['data-testid'] === id
/** The words a sighted person reads: the tree's text without what only a screen reader hears, the
 * thin space after the change's arrow left out. */
const seen = (n: unknown): string => (isNode(n) && classed('sr-only')(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(seen).join('') : kids(n).map(seen).join(''))
const shown = (n: unknown) => seen(n).replace('\u2009', '')

afterEach(() => vi.unstubAllGlobals())

/** A key's event, and what the handler did with it. */
const key = (k: string) => ({ key: k, prevented: false, stopped: false, preventDefault() { this.prevented = true }, stopPropagation() { this.stopped = true } })

describe('look A: the switch’s three after the change', () => {
  it('the change, then a radio group of 24h, 1W and 1M, the chosen one checked; no range’s words after the change', () => {
    const chosen: string[] = []
    const line = expand(ChangeLine({ change: 1.2345, range: '24h', ridge: true, choose: (r) => chosen.push(r), look: 'a' })) as Node
    expect(line.type).toBe('div')
    expect(line.props.class).toBe('poster__sub poster__sub--range')
    expect(line.props['data-look']).toBe('a')
    expect(text(find(line, byTestid('balance-change'))[0])).toBe('\u2009+1.23%')
    const group = find(line, byTestid('range-switch'))[0]
    expect(group.type).toBe('fieldset')
    expect(text(find(group, (n) => n.type === 'legend')[0])).toBe('Show the change over')
    const radios = find(group, (n) => n.type === 'input')
    expect(radios.map((r) => [r.props['data-testid'], r.props.type, r.props.name, r.props.checked])).toEqual([
      ['range-24h', 'radio', 'home-range', true],
      ['range-1w', 'radio', 'home-range', false],
      ['range-1m', 'radio', 'home-range', false],
    ])
    // each range's words, with its span for a screen reader
    expect(find(group, classed('range-switch__face')).map(text)).toEqual(['24h (24 hours)', '1W (7 days)', '1M (30 days)'])
    expect(shown(line)).toBe('+1.23%24h1W1M')
    ;(radios[1].props.onChange as () => void)()
    expect(chosen).toEqual(['1w'])
  })

  it('the chosen one follows the range', () => {
    const group = expand(RangeSwitch({ value: '1m', choose: () => {} }))
    expect(find(group, (n) => n.type === 'input').map((r) => r.props.checked)).toEqual([false, false, true])
  })
})

describe('look B: the range in the change’s words', () => {
  it('“+1.24% · 24h”, the 24h a closed menu button named for its span and what it does', () => {
    const line = expand(ChangeLine({ change: 1.2345, range: '24h', ridge: true, choose: () => {}, look: 'b' })) as Node
    expect(line.type).toBe('div')
    expect(line.props.class).toBe('poster__sub')
    expect(line.props['data-look']).toBe('b')
    expect(shown(line)).toBe('+1.23% · 24h')
    const button = find(line, byTestid('range-pick'))[0]
    expect(button.type).toBe('button')
    expect(button.props).toMatchObject({ type: 'button', class: 'range-pick__button', 'aria-haspopup': 'menu', 'aria-expanded': false, 'aria-controls': undefined, 'data-range': '24h' })
    // its name begins with the words it shows
    expect(text(button)).toBe('24h (24 hours), change the range')
    expect(find(button, classed('range-pick__chevron'))).toHaveLength(1)
    // the dot between is decoration
    expect(find(line, (n) => n.props['aria-hidden'] === 'true').map(text)).toContain(' · ')
    expect(find(line, byTestid('range-menu'))).toEqual([])
  })

  it('open: a menu named as the switch is, of three radio items, the chosen one checked; the button says it is open and names it', () => {
    const asked: unknown[] = []
    const chosen: string[] = []
    const tree = expand(RangeMenu({ value: '1w', choose: (r) => chosen.push(r), open: true, onOpen: (o) => asked.push(o) }))
    const button = find(tree, byTestid('range-pick'))[0]
    expect(button.props).toMatchObject({ 'aria-expanded': true, 'aria-controls': 'menu-id' })
    expect(text(button)).toBe('1W (7 days), change the range')
    const menu = find(tree, byTestid('range-menu'))[0]
    expect(menu.props.class).toBe('menu menu--range')
    const list = find(menu, (n) => n.props.role === 'menu')[0]
    expect(list.props).toMatchObject({ id: 'menu-id', 'aria-label': 'Show the change over' })
    const items = find(menu, (n) => n.props.role === 'menuitemradio')
    expect(items.map((i) => [i.props['data-testid'], i.props['aria-checked'], i.props.tabIndex, text(i)])).toEqual([
      ['range-24h', false, -1, '24h (24 hours)'],
      ['range-1w', true, -1, '1W (7 days)'],
      ['range-1m', false, -1, '1M (30 days)'],
    ])
    // a choice closes the menu and chooses
    ;(items[2].props.onClick as () => void)()
    expect(asked).toEqual([false])
    expect(chosen).toEqual(['1m'])
  })

  it('the button opens and closes the menu; the arrow keys open it; Escape in the menu closes it and stops there, Tab closes it', () => {
    const asked: unknown[] = []
    const closed = expand(RangeMenu({ value: '24h', choose: () => {}, open: false, onOpen: (o) => asked.push(o) }))
    const button = find(closed, byTestid('range-pick'))[0]
    ;(button.props.onClick as () => void)()
    expect(asked).toEqual([true])
    for (const k of ['ArrowDown', 'ArrowUp']) {
      const e = key(k)
      ;(button.props.onKeyDown as (e: unknown) => void)(e)
      expect(e.prevented).toBe(true)
    }
    expect(asked).toEqual([true, true, true])
    const e = key('a')
    ;(button.props.onKeyDown as (e: unknown) => void)(e)
    expect([asked.length, e.prevented]).toEqual([3, false])

    asked.length = 0
    // focus on none of the menu's items: this test has no page
    vi.stubGlobal('document', { activeElement: null })
    const open = expand(RangeMenu({ value: '24h', choose: () => {}, open: true, onOpen: (o) => asked.push(o) }))
    ;(find(open, byTestid('range-pick'))[0].props.onClick as () => void)()
    expect(asked).toEqual([false])
    const menu = find(open, byTestid('range-menu'))[0]
    const esc = key('Escape')
    ;(menu.props.onKeyDown as (e: unknown) => void)(esc)
    expect([asked, esc.prevented, esc.stopped]).toEqual([[false, false], true, true])
    const tab = key('Tab')
    ;(menu.props.onKeyDown as (e: unknown) => void)(tab)
    // Tab goes on: closed, its own move not stopped
    expect([asked, tab.prevented]).toEqual([[false, false, false], false])
  })

  it('a menu’s keys: the arrows round the three, Home and End to the ends', () => {
    expect(rangeMenuKey('ArrowDown', 0, 3)).toEqual({ to: 1 })
    expect(rangeMenuKey('ArrowDown', 2, 3)).toEqual({ to: 0 })
    expect(rangeMenuKey('ArrowDown', -1, 3)).toEqual({ to: 0 })
    expect(rangeMenuKey('ArrowUp', 1, 3)).toEqual({ to: 0 })
    expect(rangeMenuKey('ArrowUp', 0, 3)).toEqual({ to: 2 })
    expect(rangeMenuKey('ArrowUp', -1, 3)).toEqual({ to: 2 })
    expect(rangeMenuKey('Home', 2, 3)).toEqual({ to: 0 })
    expect(rangeMenuKey('End', 0, 3)).toEqual({ to: 2 })
    expect(rangeMenuKey('Escape', 1, 3)).toEqual({ close: 'back' })
    expect(rangeMenuKey('Tab', 1, 3)).toEqual({ close: 'on' })
    for (const k of ['Enter', ' ', 'a', 'ArrowLeft']) expect(rangeMenuKey(k, 1, 3)).toBeNull()
  })

  it('without a change, the range alone, no dot', () => {
    const line = expand(ChangeLine({ change: null, range: '1w', ridge: false, choose: () => {}, look: 'b' }))
    expect(shown(line)).toBe('1W')
    expect(find(line, byTestid('balance-change'))).toEqual([])
  })
})

describe('the change’s line', () => {
  it('until the range can be chosen there, the change with the range’s words after it, in either look', () => {
    for (const look of ['a', 'b'] as const) {
      const line = expand(ChangeLine({ change: -0.5, range: '1m', ridge: false, look })) as Node
      expect(line.type).toBe('p')
      expect(shown(line)).toBe('−0.50% · 1M')
      expect(find(line, (n) => n.props.role === 'menu' || n.type === 'fieldset' || n.props['data-testid'] === 'range-pick')).toEqual([])
    }
  })

  it('its tip: 24h’s ridge the same 24 hours, a point an hour; 1W’s and 1M’s a point a day', () => {
    const tip = (range: '24h' | '1w' | '1m', ridge: boolean) => {
      const line = ChangeLine({ change: 1, range, ridge, choose: () => {}, look: 'b' }) as unknown as Node
      return String(find(line, (n) => n.type === Term)[0].props.tip)
    }
    expect(tip('24h', true)).toBe(
      'The change of your tokens’ value in dollars over 24 hours, at today’s amounts. The ridge under the balance draws the same 24 hours, a point an hour: today’s tokens at each hour’s price, not what this wallet held then.',
    )
    expect(tip('24h', false)).toBe('The change of your tokens’ value in dollars over 24 hours, at today’s amounts.')
    expect(tip('1w', true)).toMatch(/over 7 days, .* The ridge under the balance draws the same 7 days, a point a day\.$/)
    expect(tip('24h', true)).not.toMatch(/30 days/)
  })
})

describe('in the design system (design/components.css, 30 and 46)', () => {
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const rule = (selector: string) => {
    const at = css.indexOf(`\n${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return css.slice(at, css.indexOf('}', at))
  }

  it('quiet: no row of its own in the horizon, no tint, no bar; the chosen marked by an underline as well as its colour', () => {
    expect(css).not.toContain('.horizon:has(> .range-switch)')
    const chosen = rule('.range-switch__option > input:checked + .range-switch__face')
    expect(chosen).toContain('color: var(--text-main)')
    expect(chosen).toContain('text-decoration: underline')
    expect(chosen).not.toContain('background')
    expect(rule('.range-switch__face')).toContain('color: var(--text-muted)')
    expect(rule('.range-switch__face')).not.toMatch(/border-bottom|background/)
    // a 44 px target over the line, the line keeping its height
    expect(rule('.range-switch__option')).toContain('height: var(--target)')
    expect(rule('.range-switch__option')).toContain('margin-block: calc((var(--text-small) * var(--leading-small) - var(--target)) / 2)')
  })

  it('B: a quiet button with a 44 px target, its menu’s chosen item underlined, not colour alone', () => {
    expect(rule('.range-pick__button')).toContain('color: var(--text-muted)')
    expect(rule('.range-pick__button::before')).toContain('width: max(100%, var(--target))')
    expect(rule('.menu--range .menu__item[aria-checked="true"]')).toContain('text-decoration: underline')
  })
})
