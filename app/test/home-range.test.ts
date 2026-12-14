// Home's range on the change's line (#178; screens/safe-home.tsx, ChangeLine; design/components.css,
// 46), in its three looks while they are compared: A, the switch's three after the change, a radio
// group; B, the range in the change's words, a button that opens a menu of the three, its keys as a
// menu's; C, the default, the range in the change's words underlined, a button that steps to the
// next. No tip on the change (Max, 14 Dec). Nothing here renders preact: the hooks are a first
// render's, without its effects, so the components are called as functions and their trees walked.

import { readFileSync } from 'node:fs'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { nextRange } from '../src/lib/prices'
import { ChangeLine, RangeCycle, RangeMenu, RangeSwitch, rangeMenuKey } from '../src/screens/safe-home'
import { Term } from '../src/ui'

// C's live region once it has stepped: the first render's state, as the test sets it
const stepped = vi.hoisted(() => ({ on: false }))

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [v === false && stepped.on ? true : typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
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
    const line = expand(ChangeLine({ change: 1.2345, range: '24h', choose: (r) => chosen.push(r), look: 'a' })) as Node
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
    const line = expand(ChangeLine({ change: 1.2345, range: '24h', choose: () => {}, look: 'b' })) as Node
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
    const line = expand(ChangeLine({ change: null, range: '1w', choose: () => {}, look: 'b' }))
    expect(shown(line)).toBe('1W')
    expect(find(line, byTestid('balance-change'))).toEqual([])
  })
})

describe('the change’s line', () => {
  it('until the range can be chosen there, the change with the range’s words after it, in either look', () => {
    for (const look of ['a', 'b', 'c'] as const) {
      const line = expand(ChangeLine({ change: -0.5, range: '1m', look })) as Node
      expect(line.type).toBe('p')
      expect(shown(line)).toBe('−0.50% · 1M')
      expect(find(line, (n) => n.props.role === 'menu' || n.type === 'fieldset' || n.props['data-testid'] === 'range-pick' || n.props['data-testid'] === 'range-cycle')).toEqual([])
    }
  })

  it('has no tip, in any look, nor where the range can’t be chosen there', () => {
    for (const look of ['a', 'b', 'c'] as const)
      for (const choose of [() => {}, undefined]) {
        const line = ChangeLine({ change: 1, range: '1w', choose, look }) as unknown as Node
        expect(find(line, (n) => n.type === Term)).toEqual([])
      }
  })
})

describe('look C: the range in the change’s words, underlined, a button that steps on', () => {
  it('“+1.23% · 1M”, the 1M a button named by its words, the span it shows and what a click does; a polite live region, empty', () => {
    const line = expand(ChangeLine({ change: 1.2345, range: '1m', choose: () => {}, look: 'c' })) as Node
    expect(line.type).toBe('div')
    expect(line.props.class).toBe('poster__sub')
    expect(line.props['data-look']).toBe('c')
    expect(shown(line)).toBe('+1.23% · 1M')
    const button = find(line, byTestid('range-cycle'))[0]
    expect(button.type).toBe('button')
    expect(button.props).toMatchObject({ type: 'button', class: 'range-cycle', 'data-range': '1m' })
    // no menu, no chevron, no popup
    expect(button.props['aria-haspopup']).toBeUndefined()
    expect(find(line, (n) => n.type === 'svg' && n.props.class === 'range-pick__chevron')).toEqual([])
    // its name begins with the words it shows (WCAG 2.5.3), then the span, then what a click does
    expect(text(button)).toBe('1M, change over 30 days; show 24 hours')
    const live = find(line, byTestid('range-now'))[0]
    expect(live.props).toMatchObject({ class: 'sr-only', 'aria-live': 'polite' })
    expect(text(live)).toBe('')
    // the dot between is decoration
    expect(find(line, (n) => n.props['aria-hidden'] === 'true').map(text)).toContain(' · ')
  })

  it('each click steps to the next range, round the three: 24h, 1W, 1M, then 24h', () => {
    expect(['24h', '1w', '1m'].map((r) => nextRange(r as never))).toEqual(['1w', '1m', '24h'])
    const chosen: string[] = []
    for (const r of ['24h', '1w', '1m'] as const) {
      const button = find(expand(RangeCycle({ value: r, change: null, choose: (x) => chosen.push(x) })), byTestid('range-cycle'))[0]
      ;(button.props.onClick as () => void)()
    }
    expect(chosen).toEqual(['1w', '1m', '24h'])
    // a native button: Enter and Space click it
    const names = (['24h', '1w', '1m'] as const).map((r) => text(find(expand(RangeCycle({ value: r, change: null, choose: () => {} })), byTestid('range-cycle'))[0]))
    expect(names).toEqual(['24h, change over 24 hours; show 7 days', '1W, change over 7 days; show 30 days', '1M, change over 30 days; show 24 hours'])
  })

  it('once it has stepped, the live region says the range and its change', () => {
    stepped.on = true
    try {
      const say = (value: '24h' | '1w' | '1m', change: number | null) => text(find(expand(RangeCycle({ value, change, choose: () => {} })), byTestid('range-now'))[0])
      expect(say('1w', 3.6345)).toBe('Change over 7 days: +3.63%')
      expect(say('24h', -0.5)).toBe('Change over 24 hours: −0.50%')
      expect(say('1m', null)).toBe('Change over 30 days')
    } finally {
      stepped.on = false
    }
  })

  it('without a change, the range alone, no dot', () => {
    const line = expand(ChangeLine({ change: null, range: '24h', choose: () => {}, look: 'c' }))
    expect(shown(line)).toBe('24h')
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

  it('C: muted words, underlined in their colour, a 44 px target, the text colour hovered', () => {
    const c = rule('.range-cycle')
    expect(c).toContain('color: var(--text-muted)')
    expect(c).toContain('text-decoration: underline')
    expect(c).toContain('text-decoration-thickness: var(--rule-w)')
    expect(c).not.toContain('background: var')
    expect(rule('.range-cycle::before')).toContain('width: max(100%, var(--target))')
    expect(rule('.range-cycle:is(:hover, .is-hover)')).toContain('color: var(--text-main)')
  })

  it('B: a quiet button with a 44 px target, its menu’s chosen item underlined, not colour alone', () => {
    expect(rule('.range-pick__button')).toContain('color: var(--text-muted)')
    expect(rule('.range-pick__button::before')).toContain('width: max(100%, var(--target))')
    expect(rule('.menu--range .menu__item[aria-checked="true"]')).toContain('text-decoration: underline')
  })
})
