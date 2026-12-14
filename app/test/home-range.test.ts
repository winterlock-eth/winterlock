// Home's range on the change's line (#178; screens/safe-home.tsx, ChangeLine; design/components.css,
// 46): the range in the change's words underlined, a button that steps to the next. No tip on the
// change (Max, 14 Dec). Nothing here renders preact: the hooks are a first render's, without its
// effects, so the components are called as functions and their trees walked.

import { readFileSync } from 'node:fs'
import { describe, expect, it, vi } from 'vitest'
import { nextRange } from '../src/lib/prices'
import { ChangeLine, RangeCycle } from '../src/screens/safe-home'
import { Term } from '../src/ui'

// the live region once it has stepped: the first render's state, as the test sets it
const stepped = vi.hoisted(() => ({ on: false }))

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [v === false && stepped.on ? true : typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useRef: (current: unknown) => ({ current }),
  useContext: () => ({ env: {} }),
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

describe('the change’s line', () => {
  it('until the range can be chosen there, the change with the range’s words after it', () => {
    const line = expand(ChangeLine({ change: -0.5, range: '1m' })) as Node
    expect(line.type).toBe('p')
    expect(shown(line)).toBe('−0.50% · 1M')
    expect(find(line, (n) => n.props.role === 'menu' || n.type === 'fieldset' || n.props['data-testid'] === 'range-cycle')).toEqual([])
  })

  it('has no tip, nor where the range can’t be chosen there', () => {
    for (const choose of [() => {}, undefined]) {
      const line = ChangeLine({ change: 1, range: '1w', choose }) as unknown as Node
      expect(find(line, (n) => n.type === Term)).toEqual([])
    }
  })
})

describe('the range in the change’s words, underlined, a button that steps on', () => {
  it('“+1.23% · 1M”, the 1M a button named by its words, the span it shows and what a click does; a polite live region, empty', () => {
    const line = expand(ChangeLine({ change: 1.2345, range: '1m', choose: () => {} })) as Node
    expect(line.type).toBe('div')
    expect(line.props.class).toBe('poster__sub')
    expect(shown(line)).toBe('+1.23% · 1M')
    const button = find(line, byTestid('range-cycle'))[0]
    expect(button.type).toBe('button')
    expect(button.props).toMatchObject({ type: 'button', class: 'range-cycle', 'data-range': '1m' })
    // no menu, no chevron, no popup
    expect(button.props['aria-haspopup']).toBeUndefined()
    expect(find(button, (n) => n.type === 'svg')).toEqual([])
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
    const line = expand(ChangeLine({ change: null, range: '24h', choose: () => {} }))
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

  it('quiet: no row of its own in the horizon; muted words, underlined in their colour, a 44 px target, the text colour hovered', () => {
    expect(css).not.toContain('.horizon:has(> .range')
    const c = rule('.range-cycle')
    expect(c).toContain('color: var(--text-muted)')
    expect(c).toContain('text-decoration: underline')
    expect(c).toContain('text-decoration-thickness: var(--rule-w)')
    expect(c).not.toContain('background: var')
    expect(rule('.range-cycle::before')).toContain('width: max(100%, var(--target))')
    expect(rule('.range-cycle:is(:hover, .is-hover)')).toContain('color: var(--text-main)')
  })
})
