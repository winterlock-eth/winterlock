// Send's hold, A (Q215; lib/send-hold.ts; design/components.css, 3, "Hold to send"): a filled
// primary held 0.9 s, the design copy's token, a lighter sweep crossing it; early release drains
// back and says "Keep holding"; Space or Enter held; test id hold-send; filled danger tone past a
// warning; the design copy's rules, drain and reduced motion, B and C gone; play states.

import { readFileSync } from 'node:fs'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'

const H = vi.hoisted(() => ({ slots: [] as unknown[], index: 0 }))

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => {
    const i = H.index++
    if (!(i in H.slots)) H.slots[i] = typeof v === 'function' ? (v as () => unknown)() : v
    return [H.slots[i], (x: unknown) => (H.slots[i] = x)]
  },
  useRef: (v: unknown) => {
    const i = H.index++
    if (!(i in H.slots)) H.slots[i] = { current: v }
    return H.slots[i]
  },
  useId: () => 'hold-about',
  useContext: () => null,
  useEffect: () => {},
}))

import { type HoldLook, SEND_HOLD } from '../src/lib/send-hold'
import { STATES } from '../src/play/states'
import { HOLD_MS, HOLD_TEXTS, HoldButton } from '../src/ui'

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat(Infinity).filter((c) => c !== undefined && c !== null && c !== false) : [])
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(text).join(''))
const all = (n: unknown): Node[] => (isNode(n) ? [n, ...kids(n).flatMap(all)] : [])
const find = (n: unknown, f: (x: Node) => boolean) => all(n).find(f)
const cls = (n: Node | undefined) => String(n?.props.class ?? '').split(' ')

const WORDS = 'Hold to sign and send'
const ANYWAY = 'Hold to sign and send anyway'
const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')

const rule = (src: string, sel: string) => {
  const i = src.indexOf(`\n${sel} {`)
  expect(i, sel).toBeGreaterThan(-1)
  return src.slice(src.indexOf('{', i) + 1, src.indexOf('}', i)).trim()
}

function mount(props: { label: string; look?: HoldLook; tone?: 'danger'; disabled?: boolean }) {
  H.slots = []
  const onDone = vi.fn()
  const draw = () => {
    H.index = 0
    const held = HoldButton({ ...props, testid: 'hold-send', onDone })
    return (held.type as (p: object) => unknown)(held.props) as Node
  }
  const button = () => find(draw(), (n) => n.type === 'button')!
  const on = (name: string, e: Record<string, unknown> = {}) => (button().props[name] as (e: unknown) => void)({ preventDefault: () => {}, ...e })
  return { draw, button, on, onDone }
}

describe('the hold and its tokens', () => {
  it('A, held 0.9 s, matching --duration-hold-mid and --duration-drain', () => {
    expect(SEND_HOLD).toEqual({ ms: 900 })
    expect(tokens).toContain('--duration-hold-mid: 900ms;')
    expect(rule(css, '.hold,\n.hold--mid')).toBe('--hold-for: var(--duration-hold-mid);')
    expect(tokens).toContain('--duration-drain: var(--duration-light);')
  })
})

describe('Send’s hold: A', () => {
  beforeEach(() => vi.useFakeTimers())
  afterEach(() => vi.useRealTimers())

  it('A (.hold--sweep): filled primary, slanted fill behind the words, test id and description', () => {
    const b = mount({ label: WORDS, look: SEND_HOLD }).button()
    expect(b.props['data-testid']).toBe('hold-send')
    expect(cls(b)).toEqual(['btn', 'btn--primary', 'hold', 'hold--sweep', 'hold--mid'])
    expect(b.props['aria-label']).toBe(WORDS)
    expect(b.props['data-hold-ms']).toBe(900)
    const about = find(b, (n) => n.props.id === b.props['aria-describedby'])!
    expect([cls(about), text(about)]).toEqual([['sr-only'], HOLD_TEXTS.about])
    const labels = find(b, (n) => cls(n).includes('btn__labels'))!
    expect(kids(labels).map((k) => [(k as Node).props['data-s'], text(k)])).toEqual([
      ['rest', WORDS],
      ['hint', 'Keep holding'],
    ])
    expect(find(b, (n) => cls(n).includes('hold__fill'))?.props['aria-hidden']).toBe('true')
    expect(find(b, (n) => cls(n).includes('hold__bar'))).toBeUndefined()
  })

  it('past a warning: the danger tone and “anyway”, the same sweep', () => {
    const b = mount({ label: ANYWAY, look: SEND_HOLD, tone: 'danger' }).button()
    expect(cls(b)).toEqual(['btn', 'btn--danger', 'hold', 'hold--sweep', 'hold--mid'])
    expect(b.props['aria-label']).toBe(ANYWAY)
    expect(find(b, (n) => cls(n).includes('hold__fill'))?.props['aria-hidden']).toBe('true')
  })

  it('held through 0.9 s, acts once', () => {
    const h = mount({ label: WORDS, look: SEND_HOLD })
    h.on('onPointerDown')
    expect(cls(h.button())).toContain('is-holding')
    vi.advanceTimersByTime(899)
    expect(h.onDone).not.toHaveBeenCalled()
    vi.advanceTimersByTime(1)
    expect(h.onDone).toHaveBeenCalledTimes(1)
    expect(cls(h.button())).not.toContain('is-holding')
    h.on('onPointerUp')
    expect(h.button().props['data-hint']).toBeUndefined()
  })

  it('let go early: drains back, shows “Keep holding” until next press, and never acts', () => {
    const h = mount({ label: WORDS, look: SEND_HOLD })
    h.on('onPointerDown')
    vi.advanceTimersByTime(450)
    h.on('onPointerUp')
    const b = h.button()
    expect(cls(b)).not.toContain('is-holding')
    expect(b.props['data-hint']).toBe('yes')
    vi.advanceTimersByTime(900)
    expect(h.onDone).not.toHaveBeenCalled()
    h.on('onPointerDown')
    expect(h.button().props['data-hint']).toBeUndefined()
    h.on('onPointerLeave')
    expect(h.button().props['data-hint']).toBe('yes')
    vi.advanceTimersByTime(900)
    expect(h.onDone).not.toHaveBeenCalled()
  })

  it('Space or Enter held works; key repeat does not restart', () => {
    const h = mount({ label: WORDS, look: SEND_HOLD })
    h.on('onKeyDown', { key: ' ', repeat: false })
    vi.advanceTimersByTime(400)
    h.on('onKeyDown', { key: ' ', repeat: true })
    h.on('onKeyUp', { key: ' ' })
    expect(h.button().props['data-hint']).toBe('yes')
    vi.advanceTimersByTime(900)
    expect(h.onDone).not.toHaveBeenCalled()
    h.on('onKeyDown', { key: 'Enter', repeat: false })
    vi.advanceTimersByTime(900)
    expect(h.onDone).toHaveBeenCalledTimes(1)
    h.on('onKeyDown', { key: 'a', repeat: false })
    vi.advanceTimersByTime(900)
    expect(h.onDone).toHaveBeenCalledTimes(1)
  })

  it('disabled: does not start when pressed', () => {
    const h = mount({ label: 'Sign in the wallet', look: SEND_HOLD, disabled: true })
    expect(h.button().props.disabled).toBe(true)
    h.on('onPointerDown')
    expect(cls(h.button())).not.toContain('is-holding')
    vi.advanceTimersByTime(900)
    expect(h.onDone).not.toHaveBeenCalled()
  })

  it('without a look, every other screen keeps the 1.5 s .btn--hold', () => {
    const h = mount({ label: WORDS })
    const b = h.button()
    expect([cls(b), b.props['aria-label'], b.props['data-testid']]).toEqual([['btn', 'btn--primary', 'btn--hold'], 'Hold to sign and send (press and hold)', 'hold-send'])
    h.on('onPointerDown')
    vi.advanceTimersByTime(HOLD_MS - 1)
    expect(h.onDone).not.toHaveBeenCalled()
    vi.advanceTimersByTime(1)
    expect(h.onDone).toHaveBeenCalledTimes(1)
  })
})

describe('the design copy', () => {
  it('A: the filled ground, the sweep and its drain, the danger tone', () => {
    expect(rule(css, '.hold__fill')).toContain('background: var(--light-pass-primary);')
    expect(rule(css, '.hold__fill')).toContain('transition: clip-path var(--duration-drain) var(--ease);')
    expect(rule(css, '.hold.is-holding .hold__fill')).toContain('transition: clip-path var(--hold-for) var(--ease-light);')
    expect(rule(css, '.hold.btn--primary:is(.is-holding, .is-half)')).toContain('background: var(--state-amber);')
    expect(rule(css, '.hold.btn--danger')).toContain('background: var(--state-danger);')
    expect(rule(css, '.hold.btn--danger:is(.is-holding, .is-half)')).toContain('background: var(--state-danger);')
    expect(rule(css, '.btn--danger .hold__fill')).toContain('background: var(--state-danger-text-dusk);')
    expect(rule(css, '.hold[data-hint] .btn__labels > [data-s="rest"]')).toBe('visibility: hidden;')
    expect(rule(css, '.hold[data-hint] .btn__labels > [data-s="hint"]')).toBe('visibility: visible;')
  })

  it('disables transitions under prefers-reduced-motion', () => {
    const i = css.indexOf('@media (prefers-reduced-motion: reduce) {\n  .hold__fill,')
    expect(i).toBeGreaterThan(-1)
    const block = css.slice(i, css.indexOf('}\n}', i))
    expect(block).toBe('@media (prefers-reduced-motion: reduce) {\n  .hold__fill,\n  .hold.is-holding .hold__fill {\n    transition: none;\n  ')
  })

  it('leaves no retired hold classes or lengths behind: B and C gone (Q215)', () => {
    for (const gone of ['.hold--fill', '.hold__line', '.hold__ring', '.hold__arc', '.hold__circle', '.hold--short', '.hold--long', '.hold--line', '.hold--ring', '.hold--bar', '.hold__bar', '.hold--slide']) {
      expect(css, gone).not.toContain(gone)
    }
    for (const gone of ['--duration-hold-short', '--duration-hold-long']) {
      expect(tokens, gone).not.toContain(gone)
      expect(css, gone).not.toContain(gone)
    }
  })
})

describe('the play states', () => {
  it('send-review and send-review-warning show the hold; the hold’s look states are gone', () => {
    const ids = STATES.map((s) => s.id)
    expect(ids.filter((id) => id.startsWith('send-hold'))).toEqual([])
    expect(STATES.find((s) => s.id === 'send-review')!.label).toContain('“Hold to sign and send”')
    expect(STATES.find((s) => s.id === 'send-review-warning')!.label).toContain('“Hold to sign and send anyway”')
  })
})
