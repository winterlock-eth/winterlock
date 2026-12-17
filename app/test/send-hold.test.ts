// Send's hold as a filled primary (Q174; lib/send-hold.ts; design/components.css, 3, "Hold to
// send"): three looks (A sweep, B bottom bar, C sweep + slide to "Sending…"), held 0.9 s, the
// design copy's token; early release drains back and says "Keep holding"; Space or Enter held;
// test id hold-send; filled danger tone past a warning; design copy rules for each look, drain
// and reduced motion; play states.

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
  useEffect: () => {},
}))

import { putSetting } from '../src/lib/db'
import { HOLD_LOOKS, HOLD_LOOK_KEY, type HoldLook, SEND_HOLD, holdLook, sendHold } from '../src/lib/send-hold'
import { STATES } from '../src/play/states'
import { HOLD_MS, HOLD_TEXTS, HoldButton } from '../src/ui'
import { freshDb } from './helpers'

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
    return HoldButton({ ...props, testid: 'hold-send', onDone }) as unknown as Node
  }
  const button = () => find(draw(), (n) => n.type === 'button')!
  const on = (name: string, e: Record<string, unknown> = {}) => (button().props[name] as (e: unknown) => void)({ preventDefault: () => {}, ...e })
  return { draw, button, on, onDone }
}

describe('the hold setting and tokens', () => {
  it('defaults to A (0.9 s), matches --duration-hold-mid and --duration-drain', async () => {
    expect(HOLD_LOOKS).toEqual(['a', 'b', 'c'])
    expect(HOLD_LOOK_KEY).toBe('hold:look')
    expect(SEND_HOLD).toEqual({ ms: 900, kind: 'a' })
    expect(tokens).toContain('--duration-hold-mid: 900ms;')
    expect(rule(css, '.hold,\n.hold--mid')).toBe('--hold-for: var(--duration-hold-mid);')
    expect(tokens).toContain('--duration-drain: var(--duration-light);')
    const { db } = await freshDb()
    expect(await holdLook(db)).toBe('a')
    for (const k of HOLD_LOOKS) {
      await putSetting(db, HOLD_LOOK_KEY, k)
      expect(await holdLook(db)).toBe(k)
    }
    await putSetting(db, HOLD_LOOK_KEY, 'unknown')
    expect(await holdLook(db)).toBe('a')
  })
})

describe('Send’s hold: A, B and C', () => {
  beforeEach(() => vi.useFakeTimers())
  afterEach(() => vi.useRealTimers())

  it('A (.hold--sweep): filled primary, slanted fill behind the words, test id and description', () => {
    const b = mount({ label: WORDS, look: sendHold('a') }).button()
    expect(b.props['data-testid']).toBe('hold-send')
    expect(b.props['data-look']).toBe('a')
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

  it('B (.hold--bar): filled primary with bottom progress bar', () => {
    const b = mount({ label: WORDS, look: sendHold('b') }).button()
    expect(b.props['data-look']).toBe('b')
    expect(cls(b)).toEqual(['btn', 'btn--primary', 'hold', 'hold--bar', 'hold--mid'])
    expect(find(b, (n) => cls(n).includes('hold__bar'))?.props['aria-hidden']).toBe('true')
    expect(find(b, (n) => cls(n).includes('hold__fill'))).toBeUndefined()
  })

  it('C (.hold--slide): filled primary with sweep and sliding "Sending…" label', () => {
    const b = mount({ label: WORDS, look: sendHold('c') }).button()
    expect(b.props['data-look']).toBe('c')
    expect(cls(b)).toEqual(['btn', 'btn--primary', 'hold', 'hold--slide', 'hold--mid'])
    const labels = find(b, (n) => cls(n).includes('btn__labels'))!
    expect(kids(labels).map((k) => [(k as Node).props['data-s'], text(k)])).toEqual([
      ['rest', WORDS],
      ['hold', 'Sending…'],
      ['hint', 'Keep holding'],
    ])
    expect(find(b, (n) => cls(n).includes('hold__fill'))?.props['aria-hidden']).toBe('true')
  })

  it('past a warning: danger tone and “anyway” across all three looks', () => {
    for (const [k, mod] of [['a', 'hold--sweep'], ['b', 'hold--bar'], ['c', 'hold--slide']] as const) {
      const b = mount({ label: ANYWAY, look: sendHold(k), tone: 'danger' }).button()
      expect(cls(b).slice(0, 4)).toEqual(['btn', 'btn--danger', 'hold', mod])
      expect(b.props['aria-label']).toBe(ANYWAY)
    }
  })

  it('held through 0.9 s, acts once across all three looks', () => {
    for (const k of HOLD_LOOKS) {
      const h = mount({ label: WORDS, look: sendHold(k) })
      h.on('onPointerDown')
      expect(cls(h.button())).toContain('is-holding')
      vi.advanceTimersByTime(899)
      expect(h.onDone).not.toHaveBeenCalled()
      vi.advanceTimersByTime(1)
      expect(h.onDone).toHaveBeenCalledTimes(1)
      expect(cls(h.button())).not.toContain('is-holding')
      h.on('onPointerUp')
      expect(h.button().props['data-hint']).toBeUndefined()
    }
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
  it('defines filled sweep, bar, slide and danger rules with drain transitions', () => {
    expect(rule(css, '.hold__fill')).toContain('transition: clip-path var(--duration-drain) var(--ease);')
    expect(rule(css, '.hold.is-holding .hold__fill')).toContain('transition: clip-path var(--hold-for) var(--ease-light);')
    expect(rule(css, '.hold__bar')).toContain('transition: transform var(--duration-drain) var(--ease);')
    expect(rule(css, '.hold.is-holding .hold__bar')).toContain('transition: transform var(--hold-for) var(--ease-light);')
    expect(rule(css, '.hold.btn--danger')).toContain('background: var(--state-danger);')
    expect(rule(css, '.btn--danger .hold__fill')).toContain('background: var(--state-danger-text-dusk);')
    expect(rule(css, '.btn--danger .hold__bar')).toContain('background: var(--state-danger-ink);')
    expect(css).toContain('.hold--sweep')
    expect(css).toContain('.hold--slide:is(.is-holding, .is-half):not([data-hint]) .btn__labels > [data-s="hold"]')
    expect(rule(css, '.hold[data-hint] .btn__labels > [data-s="hint"]')).toBe('visibility: visible;')
  })

  it('disables transitions under prefers-reduced-motion', () => {
    const i = css.indexOf('@media (prefers-reduced-motion: reduce) {\n  .hold__fill,')
    expect(i).toBeGreaterThan(-1)
    const block = css.slice(i, css.indexOf('}\n}', i))
    for (const sel of ['.hold__fill', '.hold.is-holding .hold__fill', '.hold__bar', '.hold.is-holding .hold__bar', '.hold--slide .btn__labels > [data-s="rest"]', '.hold--slide .btn__labels > [data-s="hold"]']) {
      expect(block, sel).toContain(sel)
    }
    expect(block).toContain('transition: none;')
  })

  it('leaves no retired hold classes or lengths behind', () => {
    for (const gone of ['.hold--fill', '.hold__line', '.hold__ring', '.hold__arc', '.hold__circle', '.hold--short', '.hold--long', '.hold--line', '.hold--ring']) {
      expect(css, gone).not.toContain(gone)
    }
    for (const gone of ['--duration-hold-short', '--duration-hold-long']) {
      expect(tokens, gone).not.toContain(gone)
      expect(css, gone).not.toContain(gone)
    }
  })
})

describe('the play states', () => {
  it('includes send-hold-a..c and their warning variants alongside send-review', () => {
    const ids = new Set(STATES.map((s) => s.id))
    for (const k of HOLD_LOOKS) {
      expect(ids.has(`send-hold-${k}`)).toBe(true)
      expect(ids.has(`send-hold-${k}-warning`)).toBe(true)
    }
    expect(STATES.find((s) => s.id === 'send-review-warning')!.label).toContain('“Hold to sign and send anyway”')
  })
})
