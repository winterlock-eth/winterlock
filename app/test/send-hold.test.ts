// Send's hold, A (Q151, Q166; lib/send-hold.ts; design/components.css, 3, "Hold to send"): amber
// fills the button behind its words over 0.9 s, the design copy's token; held through its length,
// or let go early, where it drains back and says "Keep holding"; Space or Enter held; the test id
// hold-send; the danger tone past a warning; the design copy's rules for the fill, the drain and
// reduced motion, and no other look left in it; the play states. Nothing here renders preact:
// HoldButton is called as a function, its state kept by a small stand-in for preact's hooks, its
// tree walked.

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

import { HOLD_LENGTHS, type HoldLook, SEND_HOLD } from '../src/lib/send-hold'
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
/** A rule of the design copy: its declarations, as written. */
const rule = (src: string, sel: string) => {
  const i = src.indexOf(`\n${sel} {`)
  expect(i, sel).toBeGreaterThan(-1)
  return src.slice(src.indexOf('{', i) + 1, src.indexOf('}', i)).trim()
}

/** HoldButton as Send's review draws it, kept between renders: the tree, and the button in it. */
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

describe('the hold', () => {
  it('A: the fill, held 0.9 s, the design copy’s token, which the fill takes; the drain its own', () => {
    expect(SEND_HOLD).toEqual({ fill: 'fill', length: 'mid' })
    expect(HOLD_LENGTHS).toEqual({ mid: 900 })
    expect(tokens).toContain('--duration-hold-mid: 900ms;')
    expect(rule(css, '.hold,\n.hold--mid')).toBe('--hold-for: var(--duration-hold-mid);')
    expect(tokens).toContain('--duration-drain: var(--duration-light);')
  })
})

describe('Send’s hold, A', () => {
  beforeEach(() => vi.useFakeTimers())
  afterEach(() => vi.useRealTimers())

  it('the test id hold-send, its words as its name, “Hold for about one second.” as its description', () => {
    const b = mount({ label: WORDS, look: SEND_HOLD }).button()
    expect(b.props['data-testid']).toBe('hold-send')
    expect(cls(b)).toEqual(['btn', 'btn--primary', 'hold', 'hold--fill', 'hold--mid'])
    expect(b.props['aria-label']).toBe(WORDS)
    expect(b.props['data-hold-ms']).toBe(900)
    const about = find(b, (n) => n.props.id === b.props['aria-describedby'])!
    expect([cls(about), text(about)]).toEqual([['sr-only'], HOLD_TEXTS.about])
    // the words and the hint in one cell, the words shown
    const labels = find(b, (n) => cls(n).includes('btn__labels'))!
    expect(kids(labels).map((k) => [(k as Node).props['data-s'], text(k)])).toEqual([
      ['rest', WORDS],
      ['hint', 'Keep holding'],
    ])
    expect(b.props['data-hint']).toBeUndefined()
    // the words again over the fill, hidden from a screen reader
    const over = find(b, (n) => cls(n).includes('hold__fill'))!
    expect([over.props['aria-hidden'], text(over)]).toEqual(['true', WORDS])
  })

  it('past a warning: the danger tone and “anyway”', () => {
    const b = mount({ label: ANYWAY, look: SEND_HOLD, tone: 'danger' }).button()
    expect(cls(b).slice(0, 4)).toEqual(['btn', 'btn--danger', 'hold', 'hold--fill'])
    expect(b.props['aria-label']).toBe(ANYWAY)
    expect(text(find(b, (n) => cls(n).includes('hold__fill')))).toBe(ANYWAY)
  })

  it('held through its length, it acts once, as the fill ends', () => {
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

  it('let go early: it drains back, says “Keep holding” until the next press, and never acts', () => {
    const h = mount({ label: WORDS, look: SEND_HOLD })
    h.on('onPointerDown')
    vi.advanceTimersByTime(450)
    h.on('onPointerUp')
    const b = h.button()
    expect(cls(b)).not.toContain('is-holding')
    expect(b.props['data-hint']).toBe('yes')
    // the fill shows the hint too
    expect(text(find(b, (n) => cls(n).includes('hold__fill')))).toBe('Keep holding')
    vi.advanceTimersByTime(900)
    expect(h.onDone).not.toHaveBeenCalled()
    // leaving the button lets go too
    h.on('onPointerDown')
    expect(h.button().props['data-hint']).toBeUndefined()
    h.on('onPointerLeave')
    expect(h.button().props['data-hint']).toBe('yes')
    vi.advanceTimersByTime(900)
    expect(h.onDone).not.toHaveBeenCalled()
  })

  it('Space or Enter held works the same; a key’s repeat doesn’t start it again', () => {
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
    // another key does nothing
    h.on('onKeyDown', { key: 'a', repeat: false })
    vi.advanceTimersByTime(900)
    expect(h.onDone).toHaveBeenCalledTimes(1)
  })

  it('off where the host can’t sign: pressed, it doesn’t start', () => {
    const h = mount({ label: 'Sign in the wallet', look: SEND_HOLD, disabled: true })
    expect(h.button().props.disabled).toBe(true)
    h.on('onPointerDown')
    expect(cls(h.button())).not.toContain('is-holding')
    vi.advanceTimersByTime(900)
    expect(h.onDone).not.toHaveBeenCalled()
  })

  it('without a look, every other screen’s hold: 1.5 s, “Keep holding” while held', () => {
    const h = mount({ label: WORDS })
    const b = h.button()
    expect([cls(b), b.props['aria-label'], b.props['data-testid']]).toEqual([['btn', 'btn--primary', 'btn--hold'], 'Hold to sign and send (press and hold)', 'hold-send'])
    expect(text(b)).toBe('Hold to sign and sendKeep holding')
    h.on('onPointerDown')
    vi.advanceTimersByTime(HOLD_MS - 1)
    expect(h.onDone).not.toHaveBeenCalled()
    vi.advanceTimersByTime(1)
    expect(h.onDone).toHaveBeenCalledTimes(1)
  })
})

describe('the design copy', () => {
  it('the fill runs over the hold’s length at an even pace, and drains back at rest', () => {
    expect(rule(css, '.hold__fill')).toMatch(/transition: clip-path var\(--duration-drain\) var\(--ease\);/)
    expect(rule(css, '.hold.is-holding .hold__fill')).toMatch(/transition: clip-path var\(--hold-for\) var\(--ease-light\);/)
  })

  it('with reduced motion nothing moves', () => {
    const i = css.indexOf('@media (prefers-reduced-motion: reduce) {\n  .hold__fill,')
    expect(i).toBeGreaterThan(-1)
    const block = css.slice(i, css.indexOf('}\n}', i))
    for (const sel of ['.hold__fill', '.hold.is-holding .hold__fill']) expect(block, sel).toContain(sel)
    expect(block).toContain('transition: none;')
  })

  it('the hint in the words’ cell; the amber outline at rest and its colours; the danger fill', () => {
    expect(rule(css, '.hold[data-hint] .btn__labels > [data-s="hint"]')).toBe('visibility: visible;')
    expect(rule(css, '.hold[data-hint] .btn__labels > [data-s="rest"]')).toBe('visibility: hidden;')
    expect(rule(css, '.hold--fill.btn--primary,\n.hold--fill.btn--primary:is(:hover, :active, .is-hover, .is-pressed)')).toContain('background: transparent;')
    expect(rule(css, '.btn--danger .hold__fill')).toBe('background: var(--state-danger);\n  color: var(--state-danger-ink);')
  })

  it('no other look is left: no line, no ring, no other length', () => {
    for (const gone of ['.hold__line', '.hold__ring', '.hold__arc', '.hold__circle', '.hold--short', '.hold--long', '.hold--line', '.hold--ring']) expect(css, gone).not.toContain(gone)
    for (const gone of ['--duration-hold-short', '--duration-hold-long']) {
      expect(tokens, gone).not.toContain(gone)
      expect(css, gone).not.toContain(gone)
    }
  })
})

describe('the play states', () => {
  it('no state per look; send-review and send-review-warning show the hold', () => {
    expect(STATES.filter((s) => /^hold-/.test(s.id))).toEqual([])
    expect(STATES.find((s) => s.id === 'send-review')!.label).toContain('“Hold to sign and send”, amber filling the button behind its words, held 0.9 s')
    expect(STATES.find((s) => s.id === 'send-review-warning')!.label).toContain('“Hold to sign and send anyway”')
  })
})
