// Send's hold in four looks to compare (Q151; lib/send-hold.ts, the setting send:holdLook;
// design/components.css, 3, "Hold to send"): each look's words, with "anyway" past a warning, and
// its length, as the design copy's tokens set it; the hold held through its length, or let go
// early, where it drains back and says "Keep holding"; Space or Enter held; the test id hold-send
// on every look; the design copy's rules for the fills, the drain and reduced motion; the play
// states. Nothing here renders preact: HoldButton is called as a function, its state kept by a
// small stand-in for preact's hooks, its tree walked.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { Fragment } from 'preact'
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

import { getSafeAccount, openDb, putSetting } from '../src/lib/db'
import { HOLD_LENGTHS, type HoldLook, SEND_HOLDS, SEND_HOLD_KEY, type SendHold, holdWords, sendHold } from '../src/lib/send-hold'
import { STATES } from '../src/play/states'
import { CHAIN, WALLET, network, standIns } from '../src/play/world'
import { HOLD_MS, HOLD_TEXTS, HoldButton } from '../src/ui'

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat(Infinity).filter((c) => c !== undefined && c !== null && c !== false) : [])
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(text).join(''))
const all = (n: unknown): Node[] => (isNode(n) ? [n, ...kids(n).flatMap(all)] : [])
const find = (n: unknown, f: (x: Node) => boolean) => all(n).find(f)
const cls = (n: Node | undefined) => String(n?.props.class ?? '').split(' ')

const LOOKS = Object.keys(SEND_HOLDS) as SendHold[]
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

describe('the looks', () => {
  it('A to D: how each fills, its length and its words; past a warning they end in “anyway”', () => {
    expect(SEND_HOLD_KEY).toBe('send:holdLook')
    expect(LOOKS.map((l) => [l, SEND_HOLDS[l].fill, HOLD_LENGTHS[SEND_HOLDS[l].length], holdWords(l, false), holdWords(l, true)])).toEqual([
      ['a', 'fill', 900, 'Hold to sign and send', 'Hold to sign and send anyway'],
      ['b', 'fill', 1200, 'Press and hold to send', 'Press and hold to send anyway'],
      ['c', 'line', 600, 'Hold to sign and send', 'Hold to sign and send anyway'],
      ['d', 'ring', 900, 'Hold to send', 'Hold to send anyway'],
    ])
  })

  it('each length is the design copy’s token, which the fill takes; the drain its own', () => {
    for (const [k, ms] of Object.entries(HOLD_LENGTHS)) {
      expect(tokens, k).toContain(`--duration-hold-${k}: ${ms}ms;`)
      expect(rule(css, `.hold--${k}`), k).toContain(`--hold-for: var(--duration-hold-${k});`)
    }
    expect(rule(css, '.hold,\n.hold--mid')).toBe('--hold-for: var(--duration-hold-mid);')
    expect(tokens).toContain('--duration-drain: var(--duration-light);')
  })

  it('the setting: none, or one it doesn’t know, is today’s hold; each look where set', async () => {
    const db = await openDb(new IDBFactory())
    expect(await sendHold(db)).toBeNull()
    for (const l of LOOKS) {
      await putSetting(db, SEND_HOLD_KEY, l)
      expect(await sendHold(db)).toBe(l)
    }
    for (const v of ['e', 'toString']) {
      await putSetting(db, SEND_HOLD_KEY, v)
      expect(await sendHold(db), v).toBeNull()
    }
  })
})

describe('the hold in a look', () => {
  beforeEach(() => vi.useFakeTimers())
  afterEach(() => vi.useRealTimers())

  it('every look: the test id hold-send, its words as its name, “Hold for about one second.” as its description', () => {
    for (const l of LOOKS) {
      const { button } = mount({ label: holdWords(l, false), look: SEND_HOLDS[l] })
      const b = button()
      expect(b.props['data-testid'], l).toBe('hold-send')
      expect(cls(b), l).toEqual(['btn', 'btn--primary', 'hold', `hold--${SEND_HOLDS[l].fill}`, `hold--${SEND_HOLDS[l].length}`])
      expect(b.props['aria-label'], l).toBe(holdWords(l, false))
      expect(b.props['data-hold-ms'], l).toBe(HOLD_LENGTHS[SEND_HOLDS[l].length])
      const about = find(b, (n) => n.props.id === b.props['aria-describedby'])!
      expect([cls(about), text(about)], l).toEqual([['sr-only'], HOLD_TEXTS.about])
      // the words and the hint in one cell, the words shown
      const labels = find(b, (n) => cls(n).includes('btn__labels'))!
      expect(kids(labels).map((k) => [(k as Node).props['data-s'], text(k)]), l).toEqual([
        ['rest', holdWords(l, false)],
        ['hint', 'Keep holding'],
      ])
      expect(b.props['data-hint'], l).toBeUndefined()
    }
  })

  it('past a warning: the danger tone and “anyway”', () => {
    for (const l of LOOKS) {
      const b = mount({ label: holdWords(l, true), look: SEND_HOLDS[l], tone: 'danger' }).button()
      expect(cls(b).slice(0, 3), l).toEqual(['btn', 'btn--danger', 'hold'])
      expect(b.props['aria-label'], l).toBe(holdWords(l, true))
    }
  })

  it('each fill’s parts: the words again over A’s and B’s fill, C’s line after the button, D’s ring before the words', () => {
    const fill = mount({ label: 'Hold to sign and send', look: SEND_HOLDS.a }).draw()
    const over = find(fill, (n) => cls(n).includes('hold__fill'))!
    expect([over.props['aria-hidden'], text(over)]).toEqual(['true', 'Hold to sign and send'])

    const line = mount({ label: 'Hold to sign and send', look: SEND_HOLDS.c }).draw()
    expect(line.type).toBe(Fragment)
    const [b, l] = kids(line) as Node[]
    expect([b.type, b.props['data-testid']]).toEqual(['button', 'hold-send'])
    expect([cls(l), l.props['aria-hidden']]).toEqual([['hold__line', 'hold--short'], 'true'])
    expect(find(line, (n) => cls(n).includes('hold__fill'))).toBeUndefined()

    const ring = mount({ label: 'Hold to send', look: SEND_HOLDS.d }).button()
    const svg = kids(ring)[0] as Node
    expect([svg.type, cls(svg), svg.props['aria-hidden']]).toEqual(['svg', ['hold__ring'], 'true'])
    expect(all(svg).filter((n) => n.type === 'circle').map((n) => cls(n)[0])).toEqual(['hold__circle', 'hold__arc'])
    expect(find(svg, (n) => n.type === 'circle' && cls(n)[0] === 'hold__arc')!.props.pathLength).toBe(1)
  })

  it('held through its length, it acts once, as the fill ends', () => {
    for (const l of LOOKS) {
      const ms = HOLD_LENGTHS[SEND_HOLDS[l].length]
      const h = mount({ label: holdWords(l, false), look: SEND_HOLDS[l] })
      h.on('onPointerDown')
      expect(cls(h.button()), l).toContain('is-holding')
      if (SEND_HOLDS[l].fill === 'line') expect(cls(kids(h.draw())[1] as Node), l).toContain('is-holding')
      vi.advanceTimersByTime(ms - 1)
      expect(h.onDone, l).not.toHaveBeenCalled()
      vi.advanceTimersByTime(1)
      expect(h.onDone, l).toHaveBeenCalledTimes(1)
      expect(cls(h.button()), l).not.toContain('is-holding')
      h.on('onPointerUp')
      expect(h.button().props['data-hint'], l).toBeUndefined()
    }
  })

  it('let go early: it drains back, says “Keep holding” until the next press, and never acts', () => {
    for (const l of LOOKS) {
      const ms = HOLD_LENGTHS[SEND_HOLDS[l].length]
      const h = mount({ label: holdWords(l, false), look: SEND_HOLDS[l] })
      h.on('onPointerDown')
      vi.advanceTimersByTime(ms / 2)
      h.on('onPointerUp')
      const b = h.button()
      expect(cls(b), l).not.toContain('is-holding')
      expect(b.props['data-hint'], l).toBe('yes')
      // the fill shows the hint too
      if (SEND_HOLDS[l].fill === 'fill') expect(text(find(b, (n) => cls(n).includes('hold__fill'))), l).toBe('Keep holding')
      vi.advanceTimersByTime(ms)
      expect(h.onDone, l).not.toHaveBeenCalled()
      // leaving the button lets go too
      h.on('onPointerDown')
      expect(h.button().props['data-hint'], l).toBeUndefined()
      h.on('onPointerLeave')
      expect(h.button().props['data-hint'], l).toBe('yes')
      vi.advanceTimersByTime(ms)
      expect(h.onDone, l).not.toHaveBeenCalled()
    }
  })

  it('Space or Enter held works the same; a key’s repeat doesn’t start it again', () => {
    const h = mount({ label: 'Hold to sign and send', look: SEND_HOLDS.a })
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
    const h = mount({ label: 'Sign in the wallet', look: SEND_HOLDS.b, disabled: true })
    expect(h.button().props.disabled).toBe(true)
    h.on('onPointerDown')
    expect(cls(h.button())).not.toContain('is-holding')
    vi.advanceTimersByTime(1200)
    expect(h.onDone).not.toHaveBeenCalled()
  })

  it('without a look: today’s hold, 1.5 s, “Keep holding” while held', () => {
    const h = mount({ label: 'Hold to sign and send' })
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
  it('each fill runs over the hold’s length at an even pace, and drains back at rest', () => {
    for (const [rest, held] of [
      ['.hold__fill', '.hold.is-holding .hold__fill'],
      ['.hold__line::before', '.hold__line.is-holding::before'],
      ['.hold__arc', '.hold.is-holding .hold__arc'],
    ]) {
      expect(rule(css, rest), rest).toMatch(/transition: [a-z-]+ var\(--duration-drain\) var\(--ease\);/)
      expect(rule(css, held), held).toMatch(/transition: [a-z-]+ var\(--hold-for\) var\(--ease-light\);/)
    }
    expect(rule(css, '.hold__line.is-holding::before')).toContain('transform: scaleX(1);')
    expect(rule(css, '.hold.is-holding .hold__arc')).toContain('stroke-dashoffset: 0;')
  })

  it('with reduced motion nothing moves', () => {
    const i = css.indexOf('@media (prefers-reduced-motion: reduce) {\n  .hold__fill,')
    expect(i).toBeGreaterThan(-1)
    const block = css.slice(i, css.indexOf('}\n}', i))
    for (const sel of ['.hold__fill', '.hold.is-holding .hold__fill', '.hold__line::before', '.hold__line.is-holding::before', '.hold__arc', '.hold.is-holding .hold__arc']) expect(block, sel).toContain(sel)
    expect(block).toContain('transition: none;')
  })

  it('the hint in the words’ cell; the fill’s amber outline at rest and its colours; the danger fill', () => {
    expect(rule(css, '.hold[data-hint] .btn__labels > [data-s="hint"]')).toBe('visibility: visible;')
    expect(rule(css, '.hold[data-hint] .btn__labels > [data-s="rest"]')).toBe('visibility: hidden;')
    expect(rule(css, '.hold--fill.btn--primary,\n.hold--fill.btn--primary:is(:hover, :active, .is-hover, .is-pressed)')).toContain('background: transparent;')
    expect(rule(css, '.btn--danger .hold__fill')).toBe('background: var(--state-danger);\n  color: var(--state-danger-ink);')
    expect(rule(css, '.btn--danger + .hold__line::before')).toBe('background: var(--bar-danger);')
  })
})

describe('the play states', () => {
  it('hold-a to hold-d on send-review’s review, and each past the look-alike, the setting seeded', async () => {
    const ids = LOOKS.flatMap((l) => [`hold-${l}`, `hold-${l}-warning`])
    expect(STATES.filter((s) => s.id.startsWith('hold-')).map((s) => s.id)).toEqual(ids)
    const review = STATES.find((s) => s.id === 'send-review')!
    for (const l of LOOKS) {
      for (const id of [`hold-${l}`, `hold-${l}-warning`]) {
        const s = STATES.find((x) => x.id === id)!
        expect(s.route, id).toBe(`/safe/${CHAIN}/${WALLET}/send/pick/native`)
        expect(s.route, id).toBe(review.route)
        expect(typeof s.then, id).toBe('function')
        expect(s.label, id).toContain(`send:holdLook ${l}`)
        expect(s.label, id).toContain(`${HOLD_LENGTHS[SEND_HOLDS[l].length] / 1000} s`)
      }
      expect(STATES.find((x) => x.id === `hold-${l}-warning`)!.label).toContain(`“${holdWords(l, true)}”`)
      const w = standIns()
      network(w)
      const db = await openDb(new IDBFactory())
      await STATES.find((x) => x.id === `hold-${l}`)!.seed!(db, w)
      expect(await sendHold(db), l).toBe(l)
      expect(await getSafeAccount(db), l).toBeDefined()
    }
  })
})
