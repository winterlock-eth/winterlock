// A payment's picture (design/visuals/paid.js, V-44; screens/paid-picture.tsx): how it moves from
// phase to phase, the check's and the cross's characters, the tokens' colours as it reads them, and
// when it draws: a frame loop that ends with the check or the cross, on a hidden page and once it is
// stopped, and one still frame a phase with reduced motion. The canvas is a stand-in that counts.

import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { LOOKS, type PaidMotion, type PaidPhase, advance, isStill, markCells, motionAt, paidPicture, rgbOf } from '../../design/visuals/paid.js'

/** The picture `seconds` on at 60 frames a second. */
const after = (from: PaidPhase | PaidMotion, to: PaidPhase, seconds: number) => {
  let s = typeof from === 'string' ? motionAt(from) : from
  for (let i = 0; i < seconds * 60; i++) s = advance(s, to, 1 / 60)
  return s
}

describe('how it moves', () => {
  it('into Sent in about a second, to the check’s last frame in 1.35 s, and the same to the cross', () => {
    expect(after('sending', 'sent', 0.5).sent).toBeCloseTo(0.53, 1)
    expect(after('sending', 'sent', 1)).toMatchObject({ sent: 1, end: 0 })
    for (const end of ['paid', 'failed'] as const) {
      expect(isStill(after('sent', end, 1), end)).toBe(false)
      expect(after('sent', end, 1.4)).toMatchObject({ end: 1, mark: end })
      expect(isStill(after('sent', end, 1.4), end)).toBe(true)
    }
  })

  it('turns slower while it waits for signatures than while it is sent, and not at all at its end', () => {
    const turned = (phase: PaidPhase) => after(phase, phase, 2).turn - motionAt(phase).turn
    expect(turned('signatures')).toBeGreaterThan(0)
    expect(turned('signatures')).toBeLessThan(turned('sending') / 2)
    expect(turned('sent')).toBeLessThan(turned('sending'))
    expect(turned('paid')).toBe(0)
  })

  it('leaves one mark before it comes to the other, never a check that turns into a cross', () => {
    let s = after('sent', 'paid', 2)
    while (s.end > 0) {
      expect(s.mark).toBe('paid')
      s = advance(s, 'failed', 1 / 60)
    }
    expect(after(s, 'failed', 2)).toMatchObject({ end: 1, mark: 'failed' })
  })

  it('a wait never ends by itself', () => {
    for (const phase of ['signatures', 'sending', 'sent'] as const) expect(isStill(after(phase, phase, 60), phase)).toBe(false)
  })
})

describe('the check and the cross', () => {
  it('the check is wider than tall and rises to the right; the cross mirrors itself left to right', () => {
    const at = (end: 'paid' | 'failed') => new Set(markCells(end).map(({ c, r }) => `${c},${r}`))
    const check = at('paid')
    expect([check.has('22,3'), check.has('5,3'), check.has('5,7')]).toEqual([true, false, true])
    const cross = at('failed')
    for (const cell of cross) {
      const [c, r] = cell.split(',').map(Number)
      expect(cross.has(`${27 - c},${r}`), cell).toBe(true)
    }
    expect([cross.has('4,2'), cross.has('13,6'), cross.has('23,11'), cross.has('1,7'), cross.has('14,1')]).toEqual([true, true, true, false, false])
    for (const end of ['paid', 'failed'] as const) expect(markCells(end).every(({ mark }) => '.:-=+*%#'.includes(mark))).toBe(true)
  })

  it('never floats more characters than either has, so each one has its place at the end', () => {
    for (const look of Object.values(LOOKS)) for (const end of ['paid', 'failed'] as const) expect(look.floating).toBeLessThanOrEqual(markCells(end).length)
  })
})

it('reads a token’s colour as the browser computes it, a mixed one’s parts from 0 to 1 too', () => {
  expect(rgbOf('rgb(240, 162, 58)')).toEqual([240, 162, 58])
  expect(rgbOf('color(srgb 0.6 0.5 0)')).toEqual([153, 127.5, 0])
})

describe('when it draws', () => {
  let frames: Map<number, (now: number) => void>
  let now: number
  let draws: number
  let drawn: { ch: string; color: string }[]
  let page: { hidden: boolean; seen?: () => void }
  let resized: (() => void) | undefined
  let reduced: boolean
  const canvas = () => {
    const ctx = {
      fillStyle: '',
      clearRect: () => {
        draws++
        drawn = []
      },
      setTransform: () => {},
      fillText(ch: string) {
        drawn.push({ ch, color: this.fillStyle })
      },
    }
    return { style: { color: '' }, getContext: () => ctx, getBoundingClientRect: () => ({ width: 360, height: 200 }) } as unknown as HTMLCanvasElement
  }
  /** Runs `n` frames of 1/60 s, or fewer where the loop has ended. */
  const run = (n: number) => {
    for (let i = 0; i < n && frames.size; i++) {
      now += 1000 / 60
      const [[id, f]] = frames
      frames.delete(id)
      f(now)
    }
  }
  const start = (phase: PaidPhase, o: { still?: boolean; drawn?: boolean } = {}) => paidPicture(canvas(), { look: LOOKS.airy, phase, ...o })
  const colors: Record<string, string> = { 'var(--state-amber)': 'rgb(240, 162, 58)', 'var(--state-danger-night)': 'color(srgb 0.725 0.298 0.337)' }

  beforeEach(() => {
    frames = new Map()
    now = draws = 0
    drawn = []
    page = { hidden: false }
    reduced = false
    let ids = 0
    vi.stubGlobal('performance', { now: () => now })
    vi.stubGlobal('requestAnimationFrame', (f: (now: number) => void) => (frames.set(++ids, f), ids))
    vi.stubGlobal('cancelAnimationFrame', (id: number) => frames.delete(id))
    vi.stubGlobal('matchMedia', () => ({ matches: reduced }))
    vi.stubGlobal('devicePixelRatio', 1)
    vi.stubGlobal('ResizeObserver', class {
      constructor(f: () => void) { resized = f }
      observe() {}
      disconnect() { resized = undefined }
    })
    vi.stubGlobal('getComputedStyle', (el: { style: { color: string } }) => ({ get color() { return colors[el.style.color] ?? 'rgb(150, 150, 160)' }, getPropertyValue: () => 'DM Mono' }))
    vi.stubGlobal('document', {
      get hidden() { return page.hidden },
      fonts: { ready: Promise.resolve() },
      addEventListener: (_: string, f: () => void) => (page.seen = f),
      removeEventListener: () => (page.seen = undefined),
    })
  })
  afterEach(() => vi.unstubAllGlobals())

  it('a frame after another while it waits; once the check stands, no more', () => {
    const p = start('sending')
    run(120)
    expect(frames.size).toBe(1)
    p.to('sent')
    run(120)
    expect(frames.size).toBe(1)
    p.to('paid')
    run(120)
    expect(frames.size).toBe(0)
    expect(drawn.length).toBe(markCells('paid').length)
    expect(new Set(drawn.map((d) => d.color))).toEqual(new Set(['rgba(240,162,58,1.000)']))
  })

  it('a failure ends as the cross in the night’s red, and stops there', () => {
    const p = start('sending')
    p.to('failed')
    run(120)
    expect(frames.size).toBe(0)
    expect(drawn.length).toBe(markCells('failed').length)
    expect(new Set(drawn.map((d) => d.color))).toEqual(new Set(['rgba(185,76,86,1.000)']))
  })

  it('under a drawn check nothing of it is left', () => {
    const p = start('sent', { drawn: true })
    p.to('paid')
    run(120)
    expect([frames.size, drawn.length]).toEqual([0, 0])
  })

  it('nothing on a hidden page; on again once it shows, one loop only', () => {
    start('sending')
    run(3)
    page.hidden = true
    page.seen!()
    expect(frames.size).toBe(0)
    page.hidden = false
    page.seen!()
    page.seen!()
    expect(frames.size).toBe(1)
  })

  it('nothing once it is stopped, and no listener left', () => {
    const p = start('sending')
    run(3)
    p.stop()
    expect([frames.size, page.seen, resized]).toEqual([0, undefined, undefined])
  })

  it('drawn again as its room changes, also at its end', () => {
    start('paid')
    const before = draws
    expect(frames.size).toBe(0)
    resized!()
    expect(draws).toBe(before + 1)
    expect(drawn.length).toBe(markCells('paid').length)
  })

  it('with reduced motion, or still: one frame a phase and no loop, the check at once', () => {
    for (const quiet of [() => (reduced = true, start('sending')), () => (reduced = false, start('sending', { still: true }))]) {
      const p = quiet()
      expect(frames.size).toBe(0)
      expect(drawn.length).toBeGreaterThan(0)
      p.to('paid')
      expect(frames.size).toBe(0)
      expect(drawn.length).toBe(markCells('paid').length)
    }
  })
})
