// A payment's picture (design/visuals/paid.js, V-44; screens/paid-picture.tsx): how it moves from
// phase to phase, whose characters it shows, the check's and the cross's cells, the tokens' colours as it reads them, and
// when it draws: a frame loop that ends with the check or the cross, on a hidden page and once it is
// stopped, and one still frame a phase with reduced motion. The canvas is a stand-in that counts.

import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { FAILS, FLIGHT, LOOKS, type PaidFail, type PaidMotion, type PaidPhase, advance, charAt, charsOf, isStill, markCells, motionAt, paidPicture, rgbOf } from '../../design/visuals/paid.js'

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
    expect([check.has('20,3'), check.has('3,3'), check.has('3,7')]).toEqual([true, false, true])
    const cross = at('failed')
    for (const cell of cross) {
      const [c, r] = cell.split(',').map(Number)
      expect(cross.has(`${25 - c},${r}`), cell).toBe(true)
    }
    expect([cross.has('12,6'), cross.has('1,6'), cross.has('12,1')]).toEqual([true, false, false])
  })

  it('each is made of a hash’s 64 characters, no more and no fewer, so each one has its place at the end', () => {
    expect(LOOKS.airy.floating).toBe(64)
    for (const end of ['paid', 'failed'] as const) expect(new Set(markCells(end).map(({ c, r }) => `${c},${r}`)).size).toBe(64)
  })
})

const HASH = `0x${'0123456789abcdef'.repeat(4)}`
const NEXT = `0x${'fedcba9876543210'.repeat(4)}`
const sorted = (hash: string) => [...hash.slice(2)].sort().join('')

describe('whose characters it shows', () => {
  it('exactly the 64 after 0x of the hash it is given', () => {
    expect([...charsOf(HASH)].sort().join('')).toBe(sorted(HASH))
  })

  it('from one hash to the next each character that differs goes and the new one comes in its place, never both at once; one that is the same never fades', () => {
    const [a, b] = ['a'.repeat(64), 'b'.repeat(64)]
    for (let i = 0; i < 64; i++) {
      expect(charAt(a, b, 0, i)).toEqual({ ch: 'a', shows: 1 })
      expect(charAt(a, b, 1, i)).toEqual({ ch: 'b', shows: 1 })
      for (let at = 0; at <= 1; at += 0.05) expect(charAt(a, a, at, i)).toEqual({ ch: 'a', shows: 1 })
    }
    const mid = Array.from({ length: 101 }, (_, k) => charAt(a, b, k / 100, 7))
    expect(mid.findIndex((m) => m.ch === 'b')).toBeGreaterThan(0)
    expect(Math.min(...mid.map((m) => m.shows))).toBeLessThan(0.2)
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
  const start = (phase: PaidPhase, o: { still?: boolean; drawn?: boolean; fail?: PaidFail; from?: PaidPhase } = {}) => paidPicture(canvas(), { look: LOOKS.airy, phase, hash: HASH, ...o })
  const shown = () => drawn.map((d) => d.ch).sort().join('')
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

  it('the hash that comes in while it turns takes the other’s place, and the check is made of it', () => {
    const p = start('sending', { still: true })
    expect(shown()).toBe(sorted(HASH))
    p.stop()
    const q = start('sent')
    q.say(NEXT)
    q.to('paid')
    run(200)
    expect(frames.size).toBe(0)
    expect(shown()).toBe(sorted(NEXT))
  })

  it('a failure ends as the cross in the night’s red, and stops there', () => {
    const p = start('sending')
    p.to('failed')
    run(120)
    expect(frames.size).toBe(0)
    expect(drawn.length).toBe(markCells('failed').length)
    expect(new Set(drawn.map((d) => d.color))).toEqual(new Set(['rgba(185,76,86,1.000)']))
  })

  it('each way to the cross ends as the same cross in red, in its own time, and stops there', () => {
    for (const fail of ['fall', 'quiet'] as const) {
      const p = start('sent', { fail })
      p.to('failed')
      run(FAILS[fail] * 60 - 5)
      expect(frames.size, fail).toBe(1)
      run(20)
      expect(frames.size, fail).toBe(0)
      expect(shown(), fail).toBe(sorted(HASH))
      expect(new Set(drawn.map((d) => d.color)), fail).toEqual(new Set(['rgba(185,76,86,1.000)']))
    }
  })

  it('goes away from a drawn check, and nothing of it is left; comes from away into the field', () => {
    const p = start('paid', { drawn: true })
    p.to('away')
    run(25)
    expect(drawn.length).toBeGreaterThan(0)
    run(60)
    expect([frames.size, drawn.length]).toEqual([0, 0])
    p.stop()
    start('sending', { from: 'away' })
    expect(drawn.length).toBe(0)
    run(70)
    expect(drawn.length).toBeGreaterThan(40)
  })

  describe('characters that fly into it', () => {
    const from = Array.from({ length: 40 }, () => ({ ch: 'E', x: 10, y: 10, size: 15, color: [1, 2, 3] }))
    beforeEach(() => {
      vi.stubGlobal('innerWidth', 360)
      vi.stubGlobal('innerHeight', 600)
    })

    it('start as they stood, are done once, and the picture goes on', () => {
      const p = start('sending')
      const done = vi.fn()
      p.fly(from, canvas(), done)
      expect(drawn.map((d) => d.ch).join('')).toBe('E'.repeat(40))
      expect(new Set(drawn.map((d) => d.color))).toEqual(new Set(['rgba(1,2,3,1.000)']))
      run(FLIGHT * 60 - 5)
      expect(done).not.toHaveBeenCalled()
      run(20)
      expect(done).toHaveBeenCalledTimes(1)
      expect(frames.size).toBe(1)
      p.stop()
      expect(done).toHaveBeenCalledTimes(1)
    })

    it('hold up no result: paid while they fly, the check stands as soon as without them', () => {
      const p = start('sending')
      p.fly(from, canvas(), () => {})
      run(10)
      p.to('paid')
      run(85)
      expect(frames.size).toBe(0)
      expect(shown()).toBe(sorted(HASH))
    })

    it('are done at once as the picture stops, on a hidden page, and with reduced motion', () => {
      for (const end of [(p: ReturnType<typeof start>) => p.stop(), () => ((page.hidden = true), page.seen!())]) {
        const done = vi.fn()
        const p = start('sending')
        p.fly(from, canvas(), done)
        run(5)
        end(p)
        expect(done).toHaveBeenCalledTimes(1)
      }
      reduced = true
      page.hidden = false
      const done = vi.fn()
      start('sending').fly(from, canvas(), done)
      expect(done).toHaveBeenCalledTimes(1)
    })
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
