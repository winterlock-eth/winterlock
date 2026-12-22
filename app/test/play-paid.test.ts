// The payment's end as the play page tries it (src/play/paid-art.ts, states-paid.ts): how the picture
// moves from step to step, and the states' ids.

import { describe, expect, it } from 'vitest'
import { type Phase, advance, motionAt } from '../src/play/paid-art'
import { STATES } from '../src/play/states'
import { PAID_ROUTE } from '../src/play/states-paid'

const PAID_STATES = STATES.filter((s) => s.id.startsWith('paid-'))

/** The picture `seconds` on at 60 frames a second. */
const after = (from: Phase, to: Phase, seconds: number) => {
  let s = motionAt(from)
  for (let i = 0; i < seconds * 60; i++) s = advance(s, to, 1 / 60)
  return s
}

describe('play: the payment’s end, tries', () => {
  it('goes from Sending into the block in about a second, and to Paid’s last frame in 1.35 s', () => {
    expect(after('sending', 'included', 0.5).wInc).toBeCloseTo(0.53, 1)
    expect(after('sending', 'included', 1)).toMatchObject({ wInc: 1, wPaid: 0 })
    expect(after('included', 'paid', 1).wPaid).toBeLessThan(1)
    expect(after('included', 'paid', 1.4).wPaid).toBe(1)
  })

  it('stops turning at Paid', () => {
    expect(after('included', 'paid', 3).rotY).toBeCloseTo(after('included', 'paid', 2).rotY, 10)
    expect(after('sending', 'sending', 2).rotY).toBeGreaterThan(after('sending', 'sending', 1).rotY)
  })

  it('has each idea on the Payment screen and in the bar', () => {
    const ids = PAID_STATES.map((s) => s.id)
    expect(new Set(ids).size).toBe(ids.length)
    for (const idea of ['d7', 'd2', 'd4']) expect(ids).toEqual(expect.arrayContaining([`paid-${idea}`, `paid-bar-${idea}`]))
    for (const s of PAID_STATES) expect(s.route).toBe(s.id.startsWith('paid-bar-') ? '/' : PAID_ROUTE)
  })
})
