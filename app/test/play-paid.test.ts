// The payment's end as the play page tries it (src/play/paid-art.ts, states-paid.ts): how the picture
// moves from step to step, and the states' ids.

import { describe, expect, it } from 'vitest'
import { LOOKS, type Phase, advance, checkCells, motionAt } from '../src/play/paid-art'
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
  it('goes from Sending into Sent in about a second, and to Paid’s last frame in 1.35 s', () => {
    expect(after('sending', 'sent', 0.5).sent).toBeCloseTo(0.53, 1)
    expect(after('sending', 'sent', 1)).toMatchObject({ sent: 1, paid: 0 })
    expect(after('sent', 'paid', 1).paid).toBeLessThan(1)
    expect(after('sent', 'paid', 1.4).paid).toBe(1)
  })

  it('stops turning at Paid', () => {
    expect(after('sent', 'paid', 3).turn).toBeCloseTo(after('sent', 'paid', 2).turn, 10)
    expect(after('sending', 'sending', 2).turn).toBeGreaterThan(after('sending', 'sending', 1).turn)
  })

  it('never floats more characters than the check has, so each one has its place at the end', () => {
    for (const look of Object.values(LOOKS)) expect(look.floating).toBeLessThanOrEqual(checkCells().length)
  })

  it('has its states on the Payment screen and in the bar, each once', () => {
    expect(PAID_STATES.length).toBeGreaterThan(0)
    expect(new Set(PAID_STATES.map((s) => s.id)).size).toBe(PAID_STATES.length)
    for (const s of PAID_STATES) expect(s.route).toBe(s.id.startsWith('paid-bar') ? '/' : PAID_ROUTE)
  })
})
