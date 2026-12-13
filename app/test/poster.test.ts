// The poster figure's size (ui.tsx, posterFigureClass), the one rule the home's balance and a
// signing screen's single amount share: the poster size up to six characters of the amount as
// written, its unit not counted, and the long size past them.

import { describe, expect, it } from 'vitest'
import { outUnits, roundUnits } from '../src/lib/amounts'
import { POSTER_CHARS, posterFigureClass } from '../src/ui'

const LONG = 'poster__figure poster__figure--long'

describe('the poster figure', () => {
  it(`takes the poster size up to ${POSTER_CHARS} characters and the long size past them`, () => {
    expect(posterFigureClass('0.3')).toBe('poster__figure')
    expect(posterFigureClass('12.345')).toBe('poster__figure')
    expect(posterFigureClass('1,234.5')).toBe(LONG)
    expect(posterFigureClass('0.123456')).toBe(LONG)
  })

  it('counts the amount as the screens write it, its group commas and point too', () => {
    expect(posterFigureClass(roundUnits(1_234_500_000_000_000_000_000n, 18, 'down'))).toBe(LONG)
    expect(posterFigureClass(outUnits(50_000_000_000_000_000n, 18))).toBe('poster__figure')
    expect(posterFigureClass(outUnits(1n, 18))).toBe(LONG)
  })
})
