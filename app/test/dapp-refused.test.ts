// A request Winterlock refused, as a note in the screen bar (screens/dapp-refused.tsx, #117), read
// from the design system's copy (design/): on the bar's night the note's red bar can be seen (a
// mark, 3:1) and its title read (text, 4.5:1), and the bar stops being sticky while it holds the
// note, so the note doesn't stay over the screen as it scrolls.

import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'

const read = (path: string) => readFileSync(new URL(path, import.meta.url), 'utf8')
const css = read('../../design/components.css')
const tokens = read('../../design/tokens.css')

/** A CSS rule of `text`, its declarations. */
const ruleIn = (text: string, selector: string) => {
  const at = text.indexOf(`\n${selector} {`)
  expect(at, selector).toBeGreaterThan(-1)
  return text.slice(at, text.indexOf('}', at))
}

/** A colour as [r, g, b], through the var() and color-mix(in srgb, …) it names. */
function color(v: string): number[] {
  v = v.trim()
  if (v === 'black') return [0, 0, 0]
  const hex = v.match(/^#([0-9a-f]{6})$/i)
  if (hex) return [0, 2, 4].map((i) => parseInt(hex[1].slice(i, i + 2), 16))
  const ref = v.match(/^var\((--[a-z0-9-]+)\)$/)
  if (ref) return token(ref[1])
  const mix = v.match(/^color-mix\(in srgb, (.+?) (\d+)%, (.+)\)$/)
  if (mix) {
    const [a, p, b] = [color(mix[1]), Number(mix[2]) / 100, color(mix[3])]
    return a.map((x, i) => x * p + b[i] * (1 - p))
  }
  throw new Error(`a colour this test doesn't read: ${v}`)
}
const token = (name: string): number[] => color(tokens.match(new RegExp(`\\n\\s*${name}: ([^;]+);`))![1])

/** WCAG's contrast ratio of two colours. */
function contrast(a: number[], b: number[]): number {
  const lum = (c: number[]) => {
    const [r, g, bl] = c.map((x) => (x / 255 <= 0.04045 ? x / 255 / 12.92 : ((x / 255 + 0.055) / 1.055) ** 2.4))
    return 0.2126 * r + 0.7152 * g + 0.0722 * bl
  }
  const [hi, lo] = [lum(a), lum(b)].sort((x, y) => y - x)
  return (hi + 0.05) / (lo + 0.05)
}

describe('a refused request’s note in the screen bar (#117)', () => {
  it('stands in the bar, which is on night', () => {
    expect(read('../src/ui.tsx')).toContain('class="screen-bar screen-bar--sticky stratum--night stratum--grain"')
    expect(read('../src/screens/dapp-refused.tsx')).toContain('class="note note--danger"')
  })

  it('keeps a red bar that can be seen on night, and a title that can be read', () => {
    const night = token('--stratum-night')
    // the note's bar: a mark, at least 3:1 (--state-danger itself is 2.6:1 there)
    expect(ruleIn(css, '.stratum--night .note--danger')).toContain('border-inline-start-color: var(--state-danger-night);')
    expect(contrast(token('--state-danger-night'), night)).toBeGreaterThanOrEqual(3)
    expect(contrast(token('--state-danger'), night)).toBeLessThan(3)
    // its title in night's danger text, its words in night's text: at least 4.5:1
    expect(ruleIn(css, '.note--danger .note__title')).toContain('color: var(--text-danger);')
    const onNight = (name: string) => ruleIn(tokens, '.stratum--night').match(new RegExp(`${name}: (var\\(--[a-z0-9-]+\\))`))![1]
    expect(contrast(color(onNight('--text-danger')), night)).toBeGreaterThanOrEqual(4.5)
    expect(contrast(color(onNight('--text-main')), night)).toBeGreaterThanOrEqual(4.5)
  })

  it('unsticks the bar while it holds a note, so the note scrolls away with the screen; a note inside a dialog is none of the bar’s', () => {
    expect(ruleIn(css, '.screen-bar--sticky')).toContain('position: sticky;')
    expect(ruleIn(css, '.screen-bar--sticky:has(.note:not(dialog .note, .bar-sheet .note))')).toContain('position: relative;')
    // the refused request's note stands in the bar itself, in no dialog
    expect(read('../src/screens/dapp-refused.tsx')).not.toContain('<dialog')
  })
})
