// A figure on the poster (design/components.css, 30 and 35): Home's balance, in ETH or in dollars,
// the amount held on a token's page, and a signing screen's single amount. It keeps one line in
// Chrome's 320 px side panel: it steps down twice, 72, 48 and 24 px (STEPS), each step decided from
// the fonts' advances; past the 24 px size's room an amount of a billion or more is written in compact
// notation ("1.23B"), still at 24 px, so a larger amount never takes a larger size; and a token's
// symbol too long for what is left is cut, "…" in its place. The screens keep the exact amount in
// the figure's title and for a screen reader. Pure.

import { compactUnits } from './activity'
import { exactUnits, posterUnits } from './amounts'
import { posterUsdText } from './prices'

/** The poster figure's three sizes, largest first (design/components.css, 30): its classes, and its
 * parts' widths in px, measured from Bricolage Grotesque Bold at each size's optical size with the
 * display tracking: a tabular digit, a group comma, the point, the "$" before the figure at half
 * its size, and the unit's size (half the figure's, the long size's half at the longer size). */
export const STEPS = [
  { cls: 'poster__figure', px: 72, digit: 40.6, comma: 11.4, point: 14.5, sign: 21.3, unit: 36 },
  { cls: 'poster__figure poster__figure--long', px: 48, digit: 27.7, comma: 7.9, point: 9.8, sign: 14.7, unit: 24 },
  { cls: 'poster__figure poster__figure--longer', px: 24, digit: 14.2, comma: 4.1, point: 5.0, sign: 7.6, unit: 24 },
] as const

/** Each capital's width in Bricolage Grotesque Bold at 24 px, A to Z, as a unit is most often a
 * token's symbol in capitals; a lower-case letter's on average; anything else as wide as "W". At
 * 36 px a unit takes half again (its optical size a little narrower: "USDC" 96.4 px, counted 98). */
const CAPS_24 = [16.6, 16.2, 16.2, 16.6, 14.7, 14.0, 17.1, 17.1, 6.9, 8.8, 16.3, 12.0, 22.2, 18.3, 17.2, 15.3, 17.2, 16.1, 15.5, 13.5, 17.2, 16.0, 23.4, 16.5, 15.2, 13.6]
const LOWER_24 = 13.4
const OTHER_24 = 23.4

/** The width of `unit` after the figure, at `px`. */
export function unitWidth(unit: string, px: number): number {
  let w = 0
  for (const ch of unit) {
    const c = ch.charCodeAt(0)
    w += c >= 65 && c <= 90 ? CAPS_24[c - 65] : c >= 97 && c <= 122 ? LOWER_24 : OTHER_24
  }
  return (w * px) / 24
}

/** The room a poster figure has in Chrome's 320 px side panel: the screen's 288 px. */
export const POSTER_ROOM = 288

/** From a billion up, an amount past the smallest size's room is written in compact notation. */
export const COMPACT_FROM = 1_000_000_000

/** The poster's own glyphs at each of STEPS' sizes, in px, measured as STEPS' are (Bricolage
 * Grotesque Bold at the size's optical size, shaped, the display tracking on the figure): the
 * space between the figure and its unit and the no-break space of "< 0.00001", both at the
 * figure's size; "<"; compact notation's B and T; the "$" before a figure in dollars, at half the
 * figure's size with no tracking. */
const GLYPHS = [
  { space: 13.6, '<': 34.1, B: 43.2, T: 36.3, sign: 22.5 },
  { space: 9.4, '<': 23.3, B: 30.0, T: 25.1, sign: 15.2 },
  { space: 4.9, '<': 12.0, B: 15.6, T: 13.0, sign: 7.8 },
] as const

/** The width in px of a poster figure written `text`, at STEPS[`step`]'s size, with `unit` after it
 * or, in `dollars`, the "$" before it. */
export function posterWidth(step: number, text: string, unit: string, dollars = false): number {
  const s = STEPS[step]
  const g = GLYPHS[step]
  let w = dollars ? g.sign : 0
  for (const ch of text)
    w +=
      ch === ',' ? s.comma
      : ch === '.' ? s.point
      : ch >= '0' && ch <= '9' ? s.digit
      : ch === ' ' || ch === ' ' ? g.space
      : ch === '<' || ch === 'B' || ch === 'T' ? g[ch]
      : unitWidth(ch, s.px)
  return unit ? w + g.space + unitWidth(unit, s.unit) : w
}

/** A poster figure as it shows: its classes, its text, its unit (cut where it doesn't fit), and
 * whether either differs from the exact amount, so a screen reader hears that instead. */
export interface PosterFit {
  cls: string
  text: string
  unit: string
  rounded: boolean
}

/** The poster figure for `text` and `unit`: the largest of STEPS' sizes whose line fits
 * POSTER_ROOM; past the smallest, `compact` where the amount has it (a billion or more), at the
 * smallest size, its unit cut to what is left. `exact`: the amount written exactly. */
export function posterFit(text: string, unit: string, exact: string, compact: string | null, dollars = false): PosterFit {
  const step = STEPS.findIndex((_, i) => posterWidth(i, text, unit, dollars) <= POSTER_ROOM)
  const last = STEPS.length - 1
  const t = step < 0 && compact !== null ? compact : text
  let u = unit
  while (u.length > 1 && posterWidth(last, t, u === unit ? u : `${u}…`, dollars) > POSTER_ROOM) u = u.slice(0, -1)
  const shown = u === unit ? u : `${u}…`
  return { cls: STEPS[step < 0 ? last : step].cls, text: t, unit: shown, rounded: t !== exact || shown !== unit }
}

/** An amount as the poster shows it, written by the posters' rule (amounts.ts, posterUnits), in
 * compact notation from a billion where it must be (activity.ts, compactUnits): rounded down for an
 * amount held (Home's balance in ETH, a token's page), up for what leaves (a signing screen's single
 * amount, PosterAmount). */
export function amountFigure(value: bigint, decimals: number, unit: string, how: 'down' | 'up' = 'down'): PosterFit {
  const big = value >= 10n ** BigInt(decimals) * BigInt(COMPACT_FROM)
  return posterFit(posterUnits(value, decimals, how), unit, exactUnits(value, decimals), big ? compactUnits(value, decimals, how) : null)
}

/** The balance in dollars as the poster shows it, after its "$": no cents from $1,000,000 up
 * (prices.ts, posterUsdText), in compact notation from a billion where it must be. `exact`: the
 * value with its cents. */
export function usdFigure(usd: number, exact: string): PosterFit {
  return posterFit(posterUsdText(usd), '', exact, usd >= COMPACT_FROM ? compactUnits(BigInt(Math.floor(usd * 100)), 2) : null, true)
}
