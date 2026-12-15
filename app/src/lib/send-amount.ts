// The amount on Send's form (screens/send.tsx; design/components.css, 4 and 50): the share slider's
// stops and the amount each sets, Max (the slider's last stop and the balance's button), the amount
// in dollars and back, and the amount field's one size. Pure: the screen keeps the amount as typed
// in the token's units, and in dollars where the person switched to them. Also the poster figure's
// three sizes and a unit's width, which lib/poster-figure.ts measures Home's balance, a token's page
// and a signing screen's amount with.

import { SIGNIFICANT, exactUnits, roundUnits } from './amounts'
import { parseUnits } from './safe'

/** The share slider's stops, in % of the balance: the last is Max, all of it. */
export const STOPS = [25, 50, 75, 100] as const

/** How near a stop a dragged share takes it, in points. */
export const SNAP = 3

/** A share dragged to `v` (0 to 100), whole, on a stop (or 0) where it is within SNAP of one. */
export function snapShare(v: number): number {
  const s = Math.min(100, Math.max(0, Math.round(v)))
  const near = [0, ...STOPS].find((x) => Math.abs(x - s) <= SNAP)
  return near ?? s
}

/** The amount at `share` % of `balance`, as the field shows it: all of it, exactly, at 100 (Max);
 * else rounded down to SIGNIFICANT digits, so it never asks for more than the share; '' at 0. */
export function amountAt(balance: bigint, share: number, decimals: number): string {
  if (share <= 0 || balance <= 0n) return ''
  if (share >= 100) return exactUnits(balance, decimals)
  return roundUnits((balance * BigInt(Math.round(share * 100))) / 10_000n, decimals, 'down')
}

/** The amount `text` in the token's smallest unit; null where it isn't an amount. */
export function unitsOf(text: string, decimals: number): bigint | null {
  try {
    return parseUnits(text, decimals)
  } catch {
    return null
  }
}

/** The share of `balance` that `text` is, 0 to 100: 0 where it isn't an amount or there is no
 * balance, 100 at and past all of it. */
export function shareOf(text: string, balance: bigint | null, decimals: number): number {
  const v = unitsOf(text, decimals)
  if (v === null || !balance || balance <= 0n) return 0
  if (v >= balance) return 100
  return Number((v * 10_000n) / balance) / 100
}

/** Dollars as typed ("812.4", "1,200") as a number; null where they aren't a plain amount. */
export function dollarsOf(text: string): number | null {
  const t = text.trim().replace(/,/g, '')
  if (!/^\d*(\.\d*)?$/.test(t) || t === '' || t === '.') return null
  return Number(t)
}

/** The token amount `usd` dollars buy at `price` dollars a token, as the field shows it: rounded
 * down to SIGNIFICANT digits, never more decimals than the token has; '' where nothing is typed or
 * it isn't an amount. */
export function tokensFor(usd: string, price: number, decimals: number): string {
  const d = dollarsOf(usd)
  if (d === null || !(price > 0)) return ''
  // to the token's decimals, at most 18 for the float's sake, then rounded down as a figure
  const places = Math.min(decimals, 18)
  const fixed = (d / price).toFixed(places)
  const v = unitsOf(fixed, decimals)
  return v === null || v === 0n ? (d === 0 ? '0' : '') : roundUnits(v, decimals, 'down', SIGNIFICANT)
}

/** What the amount `text` is worth at `price`, in dollars: two decimals, no grouping ("812.40"),
 * as a person types them; null where it isn't an amount. */
export function usdFor(text: string, decimals: number, price: number): string | null {
  const v = unitsOf(text, decimals)
  if (v === null) return null
  return (Number(exactUnits(v, decimals).replace(/,/g, '')) * price).toFixed(2)
}

/** Max, the share slider's last stop: all of the balance. The balance's line under the slider is a
 * button that takes it too. */
export const MAX = STOPS[STOPS.length - 1]

/** What the form holds once `share` % of `balance` is chosen, on the slider or, for Max, on the
 * balance's line: the amount in the token's units (amountAt), in dollars too where the token has a
 * `price`, and `max`, all of a balance there is, which the review sends whole, the relayer's fee
 * out of it where the coin sent pays it (send-max.ts). */
export function shareFill(balance: bigint, share: number, decimals: number, price: number | null): { amount: string; usd: string; max: boolean } {
  const amount = amountAt(balance, share, decimals)
  return { amount, usd: price !== null && amount ? (usdFor(amount, decimals, price) ?? '') : '', max: share >= MAX && balance > 0n }
}

/** The amount field's classes (design/components.css, 4): the figure at one size, --text-amount,
 * whatever is typed or the slider sets, so the figure never jumps; a long amount scrolls inside the
 * field, its unit in view at the row's end. */
export const AMOUNT_FIELD = 'amount-field poster__figure'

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
