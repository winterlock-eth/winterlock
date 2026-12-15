// The amount on Send's form (screens/send.tsx; design/components.css, 4 and 50): the share slider's
// stops and the amount each sets, the amount in dollars and back, and the amount field's size. Pure:
// the screen keeps the amount as typed in the token's units, and in dollars where the person
// switched to them.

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

/** How many characters the amount field's figure holds with its unit before it steps down: its
 * weight is twice its characters (digits, group commas and point) plus its unit's, as a unit at half
 * the figure's size takes about half a digit a letter. Measured with the fonts' shaping at 320 px,
 * where the field is 288 px: Bricolage Grotesque Bold's tabular digits are 40.6 px at the poster
 * size, 27.7 px at the long one, 14.2 px at the longer one; "ETH" at half size 67 px, "USDC" 96.
 * Up to POSTER_WEIGHT the figure keeps the poster size ("1000 USDC" 266 px, "12345 ETH" 278), up to
 * LONG_WEIGHT the long size ("0.1234 ETH" 205 px, "12345678 ETH" 276), past it the longer size,
 * its unit kept at the long size's half, and past what that holds (about 15 characters beside
 * "USDC", 288 px) the figure scrolls inside the field. */
export const POSTER_WEIGHT = 13
export const LONG_WEIGHT = 20

/** The amount field's classes for `figure` as typed and its `unit` ("ETH", "USDC"; "$" where it
 * leads the figure in dollars): the poster size, then two steps down, each by 24 px of the type
 * scale (design/components.css, 4). */
export function amountFieldClass(figure: string, unit: string): string {
  const weight = 2 * figure.length + unit.length
  return weight <= POSTER_WEIGHT ? 'poster__figure' : weight <= LONG_WEIGHT ? 'poster__figure poster__figure--long' : 'poster__figure poster__figure--longer'
}
