// The amount on Send's form (screens/send.tsx; design/components.css, 4 and 50): the share slider's
// stops and the amount each sets, Max (the slider's last stop and the balance's button), the
// balance in short on the slider's lines, the amount in dollars and back, and the amount field's
// one size. Pure: the screen keeps the amount as typed
// in the token's units, and in dollars where the person switched to them.

import { SIGNIFICANT, exactUnits, roundUnits, rowUnits } from './amounts'
import { usdText } from './prices'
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

/** The most significant digits the balance shows on the share slider's lines. */
export const BALANCE_DIGITS = 4
const THOUSANDS = ['', 'K', 'M', 'B', 'T']

/** The balance on the share slider's lines (lib/send-looks.ts, LINE_LOOKS; Max, 15 Dec: "only show
 * max 4 digits and use k or m for short"), rounded down, as a balance is: at most BALANCE_DIGITS
 * significant digits, from a thousand counted in K, M, B or T, as wallets and Activity's compact
 * figures write them ("1.234K", "12.34K", "1.234M"; past 999T, T with every digit); below a
 * thousand at most six decimals, and below 0.000001 "< 0.000001", as a row writes it (rowUnits).
 * The line keeps the exact balance in its title and its name. */
export function balanceUnits(v: bigint, decimals: number): string {
  const row = rowUnits(v, decimals)
  if (row.startsWith('<')) return row
  const whole = v.toString().length - decimals
  const g = Math.min(Math.max(Math.floor((whole - 1) / 3), 0), THOUSANDS.length - 1)
  const r = roundUnits(v, decimals + 3 * g, 'down', BALANCE_DIGITS)
  // past six decimals, the row's own figure, already short
  return g === 0 && r.includes('.') && r.length - r.indexOf('.') - 1 > 6 ? row : `${r}${THOUSANDS[g]}`
}

/** The balance in dollars on the share slider's lines, after its sign: to the cent below $1,000
 * ("239.98"), as every dollar value; from $1,000 as balanceUnits writes it ("1.35K", "12.34K"). */
export function balanceUsd(usd: number): string {
  return usd < 1000 ? usdText(usd) : balanceUnits(BigInt(Math.floor(usd * 100)), 2)
}

/** The longest amount the share slider sets below Max, of every share a drag can take
 * (snapShare), for the room G4's line keeps for the amount in the other unit while the field shows
 * dollars (screens/send.tsx, 'half-max'): its figures are as wide as each other, so the longest is
 * the widest. '' where there is no balance. */
export function widestUnits(balance: bigint, decimals: number): string {
  let widest = ''
  for (let s = 1; s < MAX; s++) {
    const share = snapShare(s)
    const a = share < MAX ? amountAt(balance, share, decimals) : ''
    if (a.length > widest.length) widest = a
  }
  return widest
}

/** The amount field's classes (design/components.css, 4): the figure at one size, --text-amount,
 * whatever is typed or the slider sets, so the figure never jumps; a long amount scrolls inside the
 * field, its unit in view at the row's end. */
export const AMOUNT_FIELD = 'amount-field poster__figure'
