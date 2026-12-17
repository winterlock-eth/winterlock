// Amounts as the screens show them: at most about SIGNIFICANT significant digits, and never fewer
// than the whole part has, rounded the way the amount means to the member: what leaves up (a
// transfer out, an allowance, a fee; below 0.000001, "less than 0.000001": outUnits), what comes in
// and what is held down, to the nearest where it can be either. A poster figure (Home's balance in
// ETH, a token's page, a signing screen's single amount) has less room, 48 px in the 288 px the
// 320 px side panel leaves, so it shows at most six decimals and "< 0.00001" below that
// (posterUnits); a line of text wraps and keeps the finer floor, so a fee on a cheap network keeps
// its figure, and a row's figure, a token's on Home or an amount in Activity, keeps the line's
// floor in the poster's form, "< 0.000001" (rowUnits; #202). A fee, and the most a transaction pays for its sending, shows FEE_SIGNIFICANT
// digits only (feeUnits): its figure changes from one quote to the next, and more digits invite
// comparing them (#83). An amount the member typed is shown exactly in a line (exactUnits); on Send's
// review's poster it keeps the posters' rule, exact under Details (#202). The exact amount goes in
// the element's title and data-value (amountAttrs, and ui.tsx's Amount). Pure: lib/safe.ts names the
// variants the screens call.

/** How many significant digits an amount shows, unless its whole part has more. */
export const SIGNIFICANT = 6

/** 'up': away from zero (a fee, an "at most"); 'down': toward zero (a balance); 'near': half away
 * from zero (anything else). */
export type Rounding = 'up' | 'down' | 'near'

/** `v` in units of `decimals`, exactly: 1234567890n with 6 decimals is "1,234.56789". */
export function exactUnits(v: bigint, decimals: number): string {
  const neg = v < 0n
  const a = neg ? -v : v
  const base = 10n ** BigInt(decimals)
  const whole = a / base
  const frac = decimals > 0 ? (a % base).toString().padStart(decimals, '0').replace(/0+$/, '') : ''
  return `${neg ? '-' : ''}${whole.toLocaleString('en-US')}${frac ? '.' + frac : ''}`
}

/** `v` in units of `decimals`, to `digits` significant digits (all of the whole part's stay),
 * rounded as `how` says. A nonzero amount never shows as 0: its first digit always stays. */
export function roundUnits(v: bigint, decimals: number, how: Rounding = 'near', digits = SIGNIFICANT): string {
  const neg = v < 0n
  const a = neg ? -v : v
  const len = a.toString().length
  const whole = Math.max(len - decimals, 0)
  const drop = len - Math.max(digits, whole)
  let r = a
  if (drop > 0) {
    const unit = 10n ** BigInt(drop)
    const rest = a % unit
    r = a - rest
    if (rest > 0n && (how === 'up' || (how === 'near' && rest * 2n >= unit))) r += unit
  }
  return exactUnits(neg ? -r : r, decimals)
}

/** The smallest amount that leaves which shows as a number: below it, "less than" it. */
export const LEAST_SHOWN = '0.000001'

/** An amount that leaves, for reading: rounded up, and "less than 0.000001" where it is smaller
 * than that (it would show 0 at six decimals), never 0 for something that leaves. */
export function outUnits(v: bigint, decimals: number, digits = SIGNIFICANT): string {
  const a = v < 0n ? -v : v
  if (a > 0n && decimals > 6 && a < 10n ** BigInt(decimals - 6)) return `less than ${LEAST_SHOWN}`
  return roundUnits(v, decimals, 'up', digits)
}

/** The smallest amount a poster shows as a number: below it, "< 0.00001" (posterUnits). */
export const POSTER_LEAST = '0.00001'

/** The most decimals a poster's amount shows, and a token's row's. */
export const POSTER_DECIMALS = 6

/** `v` as a figure on its own writes it: SIGNIFICANT digits and at most POSTER_DECIMALS decimals,
 * rounded as `how` says, and a nonzero amount below 1 at the `floor`-th decimal as "< 0.0…1" (a
 * no-break space after the sign). The whole part keeps every digit. */
function figureUnits(v: bigint, decimals: number, how: 'down' | 'up', floor: number): string {
  if (v > 0n && decimals > floor && v < 10n ** BigInt(decimals - floor)) return `<\u00a0${exactUnits(1n, floor)}`
  const cut = decimals > POSTER_DECIMALS ? 10n ** BigInt(decimals - POSTER_DECIMALS) : 1n
  const rest = v % cut
  return roundUnits(v - rest + (how === 'up' && rest > 0n ? cut : 0n), decimals, how)
}

/** An amount as a poster figure writes it (figureUnits): rounded down for an amount held (Home's
 * balance in ETH, a token's page), up for what leaves (a signing screen's single amount,
 * PosterAmount; #202), and a nonzero amount below POSTER_LEAST as "< 0.00001", so it keeps to one
 * line with its unit in the 320 px side panel at the long size: "0.000000000001" was 370 px of the
 * 288 the panel leaves, "< 0.00001 WETH" is 287 (#199). */
export function posterUnits(v: bigint, decimals: number, how: 'down' | 'up' = 'down'): string {
  return figureUnits(v, decimals, how, 5)
}

/** An amount as a row writes it (figureUnits): rounded down for an amount held (a token's row on
 * Home) and what came in, up for what left (Activity's rows), at most six decimals as a poster,
 * and a nonzero amount below LEAST_SHOWN, the floor of a line, as "< 0.000001": the row's figure,
 * DM Mono at 14 px, doesn't wrap, and a 320 px side panel leaves it and its token's symbol 192 px.
 * 1 wei, "0.000000000000000001 ETH", was 201.6 px, and "less than 0.000001 ETH" would be 184.8
 * beside "ETH"'s 30.2; "< 0.000001 WETH" is 126.0 and "0.123456 WETH" 109.2, beside "WETH"'s 44.3
 * (#202). */
export function rowUnits(v: bigint, decimals: number, how: 'down' | 'up' = 'down'): string {
  return figureUnits(v, decimals, how, 6)
}

/** How many significant digits a fee shows, unless its whole part has more. */
export const FEE_SIGNIFICANT = 3

/** A fee, or the most a transaction pays for its sending, for reading: what leaves (outUnits), to
 * FEE_SIGNIFICANT significant digits. */
export function feeUnits(v: bigint, decimals: number): string {
  return outUnits(v, decimals, FEE_SIGNIFICANT)
}

/** The fee feeUnits shows, in the smallest unit: `v` rounded up to FEE_SIGNIFICANT significant
 * digits, or 0.000001 where it shows "less than 0.000001"; never less than `v`. An exact amount and
 * this add up to a total at most that matches the figures beside it. */
export function feeCeiling(v: bigint, decimals: number): bigint {
  if (v <= 0n) return v
  if (decimals > 6 && v < 10n ** BigInt(decimals - 6)) return 10n ** BigInt(decimals - 6)
  const len = v.toString().length
  const drop = len - Math.max(FEE_SIGNIFICANT, len - decimals)
  if (drop <= 0) return v
  const unit = 10n ** BigInt(drop)
  return v % unit ? v - (v % unit) + unit : v
}

/** The attributes that carry an amount exactly beside its rounded text: the exact amount and
 * `unit` in the title (shown on hover), and the amount in the smallest unit in data-value. */
export function amountAttrs(v: bigint, decimals: number, unit: string): { title: string; 'data-value': string } {
  return { title: `${exactUnits(v, decimals)}${unit ? ` ${unit}` : ''}`, 'data-value': v.toString() }
}
