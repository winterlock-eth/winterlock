// The types of paid.js, for a TypeScript page that imports it (the extension).

/** Where a payment stands, for its picture. */
export type PaidPhase = 'signatures' | 'sending' | 'sent' | 'paid' | 'failed' | 'away'

/** The ways to a failure's cross, and how many seconds each takes. */
export type PaidFail = 'gather' | 'fall' | 'quiet'
export declare const FAILS: Record<PaidFail, number>
/** How many seconds a flight into the field takes. */
export declare const FLIGHT: number
/** Where a character stood in the window before it flies into the field: its middle, its size in px
 * and its colour; `fresh`: it comes on there first. */
export interface PaidFrom {
  ch: string
  x: number
  y: number
  size: number
  color: number[]
  fresh?: boolean
}

/** How full the field is: the characters floating while it waits, and their size in px. */
export interface PaidLook {
  floating: number
  size: number
}
export declare const LOOKS: { airy: PaidLook; bar: PaidLook }

/** The cells of the check or the cross on a grid of 26 × 13, one for each of a hash's 64 characters. */
export declare function markCells(end: 'paid' | 'failed'): { c: number; r: number }[]

/** A hash's 64 hex characters, without its 0x. */
export declare const charsOf: (hash: string) => string
/** The character at place `i` while the text `from` turns into `to`, `at` of the way (0 to 1), and
 * how much of it shows. */
export declare function charAt(from: string, to: string, at: number, i: number): { ch: string; shows: number }

/** Where the picture stands: its clocks, how far it is into the wait for signatures, into Sent,
 * into its end and away (0 to 1), the colour of its end as it goes away from it, and the end it comes to. */
export interface PaidMotion {
  t: number
  turn: number
  calm: number
  sent: number
  end: number
  away: number
  lit: number
  mark: 'paid' | 'failed'
}
export declare const motionAt: (phase: PaidPhase) => PaidMotion
/** The picture `dt` seconds on, moving toward `phase`. */
export declare function advance(s: PaidMotion, phase: PaidPhase, dt: number, fail?: PaidFail): PaidMotion
/** Whether nothing moves any more: the check or the cross of `phase` stands. */
export declare const isStill: (s: PaidMotion, phase: PaidPhase) => boolean

/** A computed colour's red, green and blue, 0 to 255. */
export declare const rgbOf: (color: string) => number[]

/** Starts the picture on `canvas` at `phase`, of the 64 hex characters of `hash`; `to` moves it to
 * another phase, `say` to another hash, `stop` ends it.
 * `drawn`: the characters go at Paid, where a check is drawn over them. `still`: one still frame a
 * phase, as with reduced motion. `fail`: the way to the cross. `from`: the phase it comes from.
 * `fly`: the characters come from `from` into the field, drawn on `over`, a canvas over the whole
 * window; `done` once they are in it, or as the picture stops before. */
export declare function paidPicture(
  canvas: HTMLCanvasElement,
  o: { look: PaidLook; phase: PaidPhase; hash: string; drawn?: boolean; still?: boolean; fail?: PaidFail; from?: PaidPhase },
): { to(phase: PaidPhase): void; say(hash: string): void; fly(from: PaidFrom[], over: HTMLCanvasElement, done: () => void): void; stop(): void }
