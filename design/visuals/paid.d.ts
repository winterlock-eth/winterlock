// The types of paid.js, for a TypeScript page that imports it (the extension).

/** Where a payment stands, for its picture. */
export type PaidPhase = 'signatures' | 'sending' | 'sent' | 'paid' | 'failed'

/** How full the field is: the characters floating while it waits, and their size in px. */
export interface PaidLook {
  floating: number
  size: number
}
export declare const LOOKS: { airy: PaidLook; bar: PaidLook }

/** The characters of the check or the cross, on a grid of 28 × 14. */
export declare function markCells(end: 'paid' | 'failed'): { c: number; r: number; mark: string }[]

/** Where the picture stands: its clocks, how far it is into the wait for signatures, into Sent and
 * into its end (0 to 1), and the end it comes to. */
export interface PaidMotion {
  t: number
  hexPhase: number
  turn: number
  calm: number
  sent: number
  end: number
  mark: 'paid' | 'failed'
}
export declare const motionAt: (phase: PaidPhase) => PaidMotion
/** The picture `dt` seconds on, moving toward `phase`. */
export declare function advance(s: PaidMotion, phase: PaidPhase, dt: number): PaidMotion
/** Whether nothing moves any more: the check or the cross of `phase` stands. */
export declare const isStill: (s: PaidMotion, phase: PaidPhase) => boolean

/** A computed colour's red, green and blue, 0 to 255. */
export declare const rgbOf: (color: string) => number[]

/** Starts the picture on `canvas` at `phase`; `to` moves it to another phase, `stop` ends it.
 * `drawn`: the characters go at Paid, where a check is drawn over them. `still`: one still frame a
 * phase, as with reduced motion. */
export declare function paidPicture(
  canvas: HTMLCanvasElement,
  o: { look: PaidLook; phase: PaidPhase; drawn?: boolean; still?: boolean },
): { to(phase: PaidPhase): void; stop(): void }
