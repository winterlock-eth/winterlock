// The types of paid.js, for a TypeScript page that imports it (the extension).

/** The grid's columns and rows, and the beat its times keep, in ms. */
export declare const COLS: number
export declare const ROWS: number
export declare const BEAT: number

/** A cell of the blocks: its hex (hex) and the hex it switches to while it waits (alt), when it
 * shows (fill) and first switches (swap), in ms from the picture's start; once it ends, its
 * character then (a space where none), amber (the check's) or danger (the cross's), and when it
 * changes (at), in ms from the end. */
export interface BlocksCell {
  ch: string
  amber: boolean
  danger: boolean
  hex: string
  alt: string
  fill: number
  swap: number
  at: number
}

/** The blocks at `end` as their cells, `rows` rows of `cols` (ROWS of COLS; a short panel's half the
 * grid), row by row. */
export declare function blocksArt(end: 'waiting' | 'paid' | 'failed', cols?: number, rows?: number): BlocksCell[]
