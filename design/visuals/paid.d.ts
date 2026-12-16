// The types of paid.js, for a TypeScript page that imports it (the extension).

/** The grid's columns and rows, and the beat its times keep, in ms. */
export declare const COLS: number
export declare const ROWS: number
export declare const BEAT: number

/** A cell of the grid: its character at the end (a space where none), whether it is amber, the hex
 * it shows first (the check alone), when it changes, and when the ring reaches it (the mark alone),
 * in ms from the picture's start. */
export interface PaidCell {
  ch: string
  amber: boolean
  hex?: string
  at: number
  ring: number | null
}

/** The picture `look` as its cells, ROWS rows of COLS, row by row. */
export declare function paidArt(look: 'mark' | 'check'): PaidCell[]

/** A cell of the blocks: the check's hex (hex) and the hex it switches to while it waits (alt),
 * when it shows (fill) and first switches (swap), in ms from the picture's start; once it ends, its
 * character then, amber (the check's) or danger (the cross's), and when it changes (at), in ms from
 * the end. */
export interface BlocksCell extends PaidCell {
  hex: string
  alt: string
  danger: boolean
  fill: number
  swap: number
}

/** The blocks at `end` as their cells, ROWS rows of COLS, row by row. */
export declare function blocksArt(end: 'waiting' | 'paid' | 'failed'): BlocksCell[]
