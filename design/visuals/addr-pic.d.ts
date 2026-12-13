// The types of addr-pic.js, for a TypeScript page that imports it (the extension).

/** The picture's palette, light to dark: the names of --picture-1 to --picture-5. */
export declare const PICTURE_COLOURS: readonly string[]

/** The picture's model: the top, middle and bottom bands' indexes into PICTURE_COLOURS, and the two
 * ridges' heights in each of the 8 columns. */
export interface Strata {
  colours: number[]
  upper: number[]
  lower: number[]
}

/** `hash`: keccak-256 of the address's 20 bytes; its first 8 bytes are read. */
export declare function strata(hash: Uint8Array): Strata

/** The three shapes to draw in a viewBox of 0 0 8 8, in order: each a token's name for var() and a path. */
export declare function picture(hash: Uint8Array): { fill: string; d: string }[]

/** The picture as SVG markup, `size` px square. */
export declare function pictureSvg(hash: Uint8Array, size: number): string

/** The # mark in one colour, and its viewBoxes for the badge and for the # after an address. */
export declare const CUE: { path: string; badge: string; text: string }
