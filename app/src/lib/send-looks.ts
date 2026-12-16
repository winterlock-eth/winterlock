// Open choices on Send's form, compared on the play page (design/components.css, 50): the share
// slider's look, how the address book opens beside "To" and where its close button stands. Each is
// a setting of this browser, read once a form opens; the form takes the first of each where none is
// set. The token's logo stands beside "Amount", decided (D).
//
// Kept in the settings store:
//   send:sliderLook   'track', 'bands' or 'chars' (A to C), 'hairline', 'segments' or 'underline'
//                     (D to F, quieter), 'half' (G: no stops' words, the slider on the left half
//                     under the amount, the amount in the other unit and the switch on the right);
//                     G's line in five versions, each the slider, the amount in the other unit,
//                     the switch and the balance (LINE_LOOKS): 'half-over' (G1, the balance over
//                     the line), 'half-under' (G2, under it), 'half-line' (G3, on it, after the
//                     switch), 'half-max' (G4, from G3: the slider taking the room left, the
//                     balance "Max: 0.42" before the switch, which ends the line), 'track-line'
//                     (B, A's track under a line of the switch, the amount in the other unit and
//                     the balance at its end); each shown alone, close under the amount's rule
//                     (TIGHT_OF): 'half-max-tight' (G5, G4 so), 'track-line-tight' (B so);
//                     'all' shows A to C, one under the other, 'quiet' D to F, 'quiet-half' D to G,
//                     'lines' G1, G2, G3, G4 and B
//   send:bookLook     'box', 'pictures', 'fold' or 'layer'
//   send:bookClose    'corner', 'toggle' or 'foot': the open book's close button (the box and the
//                     layer), at its top right, the book's own button turned to a cross, or a row
//                     at its foot

import { setting } from './db'

export const SLIDER_LOOKS = ['track', 'bands', 'chars', 'hairline', 'segments', 'underline', 'half', 'half-over', 'half-under', 'half-line', 'half-max', 'track-line', 'half-max-tight', 'track-line-tight'] as const
export type SliderLook = (typeof SLIDER_LOOKS)[number]
/** The looks that are a whole line (Max, 15 Dec, on G: "make three versions", and B; Q129, G4
 * from G3; Q133, G5 and B close under the amount): each holds the slider, the amount in the other
 * unit, the switch and the balance of its own. */
export const LINE_LOOKS: readonly SliderLook[] = SLIDER_LOOKS.slice(7)
export const isLine = (l: SliderLook) => LINE_LOOKS.includes(l)
/** The lines drawn close under the amount's rule (Max, 16 Dec, Q133: "reduce the gap to the
 * horizontal line of the amount [...] so it looks more connected"), each the line it is drawn
 * from: G5 is G4 so, and B so, B. Each is shown alone, never in a comparison. */
export const TIGHT_OF: Partial<Record<SliderLook, SliderLook>> = { 'half-max-tight': 'half-max', 'track-line-tight': 'track-line' }
/** The line `l` is drawn as: G4 for G5, B for B close, else `l` itself. */
export const lineOf = (l: SliderLook): SliderLook => TIGHT_OF[l] ?? l
export const isTight = (l: SliderLook) => l in TIGHT_OF
/** The looks each comparison shows, one under the other: the first three, the quieter three, the
 * quieter three with G, and G's five lines. */
export const SLIDER_SETS: Record<'all' | 'quiet' | 'quiet-half' | 'lines', readonly SliderLook[]> = { all: SLIDER_LOOKS.slice(0, 3), quiet: SLIDER_LOOKS.slice(3, 6), 'quiet-half': SLIDER_LOOKS.slice(3, 7), lines: LINE_LOOKS.filter((l) => !isTight(l)) }
export const BOOK_LOOKS = ['box', 'pictures', 'fold', 'layer'] as const
export type BookLook = (typeof BOOK_LOOKS)[number]
export const BOOK_CLOSES = ['corner', 'toggle', 'foot'] as const
export type BookClose = (typeof BOOK_CLOSES)[number]

export const SLIDER_LOOK_KEY = 'send:sliderLook'
export const BOOK_LOOK_KEY = 'send:bookLook'
export const BOOK_CLOSE_KEY = 'send:bookClose'

export interface SendLooks {
  /** the looks the form shows: one, or three or four to compare */
  sliders: readonly SliderLook[]
  book: BookLook
  close: BookClose
}

export const FIRST_LOOKS: SendLooks = { sliders: [SLIDER_LOOKS[0]], book: BOOK_LOOKS[0], close: BOOK_CLOSES[0] }

/** `v` where `list` has it, else `first`. */
const oneOf = <T extends string>(list: readonly T[], v: string | undefined, first: T): T => ((list as readonly string[]).includes(v ?? '') ? (v as T) : first)

/** The looks this browser's settings choose, the first of each where none is set. */
export async function sendLooks(db: IDBDatabase): Promise<SendLooks> {
  const [s, b, c] = await Promise.all([setting<string>(db, SLIDER_LOOK_KEY), setting<string>(db, BOOK_LOOK_KEY), setting<string>(db, BOOK_CLOSE_KEY)])
  return {
    sliders: s === 'all' || s === 'quiet' || s === 'quiet-half' || s === 'lines' ? SLIDER_SETS[s] : [oneOf(SLIDER_LOOKS, s, FIRST_LOOKS.sliders[0])],
    book: oneOf(BOOK_LOOKS, b, FIRST_LOOKS.book),
    close: oneOf(BOOK_CLOSES, c, FIRST_LOOKS.close),
  }
}
