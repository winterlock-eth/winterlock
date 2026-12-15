// Open choices on Send's form, compared on the play page (design/components.css, 50): the share
// slider's look, where the token's logo stands and how the address book opens beside "To". Each is
// a setting of this browser, read once a form opens; the form takes the first of each where none
// is set.
//
// Kept in the settings store:
//   send:sliderLook   'track', 'bands' or 'chars' (A to C), 'hairline', 'segments' or 'underline'
//                     (D to F, quieter); 'all' shows A to C, one under the other, 'quiet' D to F
//   send:logoPlace    'head', 'field', 'balance' or 'label'
//   send:bookLook     'box', 'pictures', 'fold' or 'layer'

import { setting } from './db'

export const SLIDER_LOOKS = ['track', 'bands', 'chars', 'hairline', 'segments', 'underline'] as const
export type SliderLook = (typeof SLIDER_LOOKS)[number]
/** The looks each comparison shows, one under the other: the first three, and the quieter three. */
export const SLIDER_SETS: Record<'all' | 'quiet', readonly SliderLook[]> = { all: SLIDER_LOOKS.slice(0, 3), quiet: SLIDER_LOOKS.slice(3) }
export const LOGO_PLACES = ['head', 'field', 'balance', 'label'] as const
export type LogoPlace = (typeof LOGO_PLACES)[number]
export const BOOK_LOOKS = ['box', 'pictures', 'fold', 'layer'] as const
export type BookLook = (typeof BOOK_LOOKS)[number]

export const SLIDER_LOOK_KEY = 'send:sliderLook'
export const LOGO_PLACE_KEY = 'send:logoPlace'
export const BOOK_LOOK_KEY = 'send:bookLook'

export interface SendLooks {
  /** the looks the form shows: one, or three to compare */
  sliders: readonly SliderLook[]
  logo: LogoPlace
  book: BookLook
}

export const FIRST_LOOKS: SendLooks = { sliders: [SLIDER_LOOKS[0]], logo: LOGO_PLACES[0], book: BOOK_LOOKS[0] }

/** `v` where `list` has it, else `first`. */
const oneOf = <T extends string>(list: readonly T[], v: string | undefined, first: T): T => ((list as readonly string[]).includes(v ?? '') ? (v as T) : first)

/** The looks this browser's settings choose, the first of each where none is set. */
export async function sendLooks(db: IDBDatabase): Promise<SendLooks> {
  const [s, l, b] = await Promise.all([setting<string>(db, SLIDER_LOOK_KEY), setting<string>(db, LOGO_PLACE_KEY), setting<string>(db, BOOK_LOOK_KEY)])
  return {
    sliders: s === 'all' || s === 'quiet' ? SLIDER_SETS[s] : [oneOf(SLIDER_LOOKS, s, FIRST_LOOKS.sliders[0])],
    logo: oneOf(LOGO_PLACES, l, FIRST_LOOKS.logo),
    book: oneOf(BOOK_LOOKS, b, FIRST_LOOKS.book),
  }
}
