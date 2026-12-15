// Two open choices on what waits, compared on the play page (design/components.css, 51): where
// Home's block of pending transactions stands, and the look of the mark that something waits for
// this browser's signer. Each is a setting of this browser, read once a screen opens; the screens
// take the first of each where none is set.
//
// Kept in the settings store:
//   home:waitingPlace   'top' (after the round actions) or 'foot' (after the tokens, the list cut)
//   waiting:markLook    'count', 'dot' or 'chip'

import { setting } from './db'

export const WAITING_PLACES = ['top', 'foot'] as const
export type WaitingPlace = (typeof WAITING_PLACES)[number]
export const MARK_LOOKS = ['count', 'dot', 'chip'] as const
export type MarkLook = (typeof MARK_LOOKS)[number]

export const WAITING_PLACE_KEY = 'home:waitingPlace'
export const MARK_LOOK_KEY = 'waiting:markLook'

/** At the foot, while the block shows: the token rows a list keeps, the rest under "Show more
 * tokens" (screens/safe-shared.tsx, TokenList's cut). Two, so the block ends at 668 px in Chrome's
 * side panel 690 px tall, at 320 and 360 px wide (design/components.css, 51). A list of one row
 * more stays whole, as the button and its gap stand as tall as a row. */
export const FOOT_TOKENS = 2

export interface WaitingLooks {
  place: WaitingPlace
  mark: MarkLook
}

export const FIRST_WAITING_LOOKS: WaitingLooks = { place: WAITING_PLACES[0], mark: MARK_LOOKS[0] }

/** The looks this browser's settings choose, the first of each where none is set. */
export async function waitingLooks(db: IDBDatabase): Promise<WaitingLooks> {
  const [p, m] = await Promise.all([setting<string>(db, WAITING_PLACE_KEY), setting<string>(db, MARK_LOOK_KEY)])
  return {
    place: (WAITING_PLACES as readonly string[]).includes(p ?? '') ? (p as WaitingPlace) : FIRST_WAITING_LOOKS.place,
    mark: (MARK_LOOKS as readonly string[]).includes(m ?? '') ? (m as MarkLook) : FIRST_WAITING_LOOKS.mark,
  }
}
