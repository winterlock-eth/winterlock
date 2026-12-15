// Two open choices on Send's form, compared on the play page (design/components.css, 50): the share
// slider's look and where the token's logo stands. Each is a setting of this browser, read once a
// form opens; the form takes the first of each where none is set.
//
// Kept in the settings store:
//   send:sliderLook   'track', 'bands' or 'chars'; 'all' shows the three, one under the other
//   send:logoPlace    'head', 'field' or 'balance'

import { setting } from './db'

export const SLIDER_LOOKS = ['track', 'bands', 'chars'] as const
export type SliderLook = (typeof SLIDER_LOOKS)[number]
export const LOGO_PLACES = ['head', 'field', 'balance'] as const
export type LogoPlace = (typeof LOGO_PLACES)[number]

export const SLIDER_LOOK_KEY = 'send:sliderLook'
export const LOGO_PLACE_KEY = 'send:logoPlace'

export interface SendLooks {
  /** the looks the form shows: one, or the three to compare */
  sliders: readonly SliderLook[]
  logo: LogoPlace
}

export const FIRST_LOOKS: SendLooks = { sliders: [SLIDER_LOOKS[0]], logo: LOGO_PLACES[0] }

/** The looks this browser's settings choose, the first of each where none is set. */
export async function sendLooks(db: IDBDatabase): Promise<SendLooks> {
  const [s, l] = await Promise.all([setting<string>(db, SLIDER_LOOK_KEY), setting<string>(db, LOGO_PLACE_KEY)])
  return {
    sliders: s === 'all' ? SLIDER_LOOKS : (SLIDER_LOOKS as readonly string[]).includes(s ?? '') ? [s as SliderLook] : FIRST_LOOKS.sliders,
    logo: (LOGO_PLACES as readonly string[]).includes(l ?? '') ? (l as LogoPlace) : FIRST_LOOKS.logo,
  }
}
