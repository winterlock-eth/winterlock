// Send's hold in four looks to compare (design/components.css, 3, "Hold to send"; Q151), set by
// this browser's setting send:holdLook. Each look is how the hold fills, how long it is held and
// the words inside the button; with a warning the words end in "anyway". Where none is set,
// Send's review keeps the hold every other screen has (ui.tsx, HoldButton).

import { setting } from './db'

/** How the hold fills: 'fill', amber fills the button from its start behind the words; 'line', a
 * thin line under the button; 'ring', a ring round a round icon at the button's start. */
export type HoldFill = 'fill' | 'line' | 'ring'
/** How long the hold is held: the design system's --duration-hold-short, -mid and -long. */
export type HoldLength = 'short' | 'mid' | 'long'
export type HoldLook = { fill: HoldFill; length: HoldLength }

/** Each length in milliseconds, as the design copy's tokens set it (design/tokens.css), so the
 * button acts as its fill ends. */
export const HOLD_LENGTHS: Record<HoldLength, number> = { short: 600, mid: 900, long: 1200 }

/** The looks: A, the fill, "Hold to sign and send", 0.9 s; B, the fill, "Press and hold to send",
 * 1.2 s; C, the line, "Hold to sign and send", 0.6 s; D, the ring, "Hold to send", 0.9 s: beside
 * the ring, "Hold to sign and send anyway" doesn't fit 320 px on one line. */
export const SEND_HOLDS = {
  a: { fill: 'fill', length: 'mid', words: 'Hold to sign and send' },
  b: { fill: 'fill', length: 'long', words: 'Press and hold to send' },
  c: { fill: 'line', length: 'short', words: 'Hold to sign and send' },
  d: { fill: 'ring', length: 'mid', words: 'Hold to send' },
} as const satisfies Record<string, HoldLook & { words: string }>
export type SendHold = keyof typeof SEND_HOLDS
export const SEND_HOLD_KEY = 'send:holdLook'

/** The look this browser's setting chooses; null where none is set. */
export async function sendHold(db: IDBDatabase): Promise<SendHold | null> {
  const v = await setting<string>(db, SEND_HOLD_KEY).catch(() => undefined)
  return v && Object.hasOwn(SEND_HOLDS, v) ? (v as SendHold) : null
}

/** The words inside the button for `look`, with "anyway" past a warning. */
export const holdWords = (look: SendHold, warned: boolean) => `${SEND_HOLDS[look].words}${warned ? ' anyway' : ''}`
