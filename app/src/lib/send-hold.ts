// Send's hold (design/components.css, 3, "Hold to send"; Q174): a filled primary button held 0.9 s,
// with three progress looks compared on the play page (setting hold:look): A, a lighter slanted
// sweep across the fill; B, a progress bar along the bottom edge; C, the sweep with the label
// sliding to "Sending…". Past a warning its words end in "anyway" and it takes the filled danger
// tone (screens/send.tsx). Every other screen keeps the hold ui.tsx's HoldButton draws without a
// look.

import { setting } from './db'

/** The three filled-primary looks for Send's hold, compared on the play page. */
export const HOLD_LOOKS = ['a', 'b', 'c'] as const
export type HoldKind = (typeof HOLD_LOOKS)[number]
export const HOLD_LOOK_KEY = 'hold:look'

/** A hold as ui.tsx's HoldButton draws it with a look: a filled primary held `ms` milliseconds, in
 * `kind` (A by default). */
export type HoldLook = { ms: number; kind?: HoldKind }

/** Send's hold: held 0.9 s, as the design copy's --duration-hold-mid sets it (design/tokens.css),
 * so the button acts as its progress ends. */
export const SEND_HOLD: HoldLook = { ms: 900, kind: 'a' }

/** Send's hold in `kind`, A where omitted. */
export const sendHold = (kind: HoldKind = 'a'): HoldLook => ({ ms: SEND_HOLD.ms, kind })

/** The hold look this browser's setting chooses, A where none is set. */
export async function holdLook(db: IDBDatabase): Promise<HoldKind> {
  const v = await setting<string>(db, HOLD_LOOK_KEY).catch(() => undefined)
  return (HOLD_LOOKS as readonly string[]).includes(v ?? '') ? (v as HoldKind) : HOLD_LOOKS[0]
}
