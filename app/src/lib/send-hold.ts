// Send's hold (design/components.css, 3, "Hold to send"; A, Q215): a filled primary button held
// 0.9 s while a lighter slanted sweep crosses its fill. Past a warning its words end in "anyway"
// and it takes the filled danger tone (screens/send.tsx). Every other screen keeps the hold
// ui.tsx's HoldButton draws without a look.

/** A hold as ui.tsx's HoldButton draws it with a look: a filled primary held `ms` milliseconds. */
export type HoldLook = { ms: number }

/** Send's hold: A, held 0.9 s, as the design copy's --duration-hold-mid sets it
 * (design/tokens.css), so the button acts as its sweep ends. */
export const SEND_HOLD: HoldLook = { ms: 900 }
