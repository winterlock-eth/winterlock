// Send's hold (design/components.css, 3, "Hold to send"; Q151, A picked in Q166): amber fills the
// button from its start behind its words, "Hold to sign and send", over 0.9 s; at rest an amber
// outline. Past a warning its words end in "anyway" and it takes the danger tone (screens/send.tsx).
// Every other screen keeps the hold ui.tsx's HoldButton draws without a look.

/** A hold as ui.tsx's HoldButton draws it with a look: amber filling the button from its start
 * behind the words, held `ms` milliseconds. */
export type HoldLook = { ms: number }

/** Send's hold: held 0.9 s, as the design copy's --duration-hold-mid sets it (design/tokens.css),
 * so the button acts as its fill ends. */
export const SEND_HOLD: HoldLook = { ms: 900 }
