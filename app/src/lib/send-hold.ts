// Send's hold (design/components.css, 3, "Hold to send"; Q151, A picked in Q166): amber fills the
// button from its start behind its words, "Hold to sign and send", over 0.9 s; at rest an amber
// outline. Past a warning its words end in "anyway" and it takes the danger tone (screens/send.tsx).
// Every other screen keeps the hold ui.tsx's HoldButton draws without a look.

/** How a hold fills, as ui.tsx's HoldButton draws it; Send's is 'fill', amber filling the button
 * from its start behind the words. */
export type HoldFill = 'fill' | 'line' | 'ring'
/** How long a hold is held: the design system's --duration-hold-mid. */
export type HoldLength = 'mid'
export type HoldLook = { fill: HoldFill; length: HoldLength }

/** Each length in milliseconds, as the design copy's token sets it (design/tokens.css), so the
 * button acts as its fill ends. */
export const HOLD_LENGTHS: Record<HoldLength, number> = { mid: 900 }

/** Send's hold: the fill, held 0.9 s. */
export const SEND_HOLD: HoldLook = { fill: 'fill', length: 'mid' }
