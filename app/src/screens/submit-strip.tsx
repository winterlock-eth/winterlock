// The submitting strip (design/components.css, 60; Copy Option 2A, Max, 21 Dec; #364; the small
// picture, Sent and Paid, 22 Dec): under the
// connected site bar, or under the screen bar where a screen has none (Screen, ui.tsx,
// HeaderStrip), one row while a site's transaction or a cancellation goes out from the moment its
// signed payment is saved, a site's Sent once the relayer has put it on its way and Paid for a
// moment once the wallet verified it, and still pending after about 30 s; the whole row opens
// Pending transfer. A polite status, there from the screen's first frame and empty while nothing goes
// out; its state is lib/submit-strip.ts's.
import { useEffect, useState } from 'preact/hooks'
import { LOOKS } from '../../../design/visuals/paid.js'
import { type SubmitState, submitStrip, watchSubmitStrip } from '../lib/submit-strip'
import { Chevron } from '../ui'
import { PaidPicture } from './paid-picture'

export const SUBMIT_TEXTS = {
  sending: 'Sending transaction…',
  sent: 'Sent, waiting for its block…',
  paid: 'Paid',
  cancelling: 'Cancelling transaction…',
  still: 'Still pending',
  open: 'Open',
}

/** The strip's state, drawn again on each change (lib/submit-strip.ts). */
export function useSubmitStrip(): SubmitState | null {
  const [, setN] = useState(0)
  useEffect(() => watchSubmitStrip(() => setN((n) => n + 1)), [])
  return submitStrip()
}

/** The strip's row for `strip`: the small picture (design/visuals/paid.js), the check drawn over it
 * once Paid, then what goes out, or "Still pending · Open" once it is late; a link to Pending
 * transfer in every state. */
export function SubmitRow({ strip }: { strip: SubmitState }) {
  const at = strip.paid ? 'paid' : strip.sent ? 'sent' : strip.kind
  return (
    <a class="submit-strip__row" href={`#${strip.href}`} data-testid="submit-strip-row" data-state={strip.late ? 'pending' : at}>
      <span class="submit-strip__mark" aria-hidden="true">
        <PaidPicture look={LOOKS.bar} phase={at === 'cancelling' ? 'sending' : at} drawn />
        {strip.paid && (
          <svg class="submit-strip__check" viewBox="0 0 24 24" focusable="false">
            <path pathLength="1" d="M5 12.5 9.5 17 19 7" />
          </svg>
        )}
      </span>
      <span class={`submit-strip__words${strip.paid ? ' submit-strip__words--paid' : ''}`}>
        {strip.late ? (
          <>
            {SUBMIT_TEXTS.still}
            <span aria-hidden="true"> · </span>
            <span class="submit-strip__open">
              {SUBMIT_TEXTS.open}
              <Chevron />
            </span>
          </>
        ) : (
          SUBMIT_TEXTS[at]
        )}
      </span>
    </a>
  )
}

/** The strip, as each screen of the flat wallet holds it. */
export function SubmitStrip() {
  const strip = useSubmitStrip()
  return (
    <div class="submit-strip stratum--night stratum--grain" role="status" data-testid="submit-strip">
      {strip && <SubmitRow strip={strip} />}
    </div>
  )
}
