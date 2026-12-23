// The submitting strip (design/components.css, 60; Copy Option 2A, Max, 21 Dec; #364; the small
// picture, 22 Dec; what it did in one word, 23 Dec): under the
// connected site bar, or under the screen bar where a screen has none (Screen, ui.tsx,
// HeaderStrip), one row while a site's transaction or a cancellation goes out from the moment its
// signed payment is saved, a site's waiting for its block once the relayer has put it on its way
// (never "Sent": that is an end's word), and for a moment what it did once the wallet verified it, and
// still pending after about 30 s; the whole row opens Pending transfer. A polite status, there from the screen's first frame and empty while nothing goes
// out; its state is lib/submit-strip.ts's.
import { useEffect, useState } from 'preact/hooks'
import { LOOKS } from '../../../design/visuals/paid.js'
import { type SubmitState, submitStrip, watchSubmitStrip } from '../lib/submit-strip'
import { Chevron } from '../ui'
import { PaidPicture } from './paid-picture'

export const SUBMIT_TEXTS = {
  sending: 'Sending transaction…',
  sent: 'Waiting for its block…',
  /** what a site's transaction did, as far as the wallet knows (lib/site-done.ts) */
  done: { sent: 'Sent', swapped: 'Swapped', staked: 'Staked', done: 'Done' },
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
 * at its end, coming to its word in one motion, then what goes out, or "Still pending · Open" once it is late; a link to Pending
 * transfer in every state. */
export function SubmitRow({ strip }: { strip: SubmitState }) {
  const at = strip.sent ? 'sent' : strip.kind
  return (
    <a class={`submit-strip__row${strip.done ? ' submit-strip__row--done' : ''}`} href={`#${strip.href}`} data-testid="submit-strip-row" data-state={strip.late ? 'pending' : strip.done ? 'done' : at}>
      <span class="submit-strip__mark" aria-hidden="true">
        <PaidPicture look={LOOKS.bar} phase={strip.done ? 'paid' : at === 'cancelling' ? 'sending' : at} hash={strip.hash} drawn />
        {strip.done && (
          <svg class="submit-strip__check" viewBox="0 0 24 24" focusable="false">
            <path pathLength="1" d="M5 12.5 9.5 17 19 7" />
          </svg>
        )}
      </span>
      <span class="submit-strip__words">
        {strip.late ? (
          <>
            {SUBMIT_TEXTS.still}
            <span aria-hidden="true"> · </span>
            <span class="submit-strip__open">
              {SUBMIT_TEXTS.open}
              <Chevron />
            </span>
          </>
        ) : strip.done ? (
          SUBMIT_TEXTS.done[strip.done]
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
