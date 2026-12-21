// The submitting strip (design/components.css, 60; Copy Option 2A, Max, 21 Dec; #364): under the
// connected site bar, or under the screen bar where a screen has none (Screen, ui.tsx,
// HeaderStrip), one row while a site's transaction or a cancellation goes out from the moment its
// signed payment is saved, and still pending after about 30 s; the whole row opens Pending
// transfer. A polite status, there from the screen's first frame and empty while nothing goes
// out; its state is lib/submit-strip.ts's.
import { useEffect, useState } from 'preact/hooks'
import { type SubmitState, submitStrip, watchSubmitStrip } from '../lib/submit-strip'
import { Chevron } from '../ui'

export const SUBMIT_TEXTS = {
  sending: 'Sending transaction…',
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

/** The strip's row for `strip`: the small loading bands, then what goes out, or "Still pending ·
 * Open" once it is late; a link to Pending transfer in every state. */
export function SubmitRow({ strip }: { strip: SubmitState }) {
  return (
    <a class="submit-strip__row" href={`#${strip.href}`} data-testid="submit-strip-row" data-state={strip.late ? 'pending' : strip.kind}>
      <span class="bands bands--small bands--loading" aria-hidden="true">
        <span class="band" />
        <span class="band" />
        <span class="band" />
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
        ) : (
          SUBMIT_TEXTS[strip.kind]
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
