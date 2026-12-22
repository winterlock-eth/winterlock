// A payment's picture (design/visuals/paid.js, V-44): the turning field of hex on a canvas, decoration
// beside the words that say its state, on the Payment screen (send-result.tsx) and in the submitting
// strip (submit-strip.tsx). It runs from the canvas's first frame until it leaves the screen.

import { useLayoutEffect, useRef } from 'preact/hooks'
import { type PaidLook, type PaidPhase, paidPicture } from '../../../design/visuals/paid.js'

export function PaidPicture(props: { look: PaidLook; phase: PaidPhase; drawn?: boolean; still?: boolean }) {
  const canvas = useRef<HTMLCanvasElement>(null)
  const picture = useRef<ReturnType<typeof paidPicture>>()
  useLayoutEffect(() => {
    picture.current = paidPicture(canvas.current!, props)
    return () => picture.current!.stop()
  }, [])
  useLayoutEffect(() => picture.current!.to(props.phase), [props.phase])
  return <canvas ref={canvas} data-testid="paid-art" data-phase={props.phase} />
}
