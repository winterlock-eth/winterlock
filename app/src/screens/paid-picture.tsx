// A payment's picture (design/visuals/paid.js, V-44): the turning field on a canvas of the 64 hex
// characters of the payment's own hash, decoration beside the words that say its state, on the Payment
// screen (send-result.tsx) and in the submitting strip (submit-strip.tsx). The hash is the Safe
// transaction's until the transaction's own is known, whose characters then take their places; where
// neither is, characters at random. It runs from the canvas's first frame until it leaves the screen.

import { useLayoutEffect, useRef, useState } from 'preact/hooks'
import { type Hex, bytesToHex } from 'viem'
import { type PaidFail, type PaidLook, type PaidPhase, paidPicture } from '../../../design/visuals/paid.js'

/** The picture that runs on each canvas, for what flies into it (pay-motion.ts). */
const PICTURES = new WeakMap<HTMLCanvasElement, ReturnType<typeof paidPicture>>()
export const pictureOf = (canvas: HTMLCanvasElement) => PICTURES.get(canvas)

/** `fail`: the way to a failure's cross; `from`: the phase it comes from (src/pay-tries.ts). */
export function PaidPicture(props: { look: PaidLook; phase: PaidPhase; hash?: Hex | null; drawn?: boolean; still?: boolean; fail?: PaidFail; from?: PaidPhase }) {
  const [random] = useState(() => bytesToHex(crypto.getRandomValues(new Uint8Array(32))))
  const hash = props.hash ?? random
  const canvas = useRef<HTMLCanvasElement>(null)
  const picture = useRef<ReturnType<typeof paidPicture>>()
  useLayoutEffect(() => {
    picture.current = paidPicture(canvas.current!, { ...props, hash })
    PICTURES.set(canvas.current!, picture.current)
    return () => picture.current!.stop()
  }, [])
  useLayoutEffect(() => picture.current!.to(props.phase), [props.phase])
  useLayoutEffect(() => picture.current!.say(hash), [hash])
  return <canvas ref={canvas} data-testid="paid-art" data-phase={props.phase} />
}
