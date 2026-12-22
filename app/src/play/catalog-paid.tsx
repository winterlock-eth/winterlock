// The payment's end as the play page tries it (play/states-paid.ts; the drawing is play/paid-art.ts):
// the Payment screen with an idea's picture in the place of the blocks, and the transaction bar with
// its small one in the place of the loading bands. Everything else is the wallet's own: the bar, the
// amount, the words (screens/send-result.tsx) and the strip's row (screens/submit-strip.tsx). Nothing
// is sent and nothing here is in the wallet. A run goes through its steps and starts again.

import { useEffect, useRef, useState } from 'preact/hooks'
import { parseEther } from 'viem'
import { shownName } from '../lib/account-networks'
import { PosterFigure } from '../screens/safe-home'
import { RESULT_TEXTS } from '../screens/send-result'
import { SUBMIT_TEXTS } from '../screens/submit-strip'
import { CopyValue, DETAIL_TEXTS } from '../screens/activity-detail'
import { AddrPic, Glyph, NetworkMark, Screen, ScreenFoot, ShortAddr } from '../ui'
import { type Idea, type Ink, type Phase, type Size, advance, drawPaid, motionAt } from './paid-art'
import { BOB, CHAIN, WAITING_HASH } from './world'

/** What a state shows (play/states-paid.ts): the idea, the steps its run goes through or the one it
 * stands at, the check at the end (of characters, wide as first drawn or in its true proportions, or
 * a drawn one), and the picture still, as with reduced motion. */
export type PaidSpec = { idea: Idea; steps: Phase[]; end?: 'code' | 'true' | 'drawn'; still?: boolean }
export const PAID: { screen: PaidSpec | null; bar: PaidSpec | null } = { screen: null, bar: null }

/** How long a run stays at each step, in ms. */
export const STAY: Record<Phase, number> = { sending: 2800, included: 2600, paid: 3400 }
const BLOCK = 21_345_678n

const CSS = `
.try-stage { display: grid; place-items: center; height: calc(14 * var(--leading-tight) * var(--text-glyph-fine) + var(--space-4)); }
.try-stage > *, .try-mark > *, .try-words > *, .try-swap > * { grid-area: 1 / 1; }
.try-stage canvas { display: block; width: 100%; height: 100%; min-height: 0; }
.try-check { fill: none; stroke: currentColor; stroke-width: 3; stroke-dasharray: 1; stroke-dashoffset: 1; color: var(--state-amber); }
.try-check { transition: stroke-dashoffset var(--duration-fill) var(--ease) calc(var(--beat) * 1.35); }
[data-phase="paid"] .try-check { stroke-dashoffset: 0; }
[data-phase]:not([data-phase="paid"]) .try-check { visibility: hidden; transition: none; }
.try-stage .try-check { width: var(--space-10); height: var(--space-10); }
.try-state, .try-swap, .try-words { display: grid; }
.try-foot { display: grid; gap: var(--space-2); width: 100%; }
.try-swap > *, .try-words > * { transition: opacity var(--duration-light) var(--ease), visibility var(--duration-light); }
.try-swap > [aria-hidden="true"], .try-words > [aria-hidden="true"] { visibility: hidden; opacity: 0; }
.try-mark { display: grid; place-items: center; flex: none; width: var(--space-9); height: var(--space-7); }
.try-mark canvas { display: block; width: 100%; height: 100%; }
.try-mark .try-check { width: var(--space-6); height: var(--space-6); }
.submit-strip .try-words > .is-paid { color: var(--state-amber-text-dark); font-weight: var(--weight-semibold); }
@media (height < 43.75rem) {
  .try-stage { height: calc(7 * var(--leading-tight) * var(--text-glyph-fine) + var(--space-4)); }
  .try-stage .try-check { width: var(--space-9); height: var(--space-9); }
}
@media (prefers-reduced-motion: reduce) { .try-check, .try-swap > *, .try-words > * { transition: none; } }
.is-still :is(.try-check, .try-swap > *, .try-words > *) { transition: none; }
`

const asksStill = () => matchMedia('(prefers-reduced-motion: reduce)').matches

/** The tokens' colours as numbers, and the code face. */
function readInk(el: Element): Ink {
  const style = getComputedStyle(el)
  const probe = document.createElement('span')
  document.body.append(probe)
  const rgb = (token: string) => {
    probe.style.color = style.getPropertyValue(token)
    return getComputedStyle(probe).color.match(/[\d.]+/g)!.slice(0, 3).map(Number)
  }
  const ink = { violetBright: rgb('--state-violet-text-dark'), violetMid: rgb('--bar-violet'), muted: rgb('--ink-muted-night'), amber: rgb('--state-amber'), font: style.getPropertyValue('--font-mono') }
  probe.remove()
  return ink
}

/** The step a run is at. */
function usePhase(steps: Phase[]): Phase {
  const [n, setN] = useState(0)
  const at = steps[n % steps.length]
  useEffect(() => {
    if (steps.length < 2) return
    const timer = setTimeout(() => setN(n + 1), STAY[at])
    return () => clearTimeout(timer)
  }, [n])
  return at
}

/** The picture at `phase`: each frame a step on; still, that phase's own frame. */
function Picture(props: { spec: PaidSpec; phase: Phase; size: Size }) {
  const { spec, size } = props
  const ref = useRef<HTMLCanvasElement>(null)
  const phase = useRef(props.phase)
  const motion = useRef(motionAt(props.phase))
  const still = !!spec.still || asksStill()
  // a run that starts again starts at Sending's own frame
  if (props.phase === 'sending' && phase.current === 'paid') motion.current = motionAt('sending')
  phase.current = props.phase
  const draw = () => {
    const canvas = ref.current
    if (!canvas) return
    const { width, height } = canvas.getBoundingClientRect()
    const dpr = Math.min(devicePixelRatio || 1, 2)
    canvas.width = Math.round(width * dpr)
    canvas.height = Math.round(height * dpr)
    const ctx = canvas.getContext('2d')!
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0)
    const fits = size === 'big' && matchMedia('(height < 43.75rem)').matches ? 'short' : size
    drawPaid(ctx, width, height, spec.idea, fits, motion.current, (ink.current ??= readInk(canvas)), size === 'bar' || spec.end === 'drawn', spec.end === 'true')
  }
  const ink = useRef<Ink>()
  useEffect(() => {
    if (still) return
    let last = performance.now()
    let id = requestAnimationFrame(function frame(now) {
      motion.current = advance(motion.current, phase.current, Math.min(0.05, Math.max(0, (now - last) / 1000)))
      last = now
      draw()
      id = requestAnimationFrame(frame)
    })
    return () => cancelAnimationFrame(id)
  }, [])
  useEffect(() => {
    if (!still) return
    motion.current = motionAt(props.phase)
    draw()
    void document.fonts.ready.then(draw)
    addEventListener('resize', draw)
    return () => removeEventListener('resize', draw)
  }, [props.phase])
  return <canvas ref={ref} />
}

const Check = () => (
  <svg class="try-check" viewBox="0 0 24 24" aria-hidden="true" focusable="false">
    <path d="M5 12.5 9.5 17 19 7" pathLength="1" />
  </svg>
)

/** The Payment screen, 0.01 ETH to Bob. Its foot keeps its two rows in every step: Back to Home, and
 * Check receipt, whose place Transaction details takes once it is paid. */
export function PaidScreen({ spec }: { spec: PaidSpec }) {
  const phase = usePhase(spec.steps)
  const paid = phase === 'paid'
  // without a step for the block, Paid comes with the block, as the wallet has it, and isn't final yet
  const settling = !spec.steps.includes('included')
  const [mark, glyph, words, note] =
    phase === 'sending'
      ? (['pending', 'state-part', RESULT_TEXTS.sending, RESULT_TEXTS.sendingNote] as const)
      : phase === 'included'
        ? (['pending', 'state-part', RESULT_TEXTS.inBlock(BLOCK), RESULT_TEXTS.inBlockNote] as const)
        : (['protected', 'state-yes', RESULT_TEXTS.paid, settling ? RESULT_TEXTS.settling : ''] as const)
  return (
    <Screen title={RESULT_TEXTS.title} back="/" testid="paid-try" data={{ phase }}>
      <style>{CSS}</style>
      <div class={`send-result ${spec.still ? 'is-still' : ''}`} data-phase={phase}>
        <div class="try-stage" aria-hidden="true">
          <Picture spec={spec} phase={phase} size="big" />
          {spec.end === 'drawn' && <Check />}
        </div>
        <section class="poster" aria-label={RESULT_TEXTS.title}>
          <PosterFigure value={parseEther('0.01')} decimals={18} unit="ETH" testid="result-amount" />
          <p class="send-result__to">
            {RESULT_TEXTS.to}
            <AddrPic address={BOB} size={16} />
            <span class="send-result__name">Bob</span>
          </p>
        </section>
        <div class="send-result__state" role="status">
          <p class={`state-mark state-mark--${mark}`} data-testid="paid-try-state">
            <Glyph id={glyph} />
            {words}
          </p>
          <p class="send-result__note">{note}</p>
        </div>
        <div class="tx-facts">
          <dl class="tx-facts__group">
            <div class="tx-facts__row">
              <dt>{RESULT_TEXTS.network}</dt>
              <dd>
                <NetworkMark chain={CHAIN} />
                {shownName(CHAIN)}
              </dd>
            </div>
            <div class="tx-facts__row">
              <dt>{RESULT_TEXTS.hash}</dt>
              <dd>
                <CopyValue text={WAITING_HASH} label={DETAIL_TEXTS.copyHash} testid="result-copy-hash">
                  <ShortAddr value={WAITING_HASH} />
                </CopyValue>
              </dd>
            </div>
          </dl>
        </div>
      </div>
      <ScreenFoot>
        <div class={`try-foot ${spec.still ? 'is-still' : ''}`}>
          <a class="btn btn--primary" href="#/">
            {RESULT_TEXTS.home}
          </a>
          <div class="try-swap">
            <button type="button" class="btn btn--secondary" aria-hidden={paid}>
              {RESULT_TEXTS.check}
            </button>
            <button type="button" class="btn btn--secondary" aria-hidden={!paid}>
              {RESULT_TEXTS.details}
            </button>
          </div>
        </div>
      </ScreenFoot>
    </Screen>
  )
}

/** The transaction bar, in the submitting strip's place and row. */
export function PaidBar({ spec }: { spec: PaidSpec }) {
  const phase = usePhase(spec.steps)
  const words = { sending: SUBMIT_TEXTS.sending, included: `${RESULT_TEXTS.inBlock(BLOCK)}…`, paid: RESULT_TEXTS.paid }
  return (
    <div class={`submit-strip stratum--night stratum--grain ${spec.still ? 'is-still' : ''}`} role="status" data-testid="paid-try-bar" data-phase={phase}>
      <style>{CSS}</style>
      <p class="submit-strip__row">
        <span class="try-mark" aria-hidden="true">
          <Picture spec={spec} phase={phase} size="bar" />
          <Check />
        </span>
        <span class="try-words">
          {spec.steps.map((s) => (
            <span key={s} class={s === 'paid' ? 'is-paid' : ''} aria-hidden={s !== phase}>
              {words[s]}
            </span>
          ))}
        </span>
      </p>
    </div>
  )
}
