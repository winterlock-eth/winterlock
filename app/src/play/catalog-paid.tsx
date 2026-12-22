// The payment's end as the play page tries it (play/states-paid.ts; the drawing is play/paid-art.ts):
// the Payment screen with the turning field in the place of the blocks, in the middle of the room over
// the amount, which stands on the buttons with everything under it, and the transaction bar with a
// small one in the place of the loading bands. Everything else is the wallet's own: the bar, the
// amount, the words (screens/send-result.tsx) and the strip's row (screens/submit-strip.tsx). Nothing
// is sent and nothing here is in the wallet. A run goes through its steps and starts again.

import { useEffect, useRef, useState } from 'preact/hooks'
import { parseEther } from 'viem'
import { shownName } from '../lib/account-networks'
import { PosterFigure } from '../screens/safe-home'
import { RESULT_TEXTS } from '../screens/send-result'
import { SUBMIT_TEXTS } from '../screens/submit-strip'
import { CopyValue, DETAIL_TEXTS } from '../screens/activity-detail'
import { CHAINS } from '../lib/chains'
import { explorerName } from '../lib/activity'
import { AddrPic, Glyph, NetworkMark, Screen, ScreenFoot, ShortAddr, icon } from '../ui'
import { type Ink, LOOKS, type Phase, advance, drawPaid, motionAt } from './paid-art'
import { BOB, CHAIN, WAITING_HASH } from './world'

/** What a state shows (play/states-paid.ts): how full the picture is, the steps its run goes through or
 * the one it stands at, a drawn check at the end in the place of the one of characters, and the
 * picture still, as with reduced motion. */
export type PaidSpec = { look: keyof typeof LOOKS; steps: Phase[]; drawn?: boolean; still?: boolean }
export const PAID: { screen: PaidSpec | null; bar: PaidSpec | null } = { screen: null, bar: null }

/** How long a run stays at each step, in ms. */
export const STAY: Record<Phase, number> = { sending: 2600, sent: 3600, paid: 3400 }

/** The steps' words: the relayer has it and puts it on its way (its status "sent") before it is in a
 * block, where the wallet says Paid. */
const WORDS: Record<Phase, { screen: string; note: string; bar: string }> = {
  sending: { screen: RESULT_TEXTS.sending, note: 'Handing it to the relayer.', bar: SUBMIT_TEXTS.sending },
  sent: { screen: 'Sent', note: RESULT_TEXTS.sendingNote, bar: 'Sent, waiting for its block…' },
  paid: { screen: RESULT_TEXTS.paid, note: RESULT_TEXTS.settling, bar: RESULT_TEXTS.paid },
}

const CSS = `
.try-result { flex: 1; }
.try-stage { position: relative; display: grid; place-items: center; flex: 1; min-height: calc(7 * var(--leading-tight) * var(--text-glyph-fine) + var(--space-4)); margin-inline: calc(-1 * var(--screen-side)); }
.try-stage > *, .try-mark > *, .try-words > *, .try-swap > * { grid-area: 1 / 1; }
.try-stage canvas { position: absolute; inset: 0; width: 100%; height: 100%; }
.try-explorer { display: inline-grid; place-items: center; width: var(--space-7); height: var(--space-7); margin: calc(-1 * var(--space-1)) calc(-1 * var(--space-2)) calc(-1 * var(--space-1)) 0; color: var(--text-muted); }
.try-explorer:is(:hover, :focus-visible) { color: var(--text-main); }
.try-explorer svg { width: var(--space-4); height: var(--space-4); }
.try-hash { display: inline-flex; align-items: center; gap: var(--space-1); }
.try-check { fill: none; stroke: currentColor; stroke-width: 3; stroke-dasharray: 1; stroke-dashoffset: 1; color: var(--state-amber); }
.try-check { transition: stroke-dashoffset var(--duration-fill) var(--ease) calc(var(--beat) * 1.35); }
[data-phase="paid"] .try-check { stroke-dashoffset: 0; }
[data-phase]:not([data-phase="paid"]) .try-check { visibility: hidden; transition: none; }
.try-stage .try-check { width: var(--space-10); height: var(--space-10); }
.try-swap, .try-words { display: grid; }
.try-foot { display: grid; gap: var(--space-2); width: 100%; }
.try-swap > *, .try-words > * { transition: opacity var(--duration-light) var(--ease), visibility var(--duration-light); }
.try-swap > [aria-hidden="true"], .try-words > [aria-hidden="true"] { visibility: hidden; opacity: 0; }
.try-mark { display: grid; place-items: center; flex: none; width: var(--space-10); height: var(--space-8); }
.try-mark canvas { display: block; width: 100%; height: 100%; }
.try-mark .try-check { width: var(--space-6); height: var(--space-6); }
.submit-strip .try-words > .is-paid { color: var(--state-amber-text-dark); font-weight: var(--weight-semibold); }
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
    const color = getComputedStyle(probe).color
    // a mixed colour comes as color(srgb …), each part from 0 to 1
    return color.match(/[\d.]+/g)!.slice(0, 3).map((n) => Number(n) * (color.startsWith('color(') ? 255 : 1))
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
function Picture(props: { spec: PaidSpec; phase: Phase }) {
  const { spec } = props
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
    drawPaid(ctx, width, height, LOOKS[spec.look], motion.current, (ink.current ??= readInk(canvas)), !!spec.drawn)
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
  const url = `${CHAINS.find((c) => c.id === CHAIN)!.explorer}/tx/${WAITING_HASH}`
  return (
    <Screen title={RESULT_TEXTS.title} back="/" testid="paid-try" data={{ phase }}>
      <style>{CSS}</style>
      <div class={`send-result try-result ${spec.still ? 'is-still' : ''}`} data-phase={phase}>
        <div class="try-stage" aria-hidden="true">
          <Picture spec={spec} phase={phase} />
          {spec.drawn && <Check />}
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
          <p class={`state-mark state-mark--${paid ? 'protected' : 'pending'}`} data-testid="paid-try-state">
            <Glyph id={paid ? 'state-yes' : 'state-part'} />
            {WORDS[phase].screen}
          </p>
          <p class="send-result__note">{WORDS[phase].note}</p>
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
                <span class="try-hash">
                  <CopyValue text={WAITING_HASH} label={DETAIL_TEXTS.copyHash} testid="result-copy-hash">
                    <ShortAddr value={WAITING_HASH} />
                  </CopyValue>
                  <a class="try-explorer" href={url} target="_blank" rel="noreferrer noopener" aria-label={`${DETAIL_TEXTS.view(explorerName(url)!)}${DETAIL_TEXTS.newTab}`}>
                    <svg aria-hidden="true" focusable="false">
                      <use href={icon('nav-external')} />
                    </svg>
                  </a>
                </span>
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
  return (
    <div class={`submit-strip stratum--night stratum--grain ${spec.still ? 'is-still' : ''}`} role="status" data-testid="paid-try-bar" data-phase={phase}>
      <style>{CSS}</style>
      <p class="submit-strip__row">
        <span class="try-mark" aria-hidden="true">
          <Picture spec={spec} phase={phase} />
          <Check />
        </span>
        <span class="try-words">
          {spec.steps.map((s) => (
            <span key={s} class={s === 'paid' ? 'is-paid' : ''} aria-hidden={s !== phase}>
              {WORDS[s].bar}
            </span>
          ))}
        </span>
      </p>
    </div>
  )
}
