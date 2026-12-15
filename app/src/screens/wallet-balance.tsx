import { amountAttrs, roundUnits } from '../lib/amounts'
import { posterFigureClass } from '../ui'

/** The balance on the poster: its ETH rounded down, the decimals muted where the whole part carries
 * the amount (under 1 they are the amount, so they keep the figure's ink), then the unit; exact in
 * its title. */
export function PosterFigure(props: { wei: bigint }) {
  const amount = roundUnits(props.wei, 18, 'down')
  const [whole, decimals] = amount.split('.')
  return (
    <p class={posterFigureClass(amount)} data-testid="balance-figure" {...amountAttrs(props.wei, 18, 'ETH')}>
      {decimals && whole !== '0' ? (
        <>
          {whole}
          <span class="poster__decimals">.{decimals}</span>
        </>
      ) : (
        amount
      )}{' '}
      <span class="poster__unit">ETH</span>
    </p>
  )
}

/** The horizon under the poster (design/components.css, 30): the alpenglow cut by the ridge, the
 * balance's 30 days (lib/prices.ts, ridgeShape: x in % of the line's box, y in % of the band), the
 * sky clipped to it and the ridge drawn as a line ending in a dot; flat, where the gradient reaches
 * dusk, with no line and no dot, where there are no `points`. */
export function Horizon(props: { points: { x: number; y: number }[] | null }) {
  const pts = props.points
  if (!pts)
    return (
      <div class="horizon stratum--bleed" aria-hidden="true" data-testid="horizon" data-ridge="flat">
        <div class="horizon__sky" />
      </div>
    )
  const end = pts[pts.length - 1]
  const at = (x: number) => (x === 0 ? '0' : `calc((100% - var(--space-6)) * ${Number((x / 100).toFixed(4))})`)
  const sky = ['0 0', '100% 0', `100% ${end.y}%`, `calc(100% - var(--space-6)) ${end.y}%`, ...pts.slice(0, -1).reverse().map((p) => `${at(p.x)} ${p.y}%`)].join(', ')
  return (
    <div class="horizon stratum--bleed" aria-hidden="true" data-testid="horizon" data-ridge="drawn" data-points={pts.length}>
      <div class="horizon__sky" style={{ clipPath: `polygon(${sky})` }} />
      <div class="horizon__line">
        <svg viewBox="0 0 100 100" preserveAspectRatio="none" focusable="false">
          <polyline class="horizon__ridge" points={pts.map((p) => `${p.x},${p.y}`).join(' ')} />
        </svg>
        <svg class="horizon__end" viewBox="0 0 12 12" style={{ top: `${end.y}%` }} focusable="false">
          <circle class="horizon__ring" cx="6" cy="6" r="6" />
          <circle class="horizon__dot" cx="6" cy="6" r="4" />
        </svg>
      </div>
    </div>
  )
}
