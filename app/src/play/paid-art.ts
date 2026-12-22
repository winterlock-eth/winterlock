// The payment's end as the play page tries it (play/catalog-paid.tsx; idea D7 of the design system's
// explorations/big-d2-d4, wider and lighter after Max's look): hex floating in a turning field while a
// payment is sent, slower and warmer once it is on its way, then flying together into the check once
// it is paid. Drawn on a canvas in the design system's own colours, read from its tokens; nothing
// here is in the wallet.

export type Phase = 'sending' | 'sent' | 'paid'

/** Where the picture stands: its own clocks, and how far it is into Sent and into Paid (0 to 1). */
export type Motion = { t: number; hexPhase: number; turn: number; sent: number; paid: number }
export type Ink = Record<'violetBright' | 'violetMid' | 'muted' | 'amber', number[]> & { font: string }

/** How full the field is: the characters floating while it waits, and their size in px. */
export type Look = { floating: number; size: number }
export const LOOKS = {
  airy: { floating: 64, size: 11 },
  sparse: { floating: 32, size: 13 },
  bar: { floating: 14, size: 8 },
  barSparse: { floating: 8, size: 9 },
} satisfies Record<string, Look>

type Point = [number, number]
type Particle = { x: number; y: number; z: number; home: Point; mark: string; seed: number; warm: number; speed: number; phase: number }

const HEX = '0123456789abcdef'
const RAMP = ' .:-=+*%#'
/** The check as state-yes draws it (design/icons.svg), on a grid of characters. */
const CHECK: [Point, Point][] = [
  [[5, 12.5], [9.5, 17]],
  [[9.5, 17], [19, 7]],
]
const COLS = 28
const ROWS = 14
const HALF = 1.5
/** a character of the code face is 0.6 of its size wide, and its row 1.2 of it tall */
const WIDE = 0.6
const TALL = 1.2

const lerp = (a: number, b: number, t: number) => a + (b - a) * t
const clamp01 = (v: number) => Math.max(0, Math.min(1, v))
const smoothstep = (a: number, b: number, x: number) => {
  const t = clamp01((x - a) / (b - a))
  return t * t * (3 - 2 * t)
}
const hash = (a: number, b: number) => {
  let x = Math.imul(a + 1, 374761393) ^ Math.imul(b + 1, 668265263)
  x = Math.imul(x ^ (x >>> 13), 1274126177)
  return ((x ^ (x >>> 16)) >>> 0) / 4294967296
}
const toSeg = (px: number, py: number, [ax, ay]: Point, [bx, by]: Point) => {
  const [dx, dy] = [bx - ax, by - ay]
  const t = clamp01(((px - ax) * dx + (py - ay) * dy) / (dx * dx + dy * dy))
  return Math.hypot(px - (ax + t * dx), py - (ay + t * dy))
}

/** The check's characters: each cell's column and row, and the character for how much of it the
 * check covers. */
export function checkCells(): { c: number; r: number; mark: string }[] {
  const cells = []
  for (let r = 0; r < ROWS; r++)
    for (let c = 0; c < COLS; c++) {
      let hits = 0
      for (let i = 0; i < 9; i++) {
        const px = 2 + ((c + ((i % 3) + 0.5) / 3) / COLS) * 20
        const py = 2 + ((r + (Math.floor(i / 3) + 0.5) / 3) / ROWS) * 20
        if (Math.min(...CHECK.map(([a, b]) => toSeg(px, py, a, b))) <= HALF) hits++
      }
      if (hits) cells.push({ c, r, mark: RAMP[Math.max(1, Math.round((hits / 9) * 8))] })
    }
  return cells
}

/** A particle's place in the field: spread through a ball by a sequence that leaves no gaps and no
 * clumps, however few of the first ones show. */
function float(i: number): Omit<Particle, 'home' | 'mark'> {
  const at = (step: number) => (0.5 + (i + 1) * step) % 1
  const around = at(0.8191725134) * Math.PI * 2
  const up = Math.acos(2 * at(0.6710436067) - 1)
  const out = Math.cbrt(at(0.5497004779))
  return {
    x: out * Math.sin(up) * Math.cos(around),
    y: out * Math.cos(up),
    z: out * Math.sin(up) * Math.sin(around),
    seed: hash(i, 7), warm: hash(i, 41), speed: 0.35 + hash(i, 53) * 0.55, phase: hash(i, 61) * Math.PI * 2,
  }
}

const CELLS = checkCells()
/** The check's own characters, in an order that spreads any first part of them over the whole mark. */
const FIELD: Particle[] = CELLS.map((cell, i) => ({ cell, order: hash(i, 97) }))
  .sort((a, b) => a.order - b.order)
  .map(({ cell }, i) => ({ ...float(i), home: [(cell.c + 0.5 - COLS / 2) * WIDE, (cell.r + 0.5 - ROWS / 2) * TALL] as Point, mark: cell.mark }))

const mix = (a: number[], b: number[], t: number, alpha: number) => `rgba(${[0, 1, 2].map((i) => Math.round(lerp(a[i], b[i], clamp01(t)))).join(',')},${clamp01(alpha).toFixed(3)})`

/** One frame on `w` x `h`: the look's first characters float over the whole of it, fading before its
 * edges; at Paid every character of the check comes to its cell, or, where a drawn check ends it
 * (`drawn`), they meet in the middle and go. */
export function drawPaid(ctx: CanvasRenderingContext2D, w: number, h: number, look: Look, s: Motion, ink: Ink, drawn: boolean) {
  ctx.clearRect(0, 0, w, h)
  ctx.textAlign = 'center'
  ctx.textBaseline = 'middle'
  const home = smoothstep(0, 0.5, s.paid)
  const yaw = s.turn * (1 - home)
  const pitch = (0.26 * Math.sin(s.t * 0.55) + 0.14) * (1 - home)
  const [cosY, sinY, cosX, sinX] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)]
  // the check as tall as the room lets it be, and no larger than reads as one picture
  const mark = Math.min(11, (h * 0.98) / (ROWS * TALL), (w * 0.8) / (COLS * WIDE))
  const cadence = lerp(3.4, 1.4, s.sent)
  const frame: { x: number; y: number; z: number; size: number; color: string; ch: string }[] = []
  FIELD.forEach((p, i) => {
    const floats = i < look.floating
    if (!floats && (drawn || home === 0)) return
    const sway = 0.05 * (1 - 0.55 * s.sent) * (1 - home)
    const x0 = p.x + Math.sin(s.t * p.speed + p.phase) * sway
    const y0 = p.y + Math.cos(s.t * p.speed * 0.85 + p.phase) * sway
    const x1 = x0 * cosY + p.z * sinY
    const z1 = p.z * cosY - x0 * sinY
    const y1 = y0 * cosX - z1 * sinX
    const z = (y0 * sinX + z1 * cosX) * (1 - home)
    const near = 3.4 / (3.4 + z)
    const [toX, toY] = drawn ? [0, 0] : [p.home[0] * mark, p.home[1] * mark]
    const x = lerp(x1 * near * w * 0.38, toX, home)
    const y = lerp(y1 * near * h * 0.4, toY, home)
    const close = clamp01((1 - z) / 2)
    const edge = 1 - smoothstep(0.82, 1, Math.max(Math.abs(x) / (w / 2), Math.abs(y) / (h / 2)))
    const waits = lerp(0.28, 1, close ** 1.2) * edge
    const alpha = drawn ? waits * (1 - smoothstep(0.35, 0.62, s.paid)) : lerp(floats ? waits : 0, 1, home)
    if (alpha <= 0.02) return
    const warm = lerp(s.sent * smoothstep(0.35, 0.8, close) * (p.warm > 0.45 ? 1 : 0.25), 1, smoothstep(0.02, 0.3, s.paid))
    const settled = !drawn && s.paid > 0.3 + p.seed * 0.12
    const ch = settled ? p.mark : HEX[(Math.floor(p.seed * 16) + Math.floor(s.hexPhase * cadence + p.seed * 16)) % 16]
    const cool = close > 0.6 ? ink.violetBright : close > 0.3 ? ink.violetMid : ink.muted
    frame.push({ x: w / 2 + x, y: h / 2 + y, z, size: lerp(look.size * lerp(0.75, 1.25, close), drawn ? look.size : mark, home), color: mix(cool, ink.amber, warm, alpha), ch })
  })
  // the nearer characters over the farther ones
  for (const f of frame.sort((a, b) => b.z - a.z)) {
    ctx.font = `500 ${f.size.toFixed(1)}px ${ink.font}`
    ctx.fillStyle = f.color
    ctx.fillText(f.ch, f.x, f.y)
  }
}

export const motionAt = (phase: Phase): Motion => ({ t: 0.8, hexPhase: 0, turn: 0.4, sent: phase === 'sending' ? 0 : 1, paid: phase === 'paid' ? 1 : 0 })

const toward = (v: number, to: number, by: number) => (v < to ? Math.min(to, v + by) : Math.max(to, v - by))

/** The picture `dt` seconds on, moving toward `phase`: about 1 s into Sent, 1.35 s to Paid's last
 * frame, its check whole after half of that. */
export function advance(s: Motion, phase: Phase, dt: number): Motion {
  const to = motionAt(phase)
  const sent = toward(s.sent, to.sent, dt / 0.95)
  const paid = toward(s.paid, to.paid, dt / (to.paid > s.paid ? 1.35 : 0.65))
  const pace = lerp(1, 0.42, sent) * (1 - smoothstep(0, 0.2, paid))
  return { t: s.t + dt, hexPhase: s.hexPhase + dt * Math.max(0.15, pace), turn: s.turn + dt * 0.6 * pace, sent, paid }
}
