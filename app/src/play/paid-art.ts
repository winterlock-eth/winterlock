// The payment's end as the play page tries it (play/catalog-paid.tsx; ideas D2, D4 and D7 of the design
// system's explorations/big-d2-d4): hex moving while a payment is sent, slower and warmer once it is
// in a block, then the check once it is paid. Drawn on a canvas in the design system's own colours,
// read from its tokens; nothing here is in the wallet. The picture has three sizes: the Payment
// screen's, 28 x 14, its half on a short panel, 14 x 7, and the transaction bar's, 10 x 4.

export const IDEAS = ['d7', 'd2', 'd4'] as const
export type Idea = (typeof IDEAS)[number]
export type Phase = 'sending' | 'included' | 'paid'
export type Size = 'big' | 'short' | 'bar'

/** Where the picture stands: its own clocks, and how far it is into the block and into Paid (0 to 1). */
export type Motion = { t: number; hexPhase: number; rotY: number; wInc: number; wPaid: number }
export type Ink = Record<'violetBright' | 'violetMid' | 'muted' | 'amber', number[]> & { font: string }

type Ctx = CanvasRenderingContext2D
type Point = [number, number]
type Cell = { c: number; r: number; u: number; v: number; dx: number; dy: number; dist: number; hits: number; onCheck: boolean; checkCh: string; seed: number; chunkSeed: number }
type Particle = { x0: number; y0: number; z0: number; tx: number; ty: number; onCheck: boolean; checkCh: string; seed: number; warmRank: number; driftSpeed: number; driftPhase: number }
type Art = { meta: Cell[]; cloud: Particle[]; cols: number; rows: number; isBig: boolean }

const HEX = '0123456789abcdef'
const RAMP = ' .:-=+*%#'
const CHECK_SEGS: [Point, Point][] = [
  [[5, 12.5], [9.5, 17]],
  [[9.5, 17], [19, 7]],
]
const GLYPH_HALF = 1.5
const GLYPH_BOX = [2, 2, 20]

const lerp = (a: number, b: number, t: number) => a + (b - a) * t
const clamp01 = (v: number) => Math.max(0, Math.min(1, v))
const smoothstep = (a: number, b: number, x: number) => {
  const t = clamp01((x - a) / (b - a))
  return t * t * (3 - 2 * t)
}

function mixRgb(c1: number[], c2: number[], t: number, alpha: number) {
  const k = clamp01(t)
  const [r, g, b] = [0, 1, 2].map((i) => Math.round(lerp(c1[i], c2[i], k)))
  return `rgba(${r},${g},${b},${clamp01(alpha).toFixed(3)})`
}

const hash = (a: number, b: number) => {
  let x = Math.imul(a + 1, 374761393) ^ Math.imul(b + 1, 668265263)
  x = Math.imul(x ^ (x >>> 13), 1274126177)
  return ((x ^ (x >>> 16)) >>> 0) / 4294967296
}

const toSeg = (px: number, py: number, [ax, ay]: Point, [bx, by]: Point) => {
  const dx = bx - ax, dy = by - ay
  const t = clamp01(((px - ax) * dx + (py - ay) * dy) / (dx * dx + dy * dy))
  return Math.hypot(px - (ax + t * dx), py - (ay + t * dy))
}

function buildGridMeta(cols: number, rows: number, chunkW: number, chunkH: number): Cell[] {
  const [bx, by, size] = GLYPH_BOX
  const out: Cell[] = []
  for (let r = 0; r < rows; r++) {
    for (let c = 0; c < cols; c++) {
      const u = (c + 0.5) / cols
      const v = (r + 0.5) / rows
      const dx = (u - 0.5) * 2
      const dy = (v - 0.5) * 2
      const dist = Math.hypot(dx * 0.92, dy * 1.05)
      let hits = 0
      for (let sy = 0; sy < 3; sy++) {
        for (let sx = 0; sx < 3; sx++) {
          const px = bx + ((c + (sx + 0.5) / 3) / cols) * size
          const py = by + ((r + (sy + 0.5) / 3) / rows) * size
          if (Math.min(...CHECK_SEGS.map(([a, b]) => toSeg(px, py, a, b))) <= GLYPH_HALF) hits++
        }
      }
      const checkCh = hits ? RAMP[Math.max(1, Math.round((hits / 9) * 8))] : ' '
      const cc = Math.floor(c / chunkW)
      const cr = Math.floor(r / chunkH)
      const chunkId = cc + cr * Math.ceil(cols / chunkW)
      out.push({
        c, r, u, v, dx, dy, dist,
        hits,
        onCheck: hits > 0,
        checkCh,
        seed: hash(c * 3 + 1, r * 5 + 7),
        chunkSeed: hash(chunkId, 23),
      })
    }
  }
  return out
}

// Build 3D volumetric hex cloud for the "3D Matrix Window" option:
// a see-through field of several depths behind the window.
// Check-mark points live cleanly in the cloud and fly smoothly onto z=0 at their exact V-44 check coordinates on Paid.
function build3DCloud(meta: Cell[], extraDepthCount: number): Particle[] {
  const particles: Particle[] = []
  // 1. Assign every V-44 check cell a 3D home coordinate inside the rotating depth field
  for (let i = 0; i < meta.length; i++) {
    const m = meta[i]
    if (!m.onCheck) continue
    // Spread check points organically through 3D volume (ellipsoidal depth shell, not a cube!)
    const theta = hash(i, 11) * Math.PI * 2
    const phi = Math.acos(2 * hash(i, 17) - 1)
    const rad = 0.2 + Math.cbrt(hash(i, 29)) * 0.5
    particles.push({
      x0: rad * Math.sin(phi) * Math.cos(theta) * 0.8,
      y0: rad * Math.cos(phi) * 0.6,
      z0: rad * Math.sin(phi) * Math.sin(theta) * 0.75,
      // Exact target on the z=0 focal plane (matching 28x14 / 10x4 check mark)
      tx: (m.u - 0.5) * 2,
      ty: (m.v - 0.5) * 2,
      onCheck: true,
      checkCh: m.checkCh,
      seed: m.seed,
      warmRank: hash(i, 41),
      driftSpeed: 0.35 + hash(i, 53) * 0.55,
      driftPhase: hash(i, 61) * Math.PI * 2,
    })
  }
  // 2. Add ambient see-through depth particles distributed through deep foreground + background layers
  for (let j = 0; j < extraDepthCount; j++) {
    const theta = hash(j + 400, 13) * Math.PI * 2
    const phi = Math.acos(2 * hash(j + 400, 19) - 1)
    const rad = 0.15 + Math.cbrt(hash(j + 400, 31)) * 0.5
    particles.push({
      x0: rad * Math.sin(phi) * Math.cos(theta) * 0.85,
      y0: rad * Math.cos(phi) * 0.62,
      z0: rad * Math.sin(phi) * Math.sin(theta) * 0.8,
      tx: 0,
      ty: 0,
      onCheck: false,
      checkCh: ' ',
      seed: hash(j + 400, 7),
      warmRank: hash(j + 400, 43),
      driftSpeed: 0.25 + hash(j + 400, 59) * 0.65,
      driftPhase: hash(j + 400, 67) * Math.PI * 2,
    })
  }
  return particles
}

// Draw D2 (Organic Blob Implode) or D4 (Block-Blob Morph) on crisp DPR canvas with one state running into the next.
function drawGridOption(ctx: Ctx, w: number, h: number, dirId: 'd2' | 'd4', art: Art, s: Motion, ink: Ink, realEnd: boolean) {
  const { meta, cols, rows, isBig } = art
  ctx.clearRect(0, 0, w, h)
  const fontSize = isBig ? 9.5 : 6.2
  const cellW = isBig ? Math.min(w / cols, fontSize * 0.62) : w / cols
  const padY = isBig ? 8 : 2
  const cellH = (h - padY * 2) / rows
  const startX = (w - cellW * cols) / 2
  const startY = padY

  ctx.font = `${isBig ? 400 : 500} ${fontSize}px ${ink.font}`
  ctx.textAlign = 'center'
  ctx.textBaseline = 'middle'

  const t = s.t
  const wInc = s.wInc;   // 0 (sending) to 1 (in block)
  const wPaid = s.wPaid; // 0 (waiting) to 1 (paid)

  // Smoothly slowed hex-flip cadence as we move Sending -> In block
  const cadence = lerp(dirId === 'd4' ? 3.2 : 3.7, 1.5, wInc)

  for (let i = 0; i < meta.length; i++) {
    const m = meta[i]
    const step = Math.floor(s.hexPhase * cadence + (dirId === 'd4' ? m.chunkSeed : m.seed) * 16)
    const ch = HEX[(Math.floor(m.seed * 16) + step) % 16]

    let alpha = 0
    let warmAmt = 0
    let brightAmt = 0
    let outCh = ch

    if (dirId === 'd2') {
      // --- Sending metaballs ---
      const bx1 = 0.37 + 0.16 * Math.sin(t * 1.7)
      const by1 = 0.46 + 0.15 * Math.cos(t * 1.3)
      const bx2 = 0.63 + 0.15 * Math.cos(t * 1.4)
      const by2 = 0.54 + 0.16 * Math.sin(t * 1.85)
      // Smoothly pull the two orbiting cores inward toward (0.5, 0.5) as wInc goes from 0 to 1
      const mx1 = lerp(bx1, 0.5 + 0.04 * Math.sin(t * 1.0), wInc)
      const my1 = lerp(by1, 0.5 + 0.03 * Math.cos(t * 0.9), wInc)
      const mx2 = lerp(bx2, 0.5 - 0.04 * Math.sin(t * 1.0), wInc)
      const my2 = lerp(by2, 0.5 - 0.03 * Math.cos(t * 0.9), wInc)
      const d1 = Math.hypot((m.u - mx1) * 2.15, (m.v - my1) * 1.85)
      const d2 = Math.hypot((m.u - mx2) * 2.15, (m.v - my2) * 1.85)
      const breath = 0.5 + 0.5 * Math.sin(t * 1.5)
      const spread = lerp(4.2, 3.1 - 0.45 * breath, wInc)
      const field = Math.exp(-d1 * d1 * spread) + Math.exp(-d2 * d2 * spread) * lerp(1.0, 0.45, wInc)
      const edge = 1 - smoothstep(0.72, 1.24, m.dist)
      const procA = clamp01(field * lerp(0.76, 0.9, wInc) * (0.24 + 0.76 * edge))
      const procBright = smoothstep(0.45, 1.1, field)
      const procWarm = wInc * smoothstep(0.55, 0.95, field)

      if (wPaid <= 0.001) {
        alpha = procA
        brightAmt = procBright
        warmAmt = procWarm
      } else {
        // Smooth 2-stage implode -> bloom driven continuously by wPaid (0 -> 1)
        const p = wPaid
        if (p < 0.5) {
          const k = smoothstep(0, 0.5, p)
          const shrink = lerp(1.3, 0.16, k)
          const ring = shrink - m.dist
          const implodeA = ring < -0.15 ? 0 : ring < 0.25 ? clamp01((ring + 0.15) / 0.4) : Math.max(procA, 0.8)
          alpha = lerp(procA, implodeA, smoothstep(0, 0.18, p))
          warmAmt = lerp(procWarm, 1, smoothstep(0.05, 0.35, p))
          brightAmt = Math.max(procBright, k)
        } else {
          const k = smoothstep(0.5, 1.0, p)
          warmAmt = 1
          brightAmt = 1
          if (realEnd) {
            const inner = 1 - smoothstep(0.08, 0.36, m.dist)
            alpha = inner * (1 - smoothstep(0, 0.65, k))
          } else {
            const bloomR = 0.12 + k * 1.32
            if (m.onCheck) {
              const reveal = 1 - smoothstep(bloomR - 0.25, bloomR + 0.08, m.dist)
              alpha = reveal
              outCh = reveal > 0.22 ? m.checkCh : ch
            } else {
              alpha = (1 - smoothstep(0, 0.42, k)) * (1 - smoothstep(0.1, 0.34, m.dist))
            }
          }
        }
      }
    } else {
      // D4: Coherent 2x2 block-blob chunks from Sending to In block to Paid
      const edge = 1 - smoothstep(0.66, 1.24, m.dist)
      const waveSend = Math.sin(t * 2.7 + m.chunkSeed * Math.PI * 2 + m.u * 2.2)
      const sendA = (waveSend > -0.2 ? (0.36 + edge * 0.64) * (waveSend > 0.55 ? 1 : 0.72) : 0.1 * edge)
      const sendBright = waveSend > 0.55 ? 1 : waveSend > -0.2 ? 0.45 : 0

      const pulseInc = Math.sin(t * 1.25 + m.chunkSeed * Math.PI * 2)
      const lockedAmber = m.chunkSeed > 0.58 && edge > 0.32 ? 1 : 0
      const incA = (lockedAmber || pulseInc > -0.35) ? (0.44 + edge * 0.56) * (lockedAmber ? 0.96 : 0.72) : 0.14 * edge
      const incBright = pulseInc > 0.4 ? 0.9 : 0.42

      // Smoothly blend Sending -> In block
      const procA = lerp(sendA, incA, wInc)
      const procBright = lerp(sendBright, incBright, wInc)
      const procWarm = lerp(0, lockedAmber, wInc)

      if (wPaid <= 0.001) {
        alpha = procA
        brightAmt = procBright
        warmAmt = procWarm
      } else {
        const p = wPaid
        if (m.onCheck) {
          const lock = smoothstep(0.05, 0.42, p)
          warmAmt = lerp(procWarm, 1, smoothstep(0.08 + m.chunkSeed * 0.18, 0.45 + m.chunkSeed * 0.18, p))
          brightAmt = Math.max(procBright, lock)
          const settled = p > 0.25 + m.chunkSeed * 0.36
          outCh = settled ? m.checkCh : ch
          if (realEnd) {
            const handoff = 1 - smoothstep(0.52, 0.9, p)
            alpha = clamp01(Math.max(procA, lock) * handoff)
          } else {
            alpha = clamp01(lerp(procA, 1, lock))
          }
        } else {
          const dropStart = m.chunkSeed * 0.36
          const drop = 1 - smoothstep(dropStart, dropStart + 0.3, p)
          alpha = procA * drop
          brightAmt = procBright
          warmAmt = procWarm
        }
      }
    }

    if (alpha <= 0.02 || outCh === ' ') continue
    // Smooth colour ramp from muted -> violetMid -> violetBright -> amber (100% Alpenglow tokens)
    const baseCol = brightAmt > 0.5 ? ink.violetBright : brightAmt > 0.2 ? ink.violetMid : ink.muted
    const fill = mixRgb(baseCol, ink.amber, warmAmt, alpha)
    ctx.fillStyle = fill
    ctx.fillText(outCh, startX + (m.c + 0.5) * cellW, startY + (m.r + 0.5) * cellH)
  }
}

// Draw D7: 3D Matrix Window : looking through a window into a turning field with depth.
// Deep see-through parallax layers (near bright fast, far dim slow) that
// gently decelerate & warm on In block, then glide onto z=0 to form the check mark on Paid.
function draw3DWindow(ctx: Ctx, w: number, h: number, art: Art, s: Motion, ink: Ink, realEnd: boolean, trueCheck: boolean) {
  const { cloud, cols, isBig } = art
  // the check as tall as it is wide: its cells closer across, its characters as much smaller
  const across = trueCheck ? 0.65 : 1
  const settled = trueCheck ? 0.79 : 1
  ctx.clearRect(0, 0, w, h)
  const wInc = s.wInc
  const wPaid = s.wPaid
  // Quick, calm combine: all rotation, float and depth are gone within ~0.7 s of Paid (no whirl)
  const pSmooth = smoothstep(0, 0.5, wPaid)

  // Smoothly bring rotation angle toward 0 as wPaid -> 1 so particles glide face-on into the check
  const yaw = s.rotY * (1 - pSmooth)
  const pitch = (0.26 * Math.sin(s.t * 0.55) + 0.14) * (1 - pSmooth)
  const cosY = Math.cos(yaw), sinY = Math.sin(yaw)
  const cosX = Math.cos(pitch), sinX = Math.sin(pitch)

  // Perspective camera settings: looking into a deep window
  const focal = 2.55
  const halfW = (isBig ? Math.min(w * 0.4, (cols * 100) / 28) : w * 0.42)
  const halfH = (h - (isBig ? 16 : 4)) * 0.5 * 0.92
  const cx = w / 2
  const cy = h / 2

  const baseSize = isBig ? 9.5 : 6.2
  const cadence = lerp(3.4, 1.4, wInc)

  // Compute projected 3D points and depth-sort (far -> near) for authentic see-through layering
  const projected: { sx: number; sy: number; z: number; size: number; weight: number; color: string; ch: string }[] = []
  for (let i = 0; i < cloud.length; i++) {
    const pt = cloud[i]
    // Subtle organic float inside the 3D space (calms down on In block and Paid)
    const floatAmp = 0.06 * (1 - 0.55 * wInc) * (1 - pSmooth)
    const lx = pt.x0 + Math.sin(s.t * pt.driftSpeed + pt.driftPhase) * floatAmp
    const ly = pt.y0 + Math.cos(s.t * pt.driftSpeed * 0.85 + pt.driftPhase) * floatAmp
    // Gently compress depth slightly on In block
    const lz = pt.z0 * lerp(1.0, 0.82, wInc)

    // Rotate in 3D around Y then X
    const rx = lx * cosY + lz * sinY
    const rz1 = -lx * sinY + lz * cosY
    const ry = ly * cosX - rz1 * sinX
    const rz = ly * sinX + rz1 * cosX

    let x = rx
    let y = ry
    let z = rz

    if (wPaid > 0.001) {
      if (pt.onCheck) {
        // Check-mark particles steer smoothly in 3D onto the z=0 focal plane at the check's own cells
        const fly = pSmooth
        x = lerp(rx, pt.tx * across, fly)
        y = lerp(ry, pt.ty, fly)
        z = lerp(rz, 0, fly)
      } else {
        // Background depth particles gently drift deeper away behind the window and dissolve
        const driftOut = smoothstep(0, 0.4, wPaid)
        z = rz + driftOut * 0.9
      }
    }

    const persp = focal / (focal + z + 1.15)
    // Normalize z=0 plane to scale 1.0 when settled on check mark
    const planeScale = focal / (focal + 1.15)
    const relScale = persp / planeScale

    // Perspective screen coordinates
    const sx = cx + x * halfW * relScale
    const sy = cy + y * halfH * relScale

    // Depth factor: 1 = near viewer (bright, sharp, larger), 0 = deep inside window (dim, smaller)
    const depthNorm = clamp01((1.25 - z) / 2.5)

    // Soft circular/window aperture fade so particles enter/exit smoothly at the window's edges
    const edgeDist = Math.hypot((sx - cx) / (w * 0.52), (sy - cy) / (h * 0.56))
    const windowFade = 1 - smoothstep(0.72, 1.08, edgeDist)

    // Alpha & warm colour
    let alpha = lerp(0.16, 0.96, Math.pow(depthNorm, 1.25)) * lerp(windowFade, 1, pt.onCheck ? pSmooth : 0)
    // On In block: front/inner particles gradually warm to amber
    const incWarm = wInc * smoothstep(0.42, 0.85, depthNorm) * (pt.warmRank > 0.35 ? 1 : 0.35)
    let warmAmt = incWarm

    const step = Math.floor(s.hexPhase * cadence + pt.seed * 16)
    let ch = HEX[(Math.floor(pt.seed * 16) + step) % 16]

    if (wPaid > 0.001) {
      if (pt.onCheck) {
        warmAmt = lerp(incWarm, 1, smoothstep(0.02, 0.3, wPaid))
        const settled = wPaid > 0.3 + pt.seed * 0.12
        ch = settled ? pt.checkCh : ch
        if (realEnd) {
          // Brief amber convergence then dissolve smoothly under the crisp real check mark
          const handoff = 1 - smoothstep(0.45, 0.86, wPaid)
          alpha = lerp(alpha, 0.95, smoothstep(0, 0.35, wPaid)) * handoff
        } else {
          alpha = lerp(alpha, 1.0, smoothstep(0.05, 0.4, wPaid))
        }
      } else {
        alpha *= 1 - smoothstep(0, 0.3, wPaid)
      }
    }

    if (alpha <= 0.02 || ch === ' ') continue

    // Depth-scaled font size (larger when near, smaller when deep; exact baseSize on z=0 check)
    const size = baseSize * lerp(lerp(0.74, 1.32, depthNorm), settled, pt.onCheck ? pSmooth : 0)
    const weight = depthNorm > 0.65 && (!pt.onCheck || pSmooth < 0.7) ? 600 : (isBig ? 400 : 500)
    const baseCol = depthNorm > 0.62 ? ink.violetBright : depthNorm > 0.3 ? ink.violetMid : ink.muted
    const color = mixRgb(baseCol, ink.amber, warmAmt, alpha)

    projected.push({ sx, sy, z, size, weight, color, ch })
  }

  // Draw far-to-near so nearer brighter hex glyphs float over deeper dimmer ones
  projected.sort((a, b) => b.z - a.z)
  ctx.textAlign = 'center'
  ctx.textBaseline = 'middle'
  for (let i = 0; i < projected.length; i++) {
    const p = projected[i]
    ctx.font = `${p.weight} ${p.size.toFixed(1)}px ${ink.font}`
    ctx.fillStyle = p.color
    ctx.fillText(p.ch, p.sx, p.sy)
  }
}

const art = (cols: number, rows: number, depth: number, isBig: boolean): Art => {
  const meta = buildGridMeta(cols, rows, 2, 2)
  return { meta, cloud: build3DCloud(meta, depth), cols, rows, isBig }
}
const ART: Record<Size, Art> = { big: art(28, 14, 150, true), short: art(14, 7, 50, true), bar: art(10, 4, 34, false) }

export function drawPaid(ctx: Ctx, w: number, h: number, idea: Idea, size: Size, s: Motion, ink: Ink, realEnd: boolean, trueCheck = false) {
  if (idea === 'd7') draw3DWindow(ctx, w, h, ART[size], s, ink, realEnd, trueCheck)
  else drawGridOption(ctx, w, h, idea, ART[size], s, ink, realEnd)
}

export const motionAt = (phase: Phase): Motion => ({ t: 0.8, hexPhase: 0, rotY: 0.4, wInc: phase === 'sending' ? 0 : 1, wPaid: phase === 'paid' ? 1 : 0 })

const toward = (v: number, to: number, by: number) => (v < to ? Math.min(to, v + by) : Math.max(to, v - by))

/** The picture `dt` seconds on, moving toward `phase`: about 1 s into the block, 1.35 s to Paid's
 * last frame, its check whole after half of that. */
export function advance(s: Motion, phase: Phase, dt: number): Motion {
  const to = motionAt(phase)
  const wInc = toward(s.wInc, to.wInc, dt / 0.95)
  const wPaid = toward(s.wPaid, to.wPaid, dt / (to.wPaid > s.wPaid ? 1.35 : 0.65))
  const vel = lerp(1, 0.42, wInc) * (1 - smoothstep(0, 0.2, wPaid))
  return { t: s.t + dt, hexPhase: s.hexPhase + dt * Math.max(0.15, vel), rotY: s.rotY + dt * 0.72 * vel, wInc, wPaid }
}
