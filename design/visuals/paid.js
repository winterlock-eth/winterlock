// V-44: a payment's picture from the moment it is signed to its end (components.css, 53 and 60;
// 22 Dec, Max's pick D7, in the place of the blocks of 16 Dec): hex characters floating in a
// turning field while it is sent, slower and warmer once the relayer has put it on its way, then
// flying together into the check in amber once it is paid, or into the cross in the night's red on
// a failure; while a shared Safe's payment waits for signatures the field turns slowly. The check
// and the cross are the state glyphs' own strokes (icons.svg, state-yes and state-no), in
// characters. An ES module with nothing to load: paidPicture draws on a canvas in the tokens'
// colours, read from the canvas's own style. It draws only while something moves: not on a hidden
// page, nor once the check or the cross stands; with reduced motion one still frame a phase.

/** How full the field is: the characters floating while it waits, and their size in px. The one
 * place to change it: `airy` on the Payment screen, `bar` in the submitting strip. */
export const LOOKS = {
  airy: { floating: 64, size: 11 },
  bar: { floating: 14, size: 8 },
};

const HEX = '0123456789abcdef';
const RAMP = ' .:-=+*%#';
// The strokes of state-yes and state-no at a stroke of 3, seen through 2 2 20 20 on a grid of
// characters, each 0.6 of its size wide and its row 1.2 of it tall.
const STROKES = {
  paid: [[[5, 12.5], [9.5, 17]], [[9.5, 17], [19, 7]]],
  failed: [[[6.5, 6.5], [17.5, 17.5]], [[17.5, 6.5], [6.5, 17.5]]],
};
const COLS = 28, ROWS = 14, HALF = 1.5, WIDE = 0.6, TALL = 1.2;

const lerp = (a, b, t) => a + (b - a) * t;
const clamp01 = (v) => Math.max(0, Math.min(1, v));
const smoothstep = (a, b, x) => {
  const t = clamp01((x - a) / (b - a));
  return t * t * (3 - 2 * t);
};
// A number from 0 to 1 for two integers, the same every time.
const hash = (a, b) => {
  let x = Math.imul(a + 1, 374761393) ^ Math.imul(b + 1, 668265263);
  x = Math.imul(x ^ (x >>> 13), 1274126177);
  return ((x ^ (x >>> 16)) >>> 0) / 4294967296;
};
const toSegment = (px, py, [ax, ay], [bx, by]) => {
  const dx = bx - ax, dy = by - ay;
  const t = clamp01(((px - ax) * dx + (py - ay) * dy) / (dx * dx + dy * dy));
  return Math.hypot(px - (ax + t * dx), py - (ay + t * dy));
};

/** The characters of the check ('paid') or the cross ('failed'): each cell's column and row on the
 * grid of 28 × 14, and the character for how much of it the strokes cover. */
export function markCells(end) {
  const cells = [];
  for (let r = 0; r < ROWS; r++) {
    for (let c = 0; c < COLS; c++) {
      let hits = 0;
      for (let i = 0; i < 9; i++) {
        const px = 2 + ((c + ((i % 3) + 0.5) / 3) / COLS) * 20;
        const py = 2 + ((r + (Math.floor(i / 3) + 0.5) / 3) / ROWS) * 20;
        if (Math.min(...STROKES[end].map(([a, b]) => toSegment(px, py, a, b))) <= HALF) hits++;
      }
      if (hits) cells.push({ c, r, mark: RAMP[Math.max(1, Math.round((hits / 9) * 8))] });
    }
  }
  return cells;
}

// A mark's places, in an order that spreads any first part of them over the whole mark.
const places = (end) =>
  markCells(end)
    .map((cell, i) => ({ cell, order: hash(i, 97) }))
    .sort((a, b) => a.order - b.order)
    .map(({ cell: { c, r, mark } }) => ({ x: (c + 0.5 - COLS / 2) * WIDE, y: (r + 0.5 - ROWS / 2) * TALL, mark }));
const PLACES = { paid: places('paid'), failed: places('failed') };

// The characters, as many as the fuller mark has: each one's place in the field, spread through a
// ball by a sequence that leaves no gaps and no clumps, however few of the first ones show.
const FIELD = Array.from({ length: Math.max(PLACES.paid.length, PLACES.failed.length) }, (_, i) => {
  const at = (step) => (0.5 + (i + 1) * step) % 1;
  const around = at(0.8191725134) * Math.PI * 2;
  const up = Math.acos(2 * at(0.6710436067) - 1);
  const out = Math.cbrt(at(0.5497004779));
  return {
    x: out * Math.sin(up) * Math.cos(around),
    y: out * Math.cos(up),
    z: out * Math.sin(up) * Math.sin(around),
    seed: hash(i, 7), warm: hash(i, 41), speed: 0.35 + hash(i, 53) * 0.55, phase: hash(i, 61) * Math.PI * 2,
  };
});

/** The picture at rest in `phase`: 'signatures', 'sending', 'sent', 'paid' or 'failed'; its still
 * frame, too. `t`, `hexPhase` and `turn` are its clocks; `calm`, `sent` and `end` how far it is into
 * the wait for signatures, into Sent and into its end (0 to 1); `mark`, the end it comes to. */
export const motionAt = (phase) => ({
  t: 0.8, hexPhase: 0, turn: 0.4,
  calm: phase === 'signatures' ? 1 : 0,
  sent: phase === 'sent' || phase === 'paid' ? 1 : 0,
  end: phase === 'paid' || phase === 'failed' ? 1 : 0,
  mark: phase === 'failed' ? 'failed' : 'paid',
});

const toward = (v, to, by) => (v < to ? Math.min(to, v + by) : Math.max(to, v - by));

/** The picture `dt` seconds on, moving toward `phase`: about 1 s into Sent, 1.35 s to the end's
 * last frame, its mark whole after half of that. The mark changes only while none stands. */
export function advance(s, phase, dt) {
  const to = motionAt(phase);
  const mark = s.end === 0 ? to.mark : s.mark;
  const calm = toward(s.calm, to.calm, dt / 0.95);
  // a failure keeps the colour it came with
  const sent = toward(s.sent, phase === 'failed' ? s.sent : to.sent, dt / 0.95);
  const endTo = mark === to.mark ? to.end : 0;
  const end = toward(s.end, endTo, dt / (endTo > s.end ? 1.35 : 0.65));
  const slow = lerp(1, 0.4, calm);
  const pace = lerp(1, 0.42, sent) * slow * (1 - smoothstep(0, 0.2, end));
  return { t: s.t + dt * slow, hexPhase: s.hexPhase + dt * Math.max(0.15, pace), turn: s.turn + dt * 0.6 * pace, calm, sent, end, mark };
}

/** Whether nothing moves any more: the check or the cross of `phase` stands. */
export const isStill = (s, phase) => (phase === 'paid' || phase === 'failed') && s.end === 1 && s.mark === phase;

const mix = (a, b, t) => [0, 1, 2].map((i) => lerp(a[i], b[i], clamp01(t)));

// One frame on `w` × `h`: the look's first characters float over the whole of it, fading before its
// edges; at the end every character of the mark comes to its cell, or, where a drawn check ends it
// (`drawn`), they meet in the middle and go.
function draw(ctx, w, h, look, s, ink, drawn) {
  ctx.clearRect(0, 0, w, h);
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  const home = smoothstep(0, 0.5, s.end);
  const yaw = s.turn * (1 - home);
  const pitch = (0.26 * Math.sin(s.t * 0.55) + 0.14) * (1 - home);
  const cosY = Math.cos(yaw), sinY = Math.sin(yaw), cosX = Math.cos(pitch), sinX = Math.sin(pitch);
  // the mark as tall as the room lets it be, and no larger than reads as one picture
  const mark = Math.min(11, (h * 0.98) / (ROWS * TALL), (w * 0.8) / (COLS * WIDE));
  const cadence = lerp(3.4, 1.4, s.sent);
  const frame = [];
  FIELD.forEach((p, i) => {
    const floats = i < look.floating;
    const place = drawn ? { x: 0, y: 0 } : PLACES[s.mark][i];
    if (!place || (!floats && (drawn || home === 0))) return;
    const sway = 0.05 * (1 - 0.55 * s.sent) * (1 - home);
    const x0 = p.x + Math.sin(s.t * p.speed + p.phase) * sway;
    const y0 = p.y + Math.cos(s.t * p.speed * 0.85 + p.phase) * sway;
    const x1 = x0 * cosY + p.z * sinY;
    const z1 = p.z * cosY - x0 * sinY;
    const y1 = y0 * cosX - z1 * sinX;
    const z = (y0 * sinX + z1 * cosX) * (1 - home);
    const near = 3.4 / (3.4 + z);
    const x = lerp(x1 * near * w * 0.38, place.x * mark, home);
    const y = lerp(y1 * near * h * 0.4, place.y * mark, home);
    const close = clamp01((1 - z) / 2);
    const edge = 1 - smoothstep(0.82, 1, Math.max(Math.abs(x) / (w / 2), Math.abs(y) / (h / 2)));
    const waits = lerp(0.28, 1, close ** 1.2) * edge;
    const alpha = drawn ? waits * (1 - smoothstep(0.35, 0.62, s.end)) : lerp(floats ? waits : 0, 1, home);
    if (alpha <= 0.02) return;
    const cool = close > 0.6 ? ink.bright : close > 0.3 ? ink.violet : ink.muted;
    const warm = mix(cool, ink.amber, s.sent * smoothstep(0.35, 0.8, close) * (p.warm > 0.45 ? 1 : 0.25));
    const color = mix(warm, s.mark === 'failed' ? ink.danger : ink.amber, smoothstep(0.02, 0.3, s.end));
    const settled = !drawn && s.end > 0.3 + p.seed * 0.12;
    frame.push({
      x: w / 2 + x, y: h / 2 + y, z,
      size: lerp(look.size * lerp(0.75, 1.25, close), drawn ? look.size : mark, home),
      color: `rgba(${color.map(Math.round).join(',')},${clamp01(alpha).toFixed(3)})`,
      ch: settled ? place.mark : HEX[(Math.floor(p.seed * 16) + Math.floor(s.hexPhase * cadence + p.seed * 16)) % 16],
    });
  });
  // the nearer characters over the farther ones
  for (const f of frame.sort((a, b) => b.z - a.z)) {
    ctx.font = `500 ${f.size.toFixed(1)}px ${ink.font}`;
    ctx.fillStyle = f.color;
    ctx.fillText(f.ch, f.x, f.y);
  }
}

/** A computed colour's red, green and blue, 0 to 255: "rgb(240, 162, 58)", or a mixed token's
 * "color(srgb 0.6 0.6 0.65)", whose parts go from 0 to 1. */
export const rgbOf = (color) =>
  color.match(/[\d.]+(?:e-?\d+)?/g).slice(0, 3).map((n) => Number(n) * (color.startsWith('color(') ? 255 : 1));

// The tokens' colours on the canvas's own ground, and the code face.
function readInk(canvas) {
  const style = getComputedStyle(canvas);
  const rgb = (token) => {
    canvas.style.color = `var(${token})`;
    return rgbOf(style.color);
  };
  const ink = {
    bright: rgb('--state-violet-text-dark'), violet: rgb('--state-violet'), muted: rgb('--ink-muted-night'),
    amber: rgb('--state-amber'), danger: rgb('--state-danger-night'), font: style.getPropertyValue('--font-mono'),
  };
  canvas.style.color = '';
  return ink;
}

/** Starts the picture on `canvas` at `phase`, in `look` (LOOKS): `to` moves it to another phase,
 * `stop` ends it. `drawn`: the characters meet in the middle and go at Paid, where a check is drawn
 * over them. `still`: one still frame a phase, as with reduced motion. */
export function paidPicture(canvas, { look, phase, drawn = false, still = false }) {
  const ctx = canvas.getContext('2d');
  if (!ctx) return { to() {}, stop() {} };
  const quiet = still || matchMedia('(prefers-reduced-motion: reduce)').matches;
  let motion = motionAt(phase);
  let ink, w, h, last;
  let id = 0;
  const show = () => draw(ctx, w, h, look, motion, (ink ??= readInk(canvas)), drawn);
  const fit = () => {
    ({ width: w, height: h } = canvas.getBoundingClientRect());
    const dpr = Math.min(devicePixelRatio || 1, 2);
    canvas.width = Math.round(w * dpr);
    canvas.height = Math.round(h * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    show();
  };
  const frame = (now) => {
    // the wait for signatures may be long: half the frames are enough for its slow turn
    if (motion.calm === 1 && phase === 'signatures' && now - last < 30) {
      id = requestAnimationFrame(frame);
      return;
    }
    motion = advance(motion, phase, Math.min(0.05, Math.max(0, (now - last) / 1000)));
    last = now;
    show();
    id = isStill(motion, phase) ? 0 : requestAnimationFrame(frame);
  };
  const run = () => {
    if (quiet) {
      motion = motionAt(phase);
      show();
    } else if (!id && !document.hidden && !isStill(motion, phase)) {
      last = performance.now();
      id = requestAnimationFrame(frame);
    }
  };
  const rest = () => {
    cancelAnimationFrame(id);
    id = 0;
  };
  const seen = () => (document.hidden ? rest() : run());
  fit();
  run();
  const watch = new ResizeObserver(fit);
  watch.observe(canvas);
  document.addEventListener('visibilitychange', seen);
  // the code face may come after the first frame, which a still picture would keep
  void document.fonts.ready.then(show);
  return {
    to(next) {
      phase = next;
      run();
    },
    stop() {
      rest();
      watch.disconnect();
      document.removeEventListener('visibilitychange', seen);
    },
  };
}
