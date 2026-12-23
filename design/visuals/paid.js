// V-44: a payment's picture from the moment it is signed to its end (components.css, 53 and 60;
// 22 Dec, Max's pick D7, in the place of the blocks of 16 Dec): the 64 hex characters of the
// payment's own hash (23 Dec: "use exactly those"), each at a place of its own in a turning field
// while it is sent, slower and warmer once the relayer has put it on its way, then flying together
// into the check in amber once it is paid, or into the cross in the night's red on a failure; while
// a shared Safe's payment waits for signatures the field turns slowly. The check and the cross are
// the state glyphs' own strokes (icons.svg, state-yes and state-no), each made of the same 64
// characters and no other. Another hash (the transaction's, once it is known) takes the first one's
// place character by character, each where it is. An ES module with nothing to load: paidPicture
// draws on a canvas in the tokens' colours, read from the canvas's own style. It draws only while
// something moves: not on a hidden page, nor once the check or the cross stands; with reduced
// motion one still frame a phase.
//
// Options for Max to pick from (23 Dec), none of them the wallet's until he does: two more ways to a
// failure's cross (FAILS), the strip's characters coming from nothing and going back into it (the
// phase 'away'), and characters that stood elsewhere on the page flying into the field (`fly`).

/** How full the field is: the characters floating while it waits, and their size in px. The one
 * place to change it: `airy` on the Payment screen, `bar` in the submitting strip. */
export const LOOKS = {
  airy: { floating: 64, size: 11 },
  bar: { floating: 14, size: 8 },
};

/** The ways to a failure's cross, and how many seconds each takes: `gather`, the characters flying
 * together into it; `fall`, dropping to the picture's foot, red as they land, then rising into it;
 * `quiet`, reddening and going out where they are, then coming on again in the cross. */
export const FAILS = { gather: 1.35, fall: 2.4, quiet: 1.5 };
/** How many seconds a flight into the field takes (`fly`). */
export const FLIGHT = 1.1;

// The strokes of state-yes and state-no, seen through 2 2 20 20 on a grid of characters, each 0.6
// of its size wide and its row 1.2 of it tall; HALF, half a stroke's width: with these, each mark
// takes exactly a hash's 64 characters.
const STROKES = {
  paid: [[[5, 12.5], [9.5, 17]], [[9.5, 17], [19, 7]]],
  failed: [[[6.5, 6.5], [17.5, 17.5]], [[17.5, 6.5], [6.5, 17.5]]],
};
const HALF = { paid: 1.2, failed: 0.8 };
const COLS = 26, ROWS = 13, WIDE = 0.6, TALL = 1.2;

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

/** The cells of the check ('paid') or the cross ('failed') on the grid of 26 × 13, one for each of
 * a hash's 64 characters: those the strokes reach. */
export function markCells(end) {
  const cells = [];
  for (let r = 0; r < ROWS; r++) {
    for (let c = 0; c < COLS; c++) {
      const reached = Array.from({ length: 9 }).some((_, i) => {
        const px = 2 + ((c + ((i % 3) + 0.5) / 3) / COLS) * 20;
        const py = 2 + ((r + (Math.floor(i / 3) + 0.5) / 3) / ROWS) * 20;
        return STROKES[end].some(([a, b]) => toSegment(px, py, a, b) <= HALF[end]);
      });
      if (reached) cells.push({ c, r });
    }
  }
  return cells;
}

// A mark's places, in an order that spreads any first part of them over the whole mark.
const places = (end) =>
  markCells(end)
    .map((cell, i) => ({ cell, order: hash(i, 97) }))
    .sort((a, b) => a.order - b.order)
    .map(({ cell: { c, r } }) => ({ x: (c + 0.5 - COLS / 2) * WIDE, y: (r + 0.5 - ROWS / 2) * TALL }));
const PLACES = { paid: places('paid'), failed: places('failed') };

// A hash's 64 characters: each one's place in the field, spread through a ball by a sequence that
// leaves no gaps and no clumps, however few of the first ones show.
const FIELD = Array.from({ length: 64 }, (_, i) => {
  const at = (step) => (0.5 + (i + 1) * step) % 1;
  const around = at(0.8191725134) * Math.PI * 2;
  const up = Math.acos(2 * at(0.6710436067) - 1);
  const out = Math.cbrt(at(0.5497004779));
  return {
    x: out * Math.sin(up) * Math.cos(around),
    y: out * Math.cos(up),
    z: out * Math.sin(up) * Math.sin(around),
    warm: hash(i, 41), speed: 0.35 + hash(i, 53) * 0.55, phase: hash(i, 61) * Math.PI * 2,
  };
});

/** The picture at rest in `phase`: 'signatures', 'sending', 'sent', 'paid', 'failed' or 'away'; its
 * still frame, too. `t` and `turn` are its clocks; `calm`, `sent`, `end` and `away` how far it is
 * into the wait for signatures, into Sent, into its end and away (0 to 1); `lit`, the colour of its end as it goes
 * away from it; `mark`, the end it comes to. */
export const motionAt = (phase) => ({
  t: 0.8, turn: 0.4,
  calm: phase === 'signatures' ? 1 : 0,
  sent: phase === 'sent' || phase === 'paid' ? 1 : 0,
  end: phase === 'paid' || phase === 'failed' ? 1 : 0,
  away: phase === 'away' ? 1 : 0,
  lit: 0,
  mark: phase === 'failed' ? 'failed' : 'paid',
});

const toward = (v, to, by) => (v < to ? Math.min(to, v + by) : Math.max(to, v - by));

/** The picture `dt` seconds on, moving toward `phase`: about 1 s into Sent, 1.35 s to the end's
 * last frame, its mark whole after half of that; a failure as long as its way takes (`fail`, FAILS).
 * The mark changes only while none stands. */
export function advance(s, phase, dt, fail = 'gather') {
  const to = motionAt(phase);
  const mark = s.end === 0 ? to.mark : s.mark;
  const calm = toward(s.calm, to.calm, dt / 0.95);
  // a failure, and what goes away, keep the colour they came with
  const sent = toward(s.sent, phase === 'failed' || phase === 'away' ? s.sent : to.sent, dt / 0.95);
  const endTo = mark === to.mark ? to.end : 0;
  const end = toward(s.end, endTo, dt / (endTo > s.end ? (mark === 'failed' ? FAILS[fail] : 1.35) : phase === 'away' ? 0.4 : 0.65));
  const away = toward(s.away, to.away, dt / 1);
  const lit = phase === 'away' ? Math.max(s.lit, s.end) : 0;
  const slow = lerp(1, 0.4, calm);
  const pace = lerp(1, 0.42, sent) * slow * (1 - smoothstep(0, 0.2, end));
  return { t: s.t + dt * slow, turn: s.turn + dt * 0.6 * pace, calm, sent, end, away, lit, mark };
}

/** Whether nothing moves any more: the check or the cross of `phase` stands, or it is away. */
export const isStill = (s, phase) => (phase === 'away' && s.away === 1 && s.end === 0) || (phase === 'paid' || phase === 'failed') && s.end === 1 && s.mark === phase;

const mix = (a, b, t) => [0, 1, 2].map((i) => lerp(a[i], b[i], clamp01(t)));

/** A hash's 64 hex characters, without its 0x, in lower case. */
export const charsOf = (hash) => hash.replace(/^0x/, '').toLowerCase();

/** The character at place `i` while the text `from` turns into `to`, `at` of the way (0 to 1), and
 * how much of it shows: each one that differs fades out, then in as the new one where it is, one
 * after another; one that stays the same never fades. */
export function charAt(from, to, at, i) {
  if (from[i] === to[i]) return { ch: to[i], shows: 1 };
  const own = clamp01(at * 2 - hash(i, 17));
  return { ch: own < 0.5 ? from[i] : to[i], shows: Math.abs(1 - 2 * own) };
}

// Where each character stands on `w` × `h`, from its middle: the look's first characters float over
// the whole of it, fading before its edges; at the end every character comes to its cell of the
// mark, or, where a drawn check ends it (`drawn`), they meet in the middle and go. `said`: the text,
// and the one it takes the place of. `all`: the ones that don't float too, unseen.
function characters(w, h, look, s, said, ink, drawn, fail, all) {
  const other = s.mark === 'failed' && !drawn && fail !== 'gather';
  const home = other ? 0 : smoothstep(0, 0.5, s.end);
  const yaw = s.turn * (1 - home);
  const pitch = (0.26 * Math.sin(s.t * 0.55) + 0.14) * (1 - home);
  const cosY = Math.cos(yaw), sinY = Math.sin(yaw), cosX = Math.cos(pitch), sinX = Math.sin(pitch);
  // the mark as tall as the room lets it be, and no larger than reads as one picture
  const mark = Math.min(12, (h * 0.98) / (ROWS * TALL), (w * 0.8) / (COLS * WIDE));
  // wider the farther away it is
  const wide = lerp(1, 1.35, s.away);
  const seen = 1 - smoothstep(0.4, 1, s.away);
  const out = [];
  FIELD.forEach((p, i) => {
    const floats = i < look.floating;
    const place = drawn ? { x: 0, y: 0 } : PLACES[s.mark][i];
    if (!floats && !all && (drawn || (home === 0 && !other))) return;
    const sway = 0.05 * (1 - 0.55 * s.sent) * (1 - (other ? smoothstep(0, 0.1, s.end) : home));
    const x0 = p.x + Math.sin(s.t * p.speed + p.phase) * sway;
    const y0 = p.y + Math.cos(s.t * p.speed * 0.85 + p.phase) * sway;
    const x1 = x0 * cosY + p.z * sinY;
    const z1 = p.z * cosY - x0 * sinY;
    const y1 = y0 * cosX - z1 * sinX;
    const z = (y0 * sinX + z1 * cosX) * (1 - home);
    const near = 3.4 / (3.4 + z);
    const close = clamp01((1 - z) / 2);
    const at = { x: x1 * near * w * 0.38 * wide, y: y1 * near * h * 0.4 * wide };
    const end = { x: place.x * mark, y: place.y * mark };
    const edge = 1 - smoothstep(0.82, 1, Math.max(Math.abs(at.x) / (w / 2), Math.abs(at.y) / (h / 2)));
    const waits = lerp(0.28, 1, close ** 1.2) * edge * seen;
    const { ch, shows } = charAt(said.from, said.to, said.at, i);
    const cool = close > 0.6 ? ink.bright : close > 0.3 ? ink.violet : ink.muted;
    const warm = mix(cool, ink.amber, s.sent * smoothstep(0.35, 0.8, close) * (p.warm > 0.45 ? 1 : 0.25));
    const small = look.size * lerp(0.75, 1.25, close);
    const c = { i, ch, z };
    if (other) {
      const way = (fail === 'fall' ? falling : going)(i, s.end, at, end, h, look.size);
      out.push({ ...c, x: way.x, y: way.y, size: lerp(small, mark, way.home), color: mix(warm, ink.danger, way.red), alpha: shows * way.shows(floats ? waits : 0) });
      return;
    }
    out.push({
      ...c,
      x: lerp(at.x, end.x, home), y: lerp(at.y, end.y, home),
      size: lerp(small, drawn ? look.size : mark, home),
      color: mix(warm, s.mark === 'failed' ? ink.danger : ink.amber, Math.max(s.lit, smoothstep(0.02, 0.3, s.end))),
      alpha: shows * (!floats && drawn ? 0 : drawn ? waits * (1 - smoothstep(0.2, 0.45, s.end)) : lerp(floats ? waits : 0, 1, home)),
    });
  });
  return out;
}

// The two other ways to a failure's cross (FAILS), for character `i`, `e` of the way (0 to 1), from
// its place in the field `at` to its cell `to`: how far it is into its cell's size (`home`), how red,
// and how much of it shows, from how much did in the field.
function falling(i, e, at, to, h, size) {
  const down = clamp01((e - hash(i, 71) * 0.16) / 0.27);
  const rise = smoothstep(0, 1, (e - 0.5 - hash(i, 83) * 0.16) / 0.34);
  // a low heap on the picture's foot, no row of it
  const foot = { x: at.x + (hash(i, 79) - 0.5) * size * 2, y: h / 2 - size * (0.8 + hash(i, 73) * 2) };
  const x = lerp(at.x, foot.x, down), y = lerp(at.y, foot.y, down * down);
  return { x: lerp(x, to.x, rise), y: lerp(y, to.y, rise), home: rise, red: smoothstep(0.2, 1, down), shows: (was) => lerp(lerp(was, 0.85, down), 1, rise) };
}
function going(i, e, at, to) {
  const own = hash(i, 83) * 0.2;
  const off = smoothstep(0.25 + own * 0.6, 0.42 + own * 0.6, e);
  const on = smoothstep(0.46 + own, 0.7 + own, e);
  const there = on > 0;
  return { ...(there ? to : at), home: there ? 1 : 0, red: smoothstep(0, 0.25, e), shows: (was) => (there ? on : was * (1 - off)) };
}

// A flight's character on its way (0 to 1), from where it stood in the window to its place in the
// field `c`, whose middle is at `mid`: one lifts off after another, each on a path of its own, and
// takes the field's character half way. One that stood nowhere comes on as the others arrive.
function flown(c, from, way, mid) {
  const to = { ...c, x: mid.x + c.x, y: mid.y + c.y };
  if (!from) return { ...to, alpha: c.alpha * smoothstep(0.5, 1, way) };
  // one that comes on there first stands a moment, to be seen
  const first = from.fresh ? 0.16 : 0;
  const own = clamp01((way - first - 0.3 * (c.i / FIELD.length)) / (0.7 - first));
  const e = smoothstep(0, 1, own);
  const turns = clamp01((own - 0.35) / 0.3);
  const bow = Math.sin(e * Math.PI) * (hash(c.i, 89) - 0.5) * 48;
  return {
    ...to,
    x: lerp(from.x, to.x, e) + bow, y: lerp(from.y, to.y, e),
    size: lerp(from.size, c.size, e),
    color: mix(from.color, c.color, e),
    ch: turns < 0.5 ? from.ch : c.ch,
    alpha: lerp(1, c.alpha, smoothstep(0.55, 1, own)) * (from.ch === c.ch ? 1 : Math.abs(1 - 2 * turns)) * (from.fresh ? smoothstep(0, 0.12, way) : 1),
  };
}

// The characters on `ctx`, whose own middle is at `mid`, the nearer over the farther.
function paint(ctx, list, mid, font) {
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  for (const f of list.filter((c) => c.alpha > 0.02).sort((a, b) => b.z - a.z)) {
    ctx.font = `500 ${f.size.toFixed(1)}px ${font}`;
    ctx.fillStyle = `rgba(${f.color.map(Math.round).join(',')},${clamp01(f.alpha).toFixed(3)})`;
    ctx.fillText(f.ch, mid.x + f.x, mid.y + f.y);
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

/** Starts the picture on `canvas` at `phase`, in `look` (LOOKS), of the 64 hex characters of `hash`:
 * `to` moves it to another phase, `say` to another hash, `stop` ends it. `drawn`: the characters meet
 * in the middle and go at Paid, where a check is drawn over them. `still`: one still frame a phase, as
 * with reduced motion. `fail`: the way to the cross (FAILS). `from`: the phase it comes from, at its
 * start. `fly`: the characters come from `from`, their places in the window (`{ ch, x, y, size,
 * color }`, `fresh` where they come on there first), into the field, wherever that then is, drawn on
 * `over`, a canvas over the whole window, until they are in it; `done` is called once then, or as the
 * picture is stopped or the page hidden before. */
export function paidPicture(canvas, { look, phase, hash: first, drawn = false, still = false, fail = 'gather', from: start = phase }) {
  const ctx = canvas.getContext('2d');
  if (!ctx) return { to() {}, say() {}, fly(_, __, done) { done(); }, stop() {} };
  const quiet = still || matchMedia('(prefers-reduced-motion: reduce)').matches;
  let motion = motionAt(quiet ? phase : start);
  let said = { from: charsOf(first), to: charsOf(first), at: 1 };
  let ink, w, h, last;
  let id = 0;
  let flight = null;
  const show = () => {
    ink ??= readInk(canvas);
    const list = characters(w, h, look, motion, said, ink, drawn, fail, !!flight);
    ctx.clearRect(0, 0, w, h);
    if (!flight) return paint(ctx, list, { x: w / 2, y: h / 2 }, ink.font);
    const box = canvas.getBoundingClientRect();
    const mid = { x: box.left + w / 2, y: box.top + h / 2 };
    flight.ctx.clearRect(0, 0, innerWidth, innerHeight);
    paint(flight.ctx, list.map((c) => flown(c, flight.from[c.i], flight.at, mid)), { x: 0, y: 0 }, ink.font);
  };
  const size = (el, on, wide, tall) => {
    const dpr = Math.min(devicePixelRatio || 1, 2);
    el.width = Math.round(wide * dpr);
    el.height = Math.round(tall * dpr);
    on.setTransform(dpr, 0, 0, dpr, 0, 0);
  };
  const fit = () => {
    ({ width: w, height: h } = canvas.getBoundingClientRect());
    size(canvas, ctx, w, h);
    show();
  };
  const land = () => {
    if (!flight) return;
    const { done } = flight;
    flight = null;
    show();
    done();
  };
  const stands = () => isStill(motion, phase) && said.at === 1 && !flight;
  const frame = (now) => {
    // the wait for signatures may be long: half the frames are enough for its slow turn
    if (motion.calm === 1 && phase === 'signatures' && said.at === 1 && !flight && now - last < 30) {
      id = requestAnimationFrame(frame);
      return;
    }
    const dt = Math.min(0.05, Math.max(0, (now - last) / 1000));
    motion = advance(motion, phase, dt, fail);
    said = { ...said, at: Math.min(1, said.at + dt / 1.35) };
    last = now;
    if (flight) flight.at = Math.min(1, flight.at + dt / FLIGHT);
    if (flight?.at === 1) land();
    else show();
    id = stands() ? 0 : requestAnimationFrame(frame);
  };
  const run = () => {
    if (quiet) {
      motion = motionAt(phase);
      said = { ...said, at: 1 };
      show();
    } else if (!id && !document.hidden && !stands()) {
      last = performance.now();
      id = requestAnimationFrame(frame);
    }
  };
  const rest = () => {
    cancelAnimationFrame(id);
    id = 0;
    land();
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
    say(next) {
      const to = charsOf(next);
      if (to === said.to) return;
      said = { from: Array.from(to, (_, i) => charAt(said.from, said.to, said.at, i).ch).join(''), to, at: 0 };
      run();
    },
    fly(from, over, done) {
      const on = over.getContext('2d');
      if (quiet || document.hidden || !on) return done();
      land();
      size(over, on, innerWidth, innerHeight);
      flight = { from, ctx: on, at: 0, done };
      show();
      run();
    },
    stop() {
      rest();
      watch.disconnect();
      document.removeEventListener('visibilitychange', seen);
    },
  };
}
