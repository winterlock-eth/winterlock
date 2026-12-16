// V-44: the paid pictures (components.css, 53; 16 Dec, four to compare): what a payment shows once
// it is paid, drawn in DM Mono characters on a grid of COLS × ROWS, square at DM Mono's advance
// (0.6 em) and the grid's row (--leading-tight, 1.2 em). An ES module with nothing to load: it
// returns each character, what it shows first and when it changes; components.css moves them, in
// CSS alone, and draws the end frame at once with reduced motion. The third picture, the ridge, is
// CSS alone (.paid-glow) and has nothing here.
//   mark   the # mark draws itself from its characters: the two bars from left to right, then the
//          strokes from the top, a beat apart, the cell of light last, in amber; then one amber
//          ring runs out from the cell of light past the mark's farthest character in 1.45 s, as
//          the hero mark's waves do (V-15), and the mark rests.
//   check  a field of hex resolves into the check, the state glyph's own stroke (icons.svg,
//          state-yes) in amber characters: a front at the slant (--slant, 18.3°) crosses the field
//          from left to right in three beats; behind it a character becomes the check's or goes.
//   blocks the check's field of hex from the moment the payment is sent: it fills from left to
//          right in three beats, the front at the slant, and while the payment waits each
//          character switches to another hex and back, 9 beats apart (a loop of 18 beats, 6.1 s).
//          Once paid it resolves into the check as the check does; on a failure it stops
//          switching, and behind a slower front (four beats) each character dims away or becomes
//          the cross, the state glyph state-no, in the night's red (blocksArt).
// The times are in ms, on the beat of the system's characters (BEAT, 0.34 s). A character changes
// at most twice, at least a beat apart (the blocks' characters while they wait, 9 beats apart, and
// once it ends a beat or more after their last switch), so nothing changes more than 3 times a
// second. The cells
// the # mark covers come from the brand mark's paths (addr-pic.js, CUE).
import { CUE } from './addr-pic.js';

export const COLS = 28;
export const ROWS = 14;
export const BEAT = 340;

const RAMP = ' .:-=+*%#';
const HEX = '0123456789abcdef';
const ADVANCE = 0.6, LINE = 1.2; // a cell's width and height, in em
const SLANT = Math.tan((18.3 * Math.PI) / 180);

// The mark's polygons on its 32-unit box, in the path's order: the two bars, the six strokes, the
// cell of light last.
const POLYS = CUE.path.split('Z').filter(Boolean).map((d) => {
  const tok = d.match(/[MHVL]|-?\d*\.?\d+/g), out = [];
  let x = 0, y = 0;
  for (let i = 0; i < tok.length; i++) {
    const c = tok[i];
    if (c === 'M' || c === 'L') { x = +tok[++i]; y = +tok[++i]; }
    else if (c === 'H') x = +tok[++i];
    else if (c === 'V') y = +tok[++i];
    else continue;
    out.push([x, y]);
  }
  return out;
});
const LIGHT = POLYS.length - 1;

const inConvex = (poly, px, py) => {
  let sign = 0;
  for (let i = 0; i < poly.length; i++) {
    const [ax, ay] = poly[i], [bx, by] = poly[(i + 1) % poly.length];
    const c = Math.sign((bx - ax) * (py - ay) - (by - ay) * (px - ax));
    if (c) { if (sign && c !== sign) return false; sign = c; }
  }
  return true;
};

// The check and the cross: icons.svg's state-yes, M5 12.5 9.5 17 19 7, and state-no, M6.5 6.5
// 17.5 17.5 M17.5 6.5 6.5 17.5, as their strokes, at a stroke of 3, seen through 2 2 20 20 so they
// fill more of the square.
const CHECK = [[[5, 12.5], [9.5, 17]], [[9.5, 17], [19, 7]]];
const CROSS = [[[6.5, 6.5], [17.5, 17.5]], [[17.5, 6.5], [6.5, 17.5]]];
const GLYPH_HALF = 1.5, GLYPH_BOX = [2, 2, 20];

const toSegment = (px, py, [ax, ay], [bx, by]) => {
  const dx = bx - ax, dy = by - ay;
  const t = Math.max(0, Math.min(1, ((px - ax) * dx + (py - ay) * dy) / (dx * dx + dy * dy)));
  return Math.hypot(px - (ax + t * dx), py - (ay + t * dy));
};

// A number from 0 to 1 for two integers, the same every time.
const hash = (a, b) => {
  let x = Math.imul(a + 1, 374761393) ^ Math.imul(b + 1, 668265263);
  x = Math.imul(x ^ (x >>> 13), 1274126177);
  return ((x ^ (x >>> 16)) >>> 0) / 4294967296;
};

// A cell's share of 3 × 3 samples inside `hit(u, v)`, u and v from 0 to 1 across the square.
const sample = (c, r, hit) => {
  const counts = [];
  for (let sy = 0; sy < 3; sy++) {
    for (let sx = 0; sx < 3; sx++) {
      const k = hit((c + (sx + 0.5) / 3) / COLS, (r + (sy + 0.5) / 3) / ROWS);
      if (k !== null && k !== false) counts.push(k);
    }
  }
  return counts;
};

const rampOf = (n) => RAMP[Math.max(1, Math.round((n / 9) * 8))];

function mark() {
  const cells = [];
  for (let r = 0; r < ROWS; r++) {
    for (let c = 0; c < COLS; c++) {
      const hits = sample(c, r, (u, v) => {
        const i = POLYS.findIndex((p) => inConvex(p, u * 32, v * 32));
        return i < 0 ? null : i;
      });
      if (!hits.length) { cells.push({ ch: ' ' }); continue; }
      const lit = hits.filter((i) => i === LIGHT).length * 2 > hits.length;
      const poly = lit ? LIGHT : hits.filter((i) => i !== LIGHT)[0];
      cells.push({ ch: rampOf(hits.length), c, r, poly, amber: lit });
    }
  }
  // the strokes' top rows, for their order: the top pair, the middle, the bottom pair
  const tops = [...new Set(cells.filter((x) => x.poly > 1 && x.poly < LIGHT).map((x) => Math.min(...cells.filter((y) => y.poly === x.poly).map((y) => y.r))))].sort((a, b) => a - b);
  const lightCells = cells.filter((x) => x.poly === LIGHT);
  const cx = lightCells.reduce((s, x) => s + x.c + 0.5, 0) / lightCells.length;
  const cy = lightCells.reduce((s, x) => s + x.r + 0.5, 0) / lightCells.length;
  const far = Math.max(...cells.filter((x) => x.poly !== undefined).map((x) => Math.hypot((x.c + 0.5 - cx) * ADVANCE, (x.r + 0.5 - cy) * LINE)));
  const ringStart = 5 * BEAT;
  return cells.map((x) => {
    if (x.poly === undefined) return { ch: ' ', amber: false, at: 0, ring: null };
    const top = Math.min(...cells.filter((y) => y.poly === x.poly).map((y) => y.r));
    const at = x.poly < 2 ? Math.round((2 * BEAT * x.c) / (COLS - 1))
      : x.poly === LIGHT ? 4 * BEAT
      : 2 * BEAT + (tops.indexOf(top) * BEAT) / 2 + (x.r - top) * 40;
    const d = Math.hypot((x.c + 0.5 - cx) * ADVANCE, (x.r + 0.5 - cy) * LINE);
    return { ch: x.ch, amber: x.amber, at, ring: ringStart + Math.round((1450 * d) / far) };
  });
}

// A state glyph's strokes on the grid, row by row: each cell's share of its samples on a stroke (0
// to 9) and how far the front at the slant has to come to reach it (0 to 1; it leans as the slant
// does, its top ahead, so a cell lower down is reached later).
function glyph(strokes) {
  const [bx, by, size] = GLYPH_BOX;
  const wide = (COLS - 1) * ADVANCE + (ROWS - 1) * LINE * SLANT;
  const cells = [];
  for (let r = 0; r < ROWS; r++) {
    for (let c = 0; c < COLS; c++) {
      const hits = sample(c, r, (u, v) => {
        const px = bx + u * size, py = by + v * size;
        return Math.min(...strokes.map(([a, b]) => toSegment(px, py, a, b))) <= GLYPH_HALF;
      }).length;
      cells.push({ c, r, hits, along: (c * ADVANCE + r * LINE * SLANT) / wide });
    }
  }
  return cells;
}

const hexOf = (c, r) => Math.floor(hash(c, r) * 16);

function check() {
  return glyph(CHECK).map(({ c, r, hits, along }) => ({ ch: hits ? rampOf(hits) : ' ', amber: hits > 0, hex: HEX[hexOf(c, r)], at: BEAT + Math.round(3 * BEAT * along), ring: null }));
}

/** The picture `look` ('mark' or 'check') as its cells, ROWS rows of COLS, row by row: each one's
 * character at the end (a space where none), whether it is amber, the hex it shows first (the
 * check alone), when it changes, and when the ring reaches it (the mark alone; null where none),
 * in ms from the picture's start. */
export function paidArt(look) {
  return look === 'check' ? check() : mark();
}

/** The blocks at `end` ('waiting', 'paid' or 'failed') as their cells, ROWS rows of COLS, row by
 * row, each with the check's hex (hex) and the hex it switches to while it waits (alt, never the
 * same), when it shows (fill) and first switches (swap), in ms from the picture's start; and, once
 * it ends, its character then (the check's in amber, the cross's in red, or a space) and when it
 * changes (at), in ms from the end. While it waits every character is a space. */
export function blocksArt(end) {
  return glyph(end === 'failed' ? CROSS : CHECK).map(({ c, r, hits: on, along }) => {
    const h = hexOf(c, r);
    const hits = end === 'waiting' ? 0 : on;
    const fill = Math.round(3 * BEAT * along);
    return {
      ch: hits ? rampOf(hits) : ' ',
      amber: end === 'paid' && hits > 0,
      danger: end === 'failed' && hits > 0,
      hex: HEX[h],
      alt: HEX[(h + 1 + Math.floor(hash(r + COLS, c + ROWS) * 15)) % 16],
      fill,
      swap: fill + BEAT + Math.round(9 * BEAT * hash(c + ROWS, r + COLS)),
      at: BEAT + Math.round((end === 'failed' ? 4 : 3) * BEAT * along),
      ring: null,
    };
  });
}
