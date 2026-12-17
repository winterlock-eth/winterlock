// V-44: the blocks (components.css, 53; 16 Dec, the one picture since 17 Dec): a payment from the
// moment it is sent to its end, drawn in DM Mono characters on a grid of COLS × ROWS, square at DM
// Mono's advance (0.6 em) and the grid's row (--leading-tight, 1.2 em); on a short panel the same
// picture on half the grid, 14 × 7, at the same character size (17 Dec). An ES module with nothing
// to load: it returns each character, what it shows first and when it changes; components.css moves
// them, in CSS alone, and draws the end frame at once with reduced motion.
//   A field of hex fills from left to right, a front at the slant (--slant, 18.3°) crossing it in
//   a beat and a half, and while the payment waits each character switches to another hex and
//   back, 9 beats apart (a loop of 18 beats, 6.1 s). Once paid, a beat after, it resolves into the
//   check, the state glyph's own stroke (icons.svg, state-yes) in amber characters, behind a front
//   of a beat and a half; on a failure it stops switching, and behind a slower front (two beats)
//   each character dims away or becomes the cross, the state glyph state-no, in the night's red.
// The times are in ms, on the beat of the system's characters (BEAT, 0.34 s). A character changes at
// least a beat apart: it first switches a beat or more after it shows, then 9 beats apart, and once
// it ends a beat or more after its last switch; so nothing changes more than 3 times a second.

export const COLS = 28;
export const ROWS = 14;
export const BEAT = 340;

const RAMP = ' .:-=+*%#';
const HEX = '0123456789abcdef';
const ADVANCE = 0.6, LINE = 1.2; // a cell's width and height, in em
const SLANT = Math.tan((18.3 * Math.PI) / 180);
// How many beats each front takes to cross the field: the fill, the check's, the cross's.
const FRONT = { waiting: 1.5, paid: 1.5, failed: 2 };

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

// How many of a cell's 3 × 3 samples are inside `hit(u, v)`, u and v from 0 to 1 across the square
// of `cols` × `rows` cells.
const sample = (c, r, cols, rows, hit) => {
  let n = 0;
  for (let sy = 0; sy < 3; sy++) {
    for (let sx = 0; sx < 3; sx++) if (hit((c + (sx + 0.5) / 3) / cols, (r + (sy + 0.5) / 3) / rows)) n++;
  }
  return n;
};

const rampOf = (n) => RAMP[Math.max(1, Math.round((n / 9) * 8))];

// A state glyph's strokes on a grid of `cols` × `rows`, row by row: each cell's share of its samples
// on a stroke (0 to 9) and how far the front at the slant has to come to reach it (0 to 1; it leans
// as the slant does, its top ahead, so a cell lower down is reached later).
function glyph(strokes, cols, rows) {
  const [bx, by, size] = GLYPH_BOX;
  const wide = (cols - 1) * ADVANCE + (rows - 1) * LINE * SLANT;
  const cells = [];
  for (let r = 0; r < rows; r++) {
    for (let c = 0; c < cols; c++) {
      const hits = sample(c, r, cols, rows, (u, v) => {
        const px = bx + u * size, py = by + v * size;
        return Math.min(...strokes.map(([a, b]) => toSegment(px, py, a, b))) <= GLYPH_HALF;
      });
      cells.push({ c, r, hits, along: (c * ADVANCE + r * LINE * SLANT) / wide });
    }
  }
  return cells;
}

/** The blocks at `end` ('waiting', 'paid' or 'failed') as their cells, `rows` rows of `cols` (ROWS
 * of COLS; a short panel's half the grid, COLS / 2 × ROWS / 2), row by row, each with its hex (hex)
 * and the hex it switches to while it waits (alt, never the same), when it shows (fill) and first
 * switches (swap), in ms from the picture's start; and, once it ends, its character then (the
 * check's in amber, the cross's in red, or a space) and when it changes (at), in ms from the end.
 * While it waits every character is a space. On any grid the fronts take the same beats. */
export function blocksArt(end, cols = COLS, rows = ROWS) {
  return glyph(end === 'failed' ? CROSS : CHECK, cols, rows).map(({ c, r, hits: on, along }) => {
    const h = Math.floor(hash(c, r) * 16);
    const hits = end === 'waiting' ? 0 : on;
    const fill = Math.round(FRONT.waiting * BEAT * along);
    return {
      ch: hits ? rampOf(hits) : ' ',
      amber: end === 'paid' && hits > 0,
      danger: end === 'failed' && hits > 0,
      hex: HEX[h],
      alt: HEX[(h + 1 + Math.floor(hash(r + cols, c + rows) * 15)) % 16],
      fill,
      swap: fill + BEAT + Math.round(9 * BEAT * hash(c + rows, r + cols)),
      at: BEAT + Math.round(FRONT[end === 'failed' ? 'failed' : 'paid'] * BEAT * along),
    };
  });
}
