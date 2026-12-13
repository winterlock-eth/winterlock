// Address pictures (components.css, 40; decided 13 Dec from explorations/address-pictures/, C,
// Strata): a small picture drawn from an address, so two addresses look different at a glance.
// Three bands, one over the other, each band's top edge a ridge in steps over 8 columns, in three
// of the five picture colours (--picture-1 to --picture-5, tokens.css), as a range seen far off.
// An ES module with nothing to load: it needs only the hash, which the caller makes, keccak-256 of
// the address's 20 bytes (viem's keccak256 in the extension), so a picture is drawn at once, the
// checksum's capitals don't change it, and an address one character away gives an unrelated one.
// It reads the hash's first 8 bytes:
//   byte 0     the middle band's colour, of the five;
//   byte 1     the bands above and below it, each from the colours at least 3:1 from the middle
//              (the two may be the same);
//   bytes 2-7  the two ridges, bit by bit: each starts at a height from one bit, then walks across
//              the columns, a step up, level or down from three bits a column (0-2 up, 3-4 level,
//              5-7 down), kept so every band is at least one step deep in every column.
// Edges are level or upright only: the slant is kept for light and progress. The colours are
// var()s of the tokens, so a picture holds no colour of its own. The same hash always gives the
// same picture. A picture tells addresses apart; it is never a check of one.
// The cue's drawing is here too: the # mark in one colour, for the badge on a picture's corner and
// for the # after an address, at the text's cap height.

/** The picture's palette, light to dark (tokens.css). Amber, violet and red are left out: they mean
 * signed, pending and danger, and a picture stands beside a signer's state. */
export const PICTURE_COLOURS = ['--picture-1', '--picture-2', '--picture-3', '--picture-4', '--picture-5'];

/* The pairs at least 3:1 apart (WCAG contrast), so a band on the next holds in grey:
   1-3 3.27, 1-4 6.55, 1-5 10.84, 2-4 4.22, 2-5 6.99, 3-5 3.31. Left out: 1-2 1.55, 2-3 2.11,
   3-4 2.00, 4-5 1.65. */
const PAIRS = [[0, 2], [0, 3], [0, 4], [1, 3], [1, 4], [2, 4]];

const partners = (c) => PAIRS.filter((p) => p.includes(c)).map((p) => (p[0] === c ? p[1] : p[0]));

/** The picture's model: `colours`, the top, middle and bottom bands' indexes into PICTURE_COLOURS;
 * `upper` and `lower`, the two ridges' heights in each of the 8 columns, of 8 rows. */
export function strata(hash) {
  if (!hash || hash.length < 8) throw new Error('An address picture needs 8 bytes of the address’s hash');
  const middle = hash[0] % PICTURE_COLOURS.length;
  const near = partners(middle);
  const k = hash[1] % (near.length * near.length);
  const top = near[Math.floor(k / near.length)];
  const bottom = near[k % near.length];

  let bit = 2 * 8;
  const take = (n) => {
    let v = 0;
    for (let i = 0; i < n; i++, bit++) v = (v << 1) | ((hash[bit >> 3] >> (7 - (bit & 7))) & 1);
    return v;
  };
  const step = (v) => (v < 3 ? -1 : v < 5 ? 0 : 1);
  const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));

  const upper = [2 + take(1)];
  for (let x = 1; x < 8; x++) upper.push(clamp(upper[x - 1] + step(take(3)), 1, 4));
  const lower = [clamp(5 + take(1), upper[0] + 1, 7)];
  for (let x = 1; x < 8; x++) lower.push(clamp(lower[x - 1] + step(take(3)), upper[x] + 1, 7));
  return { colours: [top, middle, bottom], upper, lower };
}

/* A band from its ridge down, in the picture's 8-unit box. */
function ridge(heights) {
  let d = `M0 ${heights[0]}`;
  heights.forEach((y, x) => {
    d += `V${y}H${x + 1}`;
  });
  return `${d}V8H0Z`;
}

/** What to draw, in the order drawn, in a viewBox of 0 0 8 8 with crisp edges: three shapes, each
 * `fill` a token's name for var() and `d` its path: the top band as the whole square, then the
 * middle band from the upper ridge down, then the bottom band from the lower ridge down. */
export function picture(hash) {
  const { colours, upper, lower } = strata(hash);
  const d = ['M0 0H8V8H0Z', ridge(upper), ridge(lower)];
  return colours.map((c, i) => ({ fill: PICTURE_COLOURS[c], d: d[i] }));
}

/** The picture as SVG markup, `size` px square, for a page with no framework: the svg that goes in
 * .addr-pic (components.css, 40). Decoration: aria-hidden. */
export function pictureSvg(hash, size) {
  const shapes = picture(hash)
    .map((s) => `<path style="fill: var(${s.fill})" d="${s.d}"/>`)
    .join('');
  return `<svg class="addr-pic__svg" width="${size}" height="${size}" viewBox="0 0 8 8" shape-rendering="crispEdges" aria-hidden="true" focusable="false">${shapes}</svg>`;
}

/** The cue: the # mark of the screen bar in one colour, its two paths joined (`path`, on the
 * mark's 32-unit box). `badge`: the viewBox for the badge, centred on the circle through the mark's
 * far corners, (14.86, 16.7), radius 18.1; `text`: the viewBox of the mark's own extent, 30 by 28
 * units, for the # after an address at the text's cap height. */
export const CUE = {
  path: 'M1 8.5H31V12.5H1ZM1 19.5H31V23.5H1ZM11.82 2H16.02L14.3 7.2H10.1ZM7.93 13.8H12.13L10.67 18.2H6.47ZM4.3 24.8H8.5L6.78 30H2.58ZM21.22 2H25.42L23.7 7.2H19.5ZM13.7 24.8H17.9L16.18 30H11.98ZM17.33 13.8H21.53L20.07 18.2H15.87Z',
  badge: '-3.24 -1.4 36.2 36.2',
  text: '1 2 30 28',
};
