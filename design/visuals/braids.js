// V-45: glacial braids. A braided river seen from above, gouache-flat: three sweeping channels
// and the braids between them over a gravel plain, terraces with shaded banks above it, feeder
// streams and hairline rivulets, and wide bands of low light crossing it at the slant (18.3°),
// drifting slowly down (one tile every 32 s), pale on the snow and deeper on the water. Inline SVG,
// seeded, so it is the same drawing on every load. While the page scrolls past it, the glimpse
// (kit.js) shows the hashes behind it, drifting with the light. Decoration only: aria-hidden.
// A plain script: load kit.js first. Mount: <div class="breaker" data-v="V-45"></div>.
(function () {
  "use strict";
  const WLV = window.WLV;
  const { n1, poly, rect, use, svg, wobble } = WLV.draw;

  const W = 1600, H = 900, PERIOD = 780, T = 32;

  // Bands of low light rising at the slant (y = c - slope·x), as polygons over x0..x1. One tile of
  // `count` bands of varied width repeats every `period` units of c from cFrom to cTo, with one
  // period to spare on each side, so moving the group down by one period loops without a seam.
  const slantBands = (r, o) => {
    const slope = WLV.slantSlope(), gap = o.period / o.count, tile = [];
    for (let i = 0; i < o.count; i++) {
      const w = Math.min(o.wMin + r() * (o.wMax - o.wMin), gap * 0.82);
      tile.push([i * gap + r() * (gap - w), w]);
    }
    const out = [];
    for (let base = o.cFrom - o.period; base < o.cTo + o.period; base += o.period) {
      for (const [at, w] of tile) {
        const c1 = base + at, c2 = c1 + w;
        out.push([[o.x0, c1 - slope * o.x0], [o.x1, c1 - slope * o.x1], [o.x1, c2 - slope * o.x1], [o.x0, c2 - slope * o.x0]]);
      }
    }
    return out;
  };

  // A clamped Catmull-Rom curve through [x, y] or [x, y, halfWidth] points, `subs` samples a span.
  const smoothPts = (pts, subs = 5) => {
    const out = [], n = pts.length;
    if (n < 2) return pts.slice();
    const at = (i) => pts[Math.max(0, Math.min(n - 1, i))];
    for (let i = 0; i < n - 1; i++) {
      const p0 = at(i - 1), p1 = at(i), p2 = at(i + 1), p3 = at(i + 2);
      const count = i === n - 2 ? subs + 1 : subs;
      for (let s = 0; s < count; s++) {
        const t = s / subs, t2 = t * t, t3 = t2 * t, row = [];
        for (let k = 0; k < p1.length; k++) {
          const v = 0.5 * (2 * p1[k] + (-p0[k] + p2[k]) * t + (2 * p0[k] - 5 * p1[k] + 4 * p2[k] - p3[k]) * t2 + (-p0[k] + 3 * p1[k] - 3 * p2[k] + p3[k]) * t3);
          row.push(k === 2 ? Math.max(0, v) : v);
        }
        out.push(row);
      }
    }
    return out;
  };

  // A stream as one polygon: the smoothed [x, y, halfWidth] points, offset to each side by their
  // half width, so streams that share an end point join without a seam.
  const streamPoly = (pts, subs = 5) => {
    const sp = smoothPts(pts, subs), left = [], right = [];
    for (let i = 0; i < sp.length; i++) {
      const [x, y, hw] = sp[i];
      const prev = sp[Math.max(0, i - 1)], next = sp[Math.min(sp.length - 1, i + 1)];
      const dx = next[0] - prev[0], dy = next[1] - prev[1], len = Math.hypot(dx, dy) || 1;
      const nx = -dy / len, ny = dx / len;
      left.push([x + nx * hw, y + ny * hw]);
      right.push([x - nx * hw, y - ny * hw]);
    }
    return left.concat(right.reverse());
  };

  // A gouache edge on a stream's banks, rougher on a wide one; a hairline rivulet stays smooth.
  const bankWobble = (pts, maxHw, r) => (maxHw >= 14 ? wobble(pts, 0.9, 60, r) : maxHw >= 6 ? wobble(pts, 0.5, 55, r) : pts);

  const drawBraids = (uid) => {
    const r = WLV.rng(5141);
    let defs = "<defs>", b = "", bankShadow = "", water = "", waterClip = "";
    b += rect(0, 0, W, H, "duo-lit");
    // the terraces above the plain, each edge with a shaded bank under it, and the plain's far edge
    const hiEdge = smoothPts([[-40, 210], [280, 178], [640, 224], [1040, 168], [1390, 206], [1640, 184]], 6);
    const midEdge = smoothPts([[-40, 392], [240, 344], [580, 398], [940, 336], [1280, 386], [1640, 352]], 6);
    const lowEdge = smoothPts([[-40, 846], [290, 826], [620, 858], [980, 872], [1320, 834], [1640, 854]], 6);
    const dropBand = (edge, dy) => edge.concat(edge.slice().reverse().map(([x, y]) => [x, y + dy]));
    b += poly(dropBand(midEdge, 14), "snow-shade");
    b += poly([[-40, -20], [1640, -20]].concat(midEdge.slice().reverse()), "ground");
    b += poly(dropBand(hiEdge, 10), "snow-shade");
    b += poly([[-40, -20], [1640, -20]].concat(hiEdge.slice().reverse()), "trunk");
    // two gravel washes on the plain, and the near bank
    const washA = smoothPts([[120, 585], [410, 488], [820, 514], [1080, 598], [880, 698], [440, 692], [120, 585]], 6);
    const washB = smoothPts([[820, 736], [1160, 622], [1540, 608], [1660, 718], [1390, 816], [1020, 804], [820, 736]], 6);
    b += poly(wobble(washA, 1.4, 70, r), "ground");
    b += poly(wobble(washB, 1.4, 70, r), "ground");
    b += poly(lowEdge.concat([[1640, 920], [-40, 920]]), "ground");
    b += poly(lowEdge.map(([x, y]) => [x, y + 36]).concat([[1640, 920], [-40, 920]]), "trunk");

    // the light: two wide bands a tile, over the land here and again over the water below
    const bands = slantBands(r, { x0: -40, x1: W + 40, cFrom: 0, cTo: H + WLV.slantSlope() * (W + 40), period: PERIOD, count: 2, wMin: 56, wMax: 128 });
    const wobBands = bands.map((p) => wobble(p, 1.8, 70, r));
    b += `<g id="${uid}-light-s" class="s-light-group">${wobBands.map((p) => poly(p, "light")).join("")}</g>`;

    // the streams, as [x, y, halfWidth] points
    const branches = [
      // the three main channels
      [[-40, 625, 29], [140, 598, 33], [345, 642, 23], [520, 616, 28], [715, 566, 36], [985, 648, 32], [1170, 584, 40], [1395, 626, 27], [1640, 588, 34]],
      [[-40, 512, 17], [190, 540, 23], [385, 488, 27], [605, 518, 18], [735, 564, 23], [910, 486, 28], [1135, 520, 20], [1310, 478, 25], [1495, 524, 21], [1640, 496, 19]],
      [[-40, 748, 21], [195, 712, 27], [405, 774, 31], [655, 738, 23], [890, 786, 29], [1155, 742, 25], [1385, 782, 28], [1640, 736, 25]],
      // the braids between them, leaving and joining at shallow angles
      [[-40, 682, 10], [65, 646, 10], [140, 598, 11]],
      [[-40, 566, 9], [78, 528, 9], [190, 540, 10]],
      [[140, 598, 10], [235, 658, 11], [355, 738, 10], [405, 774, 11]],
      [[190, 540, 10], [295, 578, 10], [435, 604, 9], [520, 616, 11]],
      [[345, 642, 10], [485, 692, 12], [605, 728, 10], [655, 738, 11]],
      [[655, 738, 11], [815, 678, 12], [985, 648, 13]],
      [[715, 566, 11], [845, 536, 10], [995, 558, 10], [1170, 584, 13]],
      [[890, 786, 11], [1015, 742, 10], [1105, 658, 10], [1170, 584, 11]],
      [[1015, 742, 9], [1088, 754, 9], [1155, 742, 11]],
      [[385, 488, 9], [520, 444, 11], [725, 466, 10], [910, 486, 11]],
      [[910, 486, 9], [1075, 442, 12], [1220, 462, 10], [1310, 478, 10]],
      [[1170, 584, 12], [1285, 678, 11], [1385, 782, 13]],
      [[1395, 626, 10], [1515, 678, 10], [1640, 662, 11]],
      [[1310, 478, 9], [1435, 548, 10], [1555, 578, 10], [1640, 588, 11]],
      [[195, 712, 8], [315, 810, 10], [545, 822, 9], [655, 738, 8]],
      [[890, 786, 9], [1045, 834, 10], [1255, 814, 9], [1385, 782, 9]],
      // hairline rivulets, a few, kept out of the narrow islands
      [[140, 598, 3.5], [250, 626, 2.8], [345, 642, 3.5]],
      [[520, 444, 3], [645, 424, 2.6], [810, 456, 3], [910, 486, 3.5]],
      [[655, 738, 3.5], [765, 766, 2.8], [890, 786, 3.5]],
      [[985, 648, 3], [1120, 632, 2.6], [1285, 678, 3]],
      [[1075, 442, 3], [1215, 418, 2.6], [1395, 448, 3], [1495, 524, 3.5]],
      [[1395, 626, 3], [1510, 612, 2.6], [1640, 624, 3]],
      [[545, 822, 3.8], [665, 852, 2], [775, 856, 0]],
      [[145, 798, 0], [218, 792, 1.8], [315, 810, 3.2]],
      // feeder streams on the terraces, in view where a phone cuts the picture to its middle
      [[-40, 290, 11], [185, 255, 13], [415, 315, 15], [610, 388, 13], [725, 466, 12]],
      [[-40, 188, 6.5], [215, 206, 8.5], [415, 315, 9]],
      [[415, 315, 9], [655, 252, 12], [925, 312, 14], [1120, 396, 12], [1220, 462, 11]],
      [[655, 252, 7.5], [895, 196, 9.5], [1165, 248, 11], [1395, 212, 9.5], [1640, 258, 10]],
      [[-40, 412, 10], [155, 392, 11], [305, 444, 10], [385, 488, 11]],
      [[1165, 248, 7.5], [1335, 336, 8.5], [1485, 392, 7.5], [1640, 368, 8.5]],
      [[215, 206, 3.5], [445, 172, 3], [655, 252, 3.5]],
      [[1120, 396, 3.5], [1215, 438, 3], [1310, 478, 3.5]],
      [[445, 172, 2.8], [665, 124, 3], [895, 196, 3.5]],
      [[1165, 248, 3], [1320, 148, 1.8], [1465, 128, 0]],
      [[-40, 128, 3.5], [85, 142, 2.8], [215, 206, 3.5]]
    ];

    // each stream: its water, and its cut bank a little up and to the left in shade
    branches.forEach((pts, i) => {
      const maxHw = Math.max(...pts.map((p) => p[2]));
      const subs = maxHw >= 10 ? 5 : 4;
      const shape = bankWobble(streamPoly(pts, subs), maxHw, r);
      const id = `${uid}-br${i}`;
      defs += poly(shape, "", ` id="${id}"`);
      const shPts = pts.map(([x, y, hw]) => [x - Math.min(1.6, hw * 0.05), y - (maxHw >= 10 ? 3.4 : 1.8), hw]);
      bankShadow += poly(streamPoly(shPts, subs), "snow-shade");
      water += use(id, "duo-shadow");
      waterClip += use(id);
    });

    defs += `<clipPath id="${uid}-water">${waterClip}</clipPath></defs>`;
    b += bankShadow + water;
    b += `<g clip-path="url(#${uid}-water)"><g id="${uid}-light-w" class="s-light-group">${wobBands.map((p) => poly(p, "trunk")).join("")}</g></g>`;
    return svg(W, H, defs + b);
  };

  WLV.register("V-45", (el) => {
    const uid = WLV.uid("braids");
    el.innerHTML = drawBraids(uid);
    const ls = el.querySelector(`#${uid}-light-s`), lw = el.querySelector(`#${uid}-light-w`);
    // The light drifts down, one tile every T seconds, on the land and the water together; the still
    // frame is at 10 s.
    let lit = 0;
    WLV.loop(el, (t) => {
      lit = t;
      const tr = `translate(0 ${n1(PERIOD * ((t / T) % 1))})`;
      ls.setAttribute("transform", tr);
      lw.setAttribute("transform", tr);
    }, { fps: 24, stillT: 10 });
    // The glimpse behind the picture (kit.js) drifts down with the light, at the light's pace in
    // pixels of the drawing as it is cut to the box (xMidYMax slice).
    WLV.glimpse(el, { moving: ".s-light-group", drift: (w, h) => PERIOD * (lit / T) * Math.max(w / W, h / H) });
  });
})();
