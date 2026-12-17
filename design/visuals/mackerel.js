// V-46: mackerel sky. A daylight sky in flat gouache strata, cool at the top and warming to dusk
// pink at the foot, with flocks of slender mackerel clouds in the strata's duotone, finer toward
// the horizon, and bands of low light at the slant (18.3°) behind them, drifting slowly down (one
// tile every 32 s): pale in the cool sky, warm in the pink. Inline SVG, seeded, so it is the same
// drawing on every load. While the page scrolls past it, the glimpse (kit.js) shows the hashes
// behind it, drifting with the light. Decoration only: aria-hidden.
// A plain script: load kit.js first. Mount: <div class="breaker" data-v="V-46"></div>.
(function () {
  "use strict";
  const WLV = window.WLV;
  const { n1, box, poly, rect, use, svg, wobble } = WLV.draw;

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

  // A lens about (cx, cy), `rx` wide each way, ryTop above and ryBot below, pinched at its ends
  // and sheared by `skew`: one lobe of a cloud, as `steps` points.
  const ribbon = (cx, cy, rx, ryTop, ryBot, skew, steps) => {
    const out = [];
    for (let i = 0; i < steps; i++) {
      const a = (i / steps) * Math.PI * 2, ca = Math.cos(a), sa = Math.sin(a);
      const env = Math.pow(Math.abs(sa), 1.35) * Math.sign(sa);
      out.push([cx + ca * rx + env * skew, cy + env * (sa < 0 ? ryTop : ryBot)]);
    }
    return out;
  };

  const drawMackerel = (uid) => {
    const r = WLV.rng(5182);
    let defs = "<defs>", b = "";
    // the sky in flat strata, top to foot; the upper sky and the pink one are kept to clip the light
    const midSky = wobble(box(-20, 505, W + 40, 180), 3, 90, r);
    const pinkSky = wobble(box(-20, 628, W + 40, 290), 3, 90, r);
    const blushSky = wobble(box(-20, 808, W + 40, 112), 2.5, 90, r);
    defs += poly(box(-20, -20, W + 40, 650), "", ` id="${uid}-hi"`);
    defs += poly(pinkSky, "", ` id="${uid}-lo"`);
    defs += `<clipPath id="${uid}-clip-hi">${use(`${uid}-hi`)}</clipPath>`;
    defs += `<clipPath id="${uid}-clip-lo">${use(`${uid}-lo`)}</clipPath></defs>`;

    b += rect(0, 0, W, H, "bg");
    b += poly(midSky, "bg-far");
    b += use(`${uid}-lo`, "duo-lit");
    b += poly(blushSky, "ground");

    // the light behind the clouds: two wide bands a tile, pale in the upper sky, warm in the pink
    const bands = slantBands(r, { x0: -40, x1: W + 40, cFrom: 0, cTo: H + WLV.slantSlope() * (W + 40), period: PERIOD, count: 2, wMin: 58, wMax: 134 });
    const wobBands = bands.map((p) => wobble(p, 1.8, 70, r));
    b += `<g clip-path="url(#${uid}-clip-hi)"><g id="${uid}-light-h" class="s-light-group">${wobBands.map((p) => poly(p, "trunk")).join("")}</g></g>`;
    b += `<g clip-path="url(#${uid}-clip-lo)"><g id="${uid}-light-l" class="s-light-group">${wobBands.map((p) => poly(p, "light")).join("")}</g></g>`;

    // A flock: four to six slender lobes in a row about (cx, cy), `span` long, each with a thin
    // pale rim under it where rimCls is given.
    const flock = (cx, cy, span, ry, cls, rimCls) => {
      let s = "", rims = "";
      const lobes = 4 + Math.floor(r() * 3);
      for (let k = 0; k < lobes; k++) {
        const u = k / (lobes - 1) - 0.5;
        const lx = cx + u * span * 0.78 + (r() - 0.5) * span * 0.14;
        const ly = cy + (r() - 0.5) * ry * 0.58;
        const lrx = span * (0.28 + r() * 0.24) * (1 - Math.abs(u) * 0.4);
        const lry = ry * (0.62 + r() * 0.46) * (1 - Math.abs(u) * 0.35);
        if (rimCls) rims += poly(wobble(ribbon(lx, ly + lry * 0.22, lrx * 0.92, lry * 0.18, lry * 0.38, -16, 16), 0.8, 44, r), rimCls);
        s += poly(wobble(ribbon(lx, ly, lrx, lry, lry * 0.34, -22, 18), 1.1, 44, r), cls);
      }
      return rims + s;
    };

    // Where the clouds gather: a flock is left out where this falls under its threshold, so the
    // sky shows between the drifts.
    const density = (x, y) => {
      const a = (x / W) * Math.PI * 2;
      return 0.5 * Math.sin(a * 2 + y / 125 + 0.6) + 0.36 * Math.cos(a * 3 - y / 90 + 1.9) + 0.2 * Math.sin(a * 5 + y / 65);
    };

    let clouds = "";
    // high, sparse wisps, in view where a phone cuts the picture to its middle
    for (let i = 0; i < 22; i++) {
      const f = i / 21, y = 75 + f * 355 + (r() - 0.5) * 24, cx = r() * W;
      if (density(cx, y) < -0.02) continue;
      const span = 220 + r() * 280, ry = 10 + r() * 9;
      clouds += flock(cx, y, span, ry, f < 0.5 ? "trunk" : "trunk-mid", "");
    }
    // the middle flocks in the duotone, across the upper sky a wide screen shows (y 435 to 660)
    for (let i = 0; i < 34; i++) {
      const f = r(), y = 435 + f * 225, cx = r() * W;
      if (density(cx, y) < -0.08) continue;
      const span = (195 + r() * 245) * (1.08 - f * 0.3), ry = (15 - f * 5.5) * (0.76 + r() * 0.38);
      clouds += flock(cx, y, span, ry, f < 0.45 ? "duo-shadow" : "duo-mid", f > 0.35 ? "trunk" : "");
    }
    // fine ripples over the pink sky, thinner and shorter toward the horizon
    for (let i = 0; i < 54; i++) {
      const f = Math.pow(r(), 0.78), y = 655 + f * 225, cx = r() * W;
      if (density(cx, y) < -0.05 - f * 0.08) continue;
      const span = (125 + r() * 185) * (1 - f * 0.44), ry = (8.5 - f * 5.2) * (0.72 + r() * 0.42);
      clouds += flock(cx, y, span, ry, f < 0.5 ? "duo-shadow" : "duo-mid", "");
    }

    b += clouds;
    return svg(W, H, defs + b);
  };

  WLV.register("V-46", (el) => {
    const uid = WLV.uid("mackerel");
    el.innerHTML = drawMackerel(uid);
    const lh = el.querySelector(`#${uid}-light-h`), ll = el.querySelector(`#${uid}-light-l`);
    // The light drifts down, one tile every T seconds, in both skies together; the still frame is
    // at 11 s.
    let lit = 0;
    WLV.loop(el, (t) => {
      lit = t;
      const tr = `translate(0 ${n1(PERIOD * ((t / T) % 1))})`;
      lh.setAttribute("transform", tr);
      ll.setAttribute("transform", tr);
    }, { fps: 24, stillT: 11 });
    // The glimpse behind the picture (kit.js) drifts down with the light, at the light's pace in
    // pixels of the drawing as it is cut to the box (xMidYMax slice).
    WLV.glimpse(el, { moving: ".s-light-group", drift: (w, h) => PERIOD * (lit / T) * Math.max(w / W, h / H) });
  });
})();
