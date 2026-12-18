// LeapDAO’s amoeba, rebuilt on Alpenglow’s DM Mono character grid.
// Preserves the five-metaball field from leapdao/leapdao-website (static/amoebe.js):
// sum(r^1.9 / d^2) >= 1 over a 450x450 frame, with two warm and three cool lobes
// mapped onto the surrounding stratum’s tokens.
(function () {
  "use strict";
  const WLV = window.WLV;
  if (!WLV || !WLV.register) return;

  const TAU = 2 * Math.PI;
  const RAMP = " .:-=+*%#";
  const LOOP = 24;
  const STILL_T = 12;
  const FRAME = 390;
  const CX = 214;
  const CY = 200;
  const POWER = Math.pow(70, 1.9);

  // Original five circle centres from amoebe.js, paired with gentle harmonic orbits
  // (integer multiples of TAU / LOOP) so the silhouette flows continuously without seams.
  const BALLS = [
    { ox: 191, oy: 180, warm: 0, ax: 44, ay: 34, fx: 1, fy: 1, px: 0.2, py: 1.7, rp: 0.0 },
    { ox: 196, oy: 190, warm: 0, ax: 38, ay: 48, fx: -1, fy: 2, px: 2.1, py: 0.5, rp: 1.9 },
    { ox: 216, oy: 210, warm: 0, ax: 50, ay: 36, fx: 2, fy: -1, px: 4.0, py: 2.8, rp: 3.4 },
    { ox: 186, oy: 220, warm: 1, ax: 42, ay: 46, fx: -1, fy: 1, px: 1.1, py: 4.2, rp: 4.8 },
    { ox: 250, oy: 190, warm: 1, ax: 46, ay: 38, fx: 1, fy: -1, px: 3.3, py: 0.9, rp: 2.5 }
  ];

  // Spread the original cluster slightly outward so the five lobes stay distinct as they drift.
  const SPREAD = 1.65;
  const state = BALLS.map((b) => ({
    bx: FRAME / 2 + (b.ox - CX) * SPREAD,
    by: FRAME / 2 + (b.oy - CY) * SPREAD,
    warm: b.warm,
    x: 0,
    y: 0,
    k: POWER
  }));

  WLV.register("leap-amoeba", (el) => {
    const box = WLV.canvas(el);
    const button = el.parentElement && el.parentElement.querySelector(".about-motion");
    const family = WLV.css("--font-mono", el) || "monospace";
    const p = WLV.palette(el);

    // Directional light along Alpenglow’s 18.3° slant, coming from the upper left.
    const slant = (Math.abs(WLV.slantDeg()) * Math.PI) / 180;
    const lx = -Math.cos(slant) * 0.72;
    const ly = -Math.sin(slant) * 0.72 - 0.34;
    const lz = 0.62;
    const llen = Math.hypot(lx, ly, lz);
    const L = [lx / llen, ly / llen, lz / llen];

    // Three cool inks and two warm inks, derived purely from Alpenglow tokens.
    const inks = [
      WLV.mix(p.sky, p.violetTextDark, 0.42),
      WLV.mix(p.violetTextDark, p.onDark, 0.2),
      p.onDark,
      p.amber,
      p.amberTextDark
    ];

    let elapsed = STILL_T;
    let paused = false;

    function updateBalls(t) {
      const a = (t / LOOP) * TAU;
      for (let i = 0; i < BALLS.length; i++) {
        const b = BALLS[i];
        const s = state[i];
        s.x = b.ax * Math.cos(a * b.fx + b.px) + s.bx;
        s.y = b.ay * Math.sin(a * b.fy + b.py) + s.by;
        const breathe = 1 + 0.09 * Math.sin(a + b.rp);
        s.k = POWER * breathe * breathe;
      }
    }

    function draw(_, dt) {
      const reduced = WLV.reduced();
      if (!paused && !reduced) elapsed += Math.min(dt, 0.1);
      const t = reduced ? STILL_T : elapsed;
      const { w, h, ctx } = box.resize();
      if (w < 16 || h < 16) return !paused;

      updateBalls(t);

      const fs = Math.max(6.5, Math.min(9.5, w / 46));
      ctx.clearRect(0, 0, w, h);
      ctx.font = fs + "px " + family;
      ctx.textBaseline = "middle";

      const cw = ctx.measureText("#").width || fs * 0.6;
      const ch = fs * 1.04;
      const cols = Math.floor(w / cw);
      const rows = Math.floor(h / ch);
      const left = (w - cols * cw) / 2;
      const top = (h - rows * ch) / 2;
      const span = Math.min(w, h);
      const scale = FRAME / span;
      const ox = w / 2;
      const oy = h / 2;

      for (let row = 0; row < rows; row++) {
        const lines = ["", "", "", "", ""];
        const py = top + (row + 0.5) * ch;
        const fy = (py - oy) * scale + FRAME / 2;

        for (let col = 0; col < cols; col++) {
          const px = left + (col + 0.5) * cw;
          const fx = (px - ox) * scale + FRAME / 2;

          let field = 0;
          let warmField = 0;
          let gx = 0;
          let gy = 0;

          for (let i = 0; i < state.length; i++) {
            const s = state[i];
            const dx = fx - s.x;
            const dy = fy - s.y;
            const d2 = dx * dx + dy * dy + 1;
            const contribution = s.k / d2;
            field += contribution;
            if (s.warm) warmField += contribution;
            // Soften the gradient near ball centres so the interior reads as one smooth liquid surface.
            const sd2 = dx * dx + dy * dy + 1800;
            const g = (-2 * s.k) / (sd2 * sd2);
            gx += g * dx;
            gy += g * dy;
          }

          let ink = -1;
          let glyph = " ";

          if (field >= 1) {
            // Smooth liquid dome using a log-compressed height so centres never spike into hard rings.
            const excess = field - 1;
            const dome = Math.tanh(Math.log1p(excess * 1.6) * 0.62);
            const nz = 0.014 + dome * 0.024;
            const inv = 1 / Math.hypot(gx, gy, nz);
            const ndotl = Math.max(0, (-gx * L[0] - gy * L[1] + nz * L[2]) * inv);
            const rim = Math.min(1, Math.pow(excess * 1.9, 0.72));

            // Soft contour membrane rising smoothly into a luminous liquid crest.
            const tone = rim * (0.22 + 0.28 * dome + 0.50 * ndotl);
            const idx = Math.max(1, Math.min(RAMP.length - 1, Math.round(tone * (RAMP.length - 1))));
            glyph = RAMP[idx];

            const warmShare = warmField / field;
            if (rim < 0.24) {
              ink = warmShare > 0.44 ? 3 : 0;
            } else if (warmShare > 0.46) {
              ink = ndotl > 0.56 ? 4 : 3;
            } else if (warmShare > 0.36) {
              ink = ndotl > 0.64 ? 4 : (ndotl < 0.35 ? 3 : 2);
            } else if (ndotl > 0.62 && dome > 0.28) {
              ink = 2;
            } else if (tone < 0.42) {
              ink = 0;
            } else {
              ink = 1;
            }
          }

          for (let k = 0; k < lines.length; k++) {
            lines[k] += k === ink ? glyph : " ";
          }
        }

        for (let k = 0; k < lines.length; k++) {
          if (!lines[k].trim()) continue;
          ctx.fillStyle = inks[k];
          ctx.fillText(lines[k], left, py);
        }
      }

      return !paused;
    }

    const loop = WLV.loop(el, draw, { fps: 20, stillT: STILL_T });
    loop.redraw();

    if (button) {
      button.hidden = false;
      button.addEventListener("click", () => {
        paused = !paused;
        button.toggleAttribute("data-paused", paused);
        button.setAttribute("aria-label", paused ? "Play LeapDAO blob" : "Pause LeapDAO blob");
        if (!paused) loop.wake();
      });
    }

    document.fonts.load("16px " + family).then(loop.redraw, () => {});
  }, { eager: true });
})();
