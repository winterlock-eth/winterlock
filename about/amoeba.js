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
  const LOOP = 12;
  const STILL_T = 6;
  const FRAME = 395;
  const HALF = FRAME / 2;

  // Five metaballs inspired by leapdao/leapdao-website (static/amoebe.js), given wider
  // staggered harmonic orbits (integer multiples of TAU / LOOP) so the silhouette wobbles
  // visibly as a single liquid amoeba rather than sitting near a circle.
  const BALLS = [
    { bx: 158, by: 162, r: 66, warm: 0, ax: 64, ay: 46, fx: 1, fy: 1, px: 0.0, py: 1.4, rp: 0.2 },
    { bx: 238, by: 162, r: 60, warm: 0, ax: 56, ay: 66, fx: -1, fy: 2, px: 1.8, py: 0.4, rp: 2.1 },
    { bx: 198, by: 204, r: 68, warm: 0, ax: 68, ay: 50, fx: 2, fy: -1, px: 3.7, py: 2.5, rp: 3.6 },
    { bx: 158, by: 232, r: 62, warm: 1, ax: 62, ay: 56, fx: -1, fy: 1, px: 0.9, py: 4.1, rp: 4.9 },
    { bx: 244, by: 224, r: 58, warm: 1, ax: 58, ay: 62, fx: 1, fy: -1, px: 2.9, py: 1.1, rp: 1.5 }
  ];

  const state = BALLS.map((b) => ({
    warm: b.warm,
    x: b.bx,
    y: b.by,
    k: Math.pow(b.r, 1.9)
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

    function updateBalls(a) {
      for (let i = 0; i < BALLS.length; i++) {
        const b = BALLS[i];
        const s = state[i];
        s.x = b.bx + b.ax * Math.cos(a * b.fx + b.px);
        s.y = b.by + b.ay * Math.sin(a * b.fy + b.py);
        const breathe = 1 + 0.14 * Math.sin(a + b.rp);
        s.k = Math.pow(b.r * breathe, 1.9);
      }
    }

    function draw(_, dt) {
      const reduced = WLV.reduced();
      if (!paused && !reduced) elapsed += Math.min(dt, 0.1);
      const t = reduced ? STILL_T : elapsed;
      const a = (t / LOOP) * TAU;
      const { w, h, ctx } = box.resize();
      if (w < 16 || h < 16) return !paused;

      updateBalls(a);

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

          // Surface-tension wobble so the outer contour undulates continuously.
          const theta = Math.atan2(fy - HALF, fx - HALF);
          const wobble = 1 + 0.14 * Math.sin(3 * theta + 2 * a) + 0.09 * Math.sin(4 * theta - 3 * a + 1.1);
          const total = field * wobble;

          let ink = -1;
          let glyph = " ";

          if (total >= 1) {
            // Smooth liquid dome using a log-compressed height so centres never spike into hard rings.
            const excess = total - 1;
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

    const loop = WLV.loop(el, draw, { fps: 24, stillT: STILL_T });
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
