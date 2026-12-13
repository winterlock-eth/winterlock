// Three spur gears on the same DM Mono grid as the turning mark. One tooth of
// the driver advances both neighbours by one tooth, alternating direction.
(function () {
  "use strict";
  const WLV = window.WLV;
  if (!WLV || !WLV.register) return;

  const TAU = 2 * Math.PI;
  const RAMP = " .:-=+*%#";
  const gears = [{ x: 10, y: 12.2, teeth: 16, spokes: 6, phase: 3.8, direction: 1 }];

  // Pitch radius = teeth / 2. At the line of centres a tip meets a gap.
  function mesh(teeth, spokes, angle) {
    const prev = gears[gears.length - 1];
    const distance = (prev.teeth + teeth) / 2;
    gears.push({
      x: prev.x + distance * Math.cos(angle),
      y: prev.y + distance * Math.sin(angle),
      phase: (prev.teeth + teeth) * angle + (teeth - 1) * Math.PI - prev.phase,
      direction: -prev.direction, teeth, spokes
    });
  }
  mesh(10, 0, -0.45);
  mesh(12, 4, 0.5);

  // The face is a ring, spokes and a hub. Taper the teeth towards their tips.
  // Return the distance inside the nearest edge for shading the bevel.
  function face(gear, x, y, phase) {
    const r = Math.sqrt(x * x + y * y);
    const radius = gear.teeth / 2;
    const h = r - radius;
    const bore = gear.spokes ? 1.1 : 2.3;
    if (h > 0.94 || r < bore) return -1;
    const a = Math.atan2(y, x) - phase / gear.teeth;
    let edge = Math.min(0.94 - h, r - bore);
    if (h > -1.65) {
      const t = a * gear.teeth / TAU;
      const tooth = 0.73 - 0.38 * h - Math.PI * Math.abs(t - Math.round(t));
      edge = Math.min(edge, Math.max(-1.14 - h, tooth));
    }
    if (gear.spokes) {
      const spoke = 0.68 - Math.abs(r * Math.sin(a * gear.spokes / 2)) * 2 / gear.spokes;
      edge = Math.min(edge, Math.max(2.1 - r, spoke, h + 2.38));
    }
    return edge;
  }

  WLV.register("proof-gears", (el) => {
    const box = WLV.canvas(el);
    const button = el.parentElement.querySelector(".sec-motion");
    const family = WLV.css("--font-mono", el) || "monospace";
    const p = WLV.palette(el);
    const inks = [p.heading, p.violet, WLV.mix(p.amber, p.amberText, 0.3), p.amberText];
    let time = 0, paused = false;

    function draw(_, dt) {
      if (!paused) time += dt;
      const { w, h, ctx } = box.resize();
      const fs = Math.max(5, Math.min(8, w / 70));
      ctx.clearRect(0, 0, w, h);
      ctx.font = fs + "px " + family;
      ctx.textBaseline = "middle";
      // At small sizes the browser may round each glyph to a whole pixel.
      const cw = ctx.measureText("#").width, ch = fs * 0.96;
      const scale = Math.min(w / 40, h / 24);
      const cols = Math.floor(w / cw), rows = Math.floor(h / ch);
      const left = (w - cols * cw) / 2, top = (h - rows * ch) / 2;
      const advance = WLV.reduced() ? 0 : time * TAU / 2.4;

      // Look down at the gears at a slight angle. Trace each cell from the
      // top surface towards the back, leaving the cut-outs open to the page.
      for (let row = 0; row < rows; row++) {
        const lines = ["", "", "", ""];
        const py = top + (row + 0.5) * ch;
        for (let col = 0; col < cols; col++) {
          const px = left + (col + 0.5) * cw;
          let ink = -1, glyph = " ";
          for (let i = 0; i < gears.length; i++) {
            const gear = gears[i];
            const x = (px - w / 2) / scale + 20 - gear.x;
            const y = ((py - h / 2) / scale - 0.65) / 0.89 + 11.6 - gear.y;
            const radius = gear.teeth / 2;
            if (Math.abs(x) > radius + 1 || Math.abs(y) > radius + 3) continue;
            const phase = gear.phase + gear.direction * advance;
            for (let depth = 0; depth <= 4; depth++) {
              const edge = face(gear, x, y - depth * 0.19, phase);
              if (edge < 0) continue;
              const light = (x + y * 0.5) / radius;
              const level = depth ? 4.2 - light : edge < 0.32 ? 8 : 6.65 - light * 1.1;
              glyph = RAMP[Math.round(level)];
              ink = (i === 1 ? 2 : 0) + (depth || (i === 1 && edge < 0.32) ? 1 : 0);
              break;
            }
            if (ink >= 0) break;
          }
          for (let k = 0; k < lines.length; k++) lines[k] += k === ink ? glyph : " ";
        }
        lines.forEach((line, k) => {
          if (!line.trim()) return;
          ctx.fillStyle = inks[k];
          ctx.fillText(line, left, py);
        });
      }
      return !paused;
    }

    const loop = WLV.loop(el, draw, { fps: 16, eager: true });
    button.hidden = false;
    button.addEventListener("click", () => {
      paused = !paused;
      button.toggleAttribute("data-paused", paused);
      button.setAttribute("aria-label", paused ? "Play gears" : "Pause gears");
      if (!paused) loop.wake();
    });
    document.fonts.load("16px " + family).then(loop.redraw, () => {});
  }, { eager: true });
})();
