// V-43: the intro pictures (13 Dec; A3 since 18 Dec, from explorations/intro-neon/). What a setup
// does, on the extension's short screen before the password for "I have a wallet" and "I have a
// Safe" (components.css, 41): flat hairline plates with short words, and characters drawn in DM Mono.
// Two pictures, by the box's modifier class:
//   .intro-pic--wallet  two plates side by side, linked by "Send" over a pulse of characters:
//                       on the left your wallet, a wallet in dotted characters, "Your wallet" and
//                       "Stays untouched"; on the right, under an amber top edge, the turning # mark
//                       (V-42) small, "Winterlock" and "New wallet".
//   .intro-pic--safe    a flat box, "Safe" and "Signers" over three signers' bands in characters,
//                       shaded snow to violet at the slant, and a dashed amber place for a fourth;
//                       under that place a pulse rising from your Winterlock signer, a chip with the
//                       # mark (the brand mark's own paths, never Safe's logo) and its label,
//                       data-signer.
// The motion, on the beat of the system's characters (BEAT, 0.34 s), a loop of LOOP beats (6.8 s):
//   wallet  a "*" runs along the track to the arrowhead, a cell a beat, and the arrowhead lights;
//           then the track rests, the arrowhead amber;
//   safe    a ":" rises from the chip to the arrowhead "^" under the empty place, a row a beat;
//           then it rests, the arrowhead amber.
// No character changes more than 3 times a second; only the characters that change are touched.
// Off screen it pauses (WLV.loop). With reduced motion each is its still frame: the wallet's "*" on
// the track's second cell, the Safe's ":" on its lowest. The turning mark keeps its own rules (turn.js).
// Decoration only: kit.js sets aria-hidden, and the screen's lines say what the picture shows.
// A plain script: load kit.js, then turn.js, first; without turn.js the mark's place stays empty. It
// mounts at once, as it opens its screen, and mounts the mark it draws.
//   <div class="intro-pic intro-pic--wallet" data-v="V-43"></div>
//   <div class="intro-pic intro-pic--safe" data-v="V-43" data-signer="Your Winterlock signer"></div>
(function () {
  "use strict";
  const WLV = window.WLV;
  if (!WLV || !WLV.register) return;

  // The knobs. BEAT: seconds a step lasts, the beat of the system's characters. LOOP: beats in a
  // loop (20, 6.8 s).
  const BEAT = 0.34, LOOP = 20;
  const SVG = "http://www.w3.org/2000/svg";

  // The picture's own words.
  const WORDS = { from: ["Your wallet", "Stays untouched"], to: ["Winterlock", "New wallet"], send: "Send", safe: "Safe", signers: "Signers" };

  // Inks, as classes: i --ink-on-dark, m muted, r the rule, f the field's edge, v violet, a amber.
  // Your wallet, 19 by 9, in dotted characters: the dots and its inside in the rule's ink, its
  // outline muted, its fold and its snap in the field's edge.
  const WALLET = [
    "· · · · · · · · · ·",
    "· .-------------. ·",
    "· |=============| ·",
    "· |:::::::::::::| ·",
    "· |:::::::.-----| ·",
    "· |:::::::|  *  | ·",
    "· |:::::::'-----| ·",
    "· '-------------' ·",
    "· · · · · · · · · ·"
  ];
  const walletInk = (ch) => (ch === "·" || ch === ":" ? "r" : ch === "=" || ch === "*" ? "f" : ch === " " ? "" : "m");

  // The signers' bands, 62 by 6: three bands of 12 cells, 4 apart, shaded "###%%**++=-:" from snow
  // through the field's edge to violet, leaning as the slant does, then the place for a fourth, a
  // dashed amber outline 11 cells wide. LEAD: each row's blank cells before its first band, so the
  // place's lowest row starts at cell 48 (components.css, 41, sets the pulse under it there).
  const LEAD = [3, 3, 2, 1, 1, 0];
  const bandsRow = (r) => {
    const band = r % 2 ? [["##", "i"], ["%%%**", "f"], ["++=-:", "v"]] : [["###", "i"], ["%%**", "f"], ["++=-:", "v"]];
    const runs = [[" ".repeat(LEAD[r]), ""]];
    for (let k = 0; k < 3; k++) runs.push(...band, ["    ", ""]);
    if (r === 0 || r === LEAD.length - 1) runs.push(["- - - - - -", "a"]);
    else runs.push(["|", "a"], [" ", ""], ["· · · ·", "r"], [" ", ""], ["|", "a"]);
    return runs;
  };

  // The brand mark's paths (kit.js, MARK_INK and MARK_LIGHT; viewBox 0 0 32 32).
  const MARK_INK = "M1 8.5H31V12.5H1ZM1 19.5H31V23.5H1ZM11.82 2H16.02L14.3 7.2H10.1ZM7.93 13.8H12.13L10.67 18.2H6.47ZM4.3 24.8H8.5L6.78 30H2.58ZM21.22 2H25.42L23.7 7.2H19.5ZM13.7 24.8H17.9L16.18 30H11.98Z";
  const MARK_LIGHT = "M17.33 13.8H21.53L20.07 18.2H15.87Z";

  // The pulses: each frame the cell lit, or -1 at rest. Send's track is cells 0 to 3 and its
  // arrowhead ">" cell 4; the "*" crosses them on beats 0 to 4. The Safe's arrowhead "^" is cell 0,
  // at the top, its track cells 1 and 2; the ":" rises from cell 2 on beats 0 to 2.
  const sendAt = (b) => (b <= 4 ? b : -1);
  const riseAt = (b) => (b < 3 ? 2 - b : -1);
  const SEND_STILL = 1, RISE_STILL = 2;
  const sendCell = (i, pos) => (i === 4 ? [">", pos === 4 || pos < 0 ? "a" : "f"] : i === pos ? ["*", "a"] : ["·", "m"]);
  const riseCell = (i, pos) => (i === 0 ? ["^", pos === 0 || pos < 0 ? "a" : "f"] : i === pos ? [":", "a"] : ["·", "m"]);

  const node = (tag, cls, text) => {
    const el = document.createElement(tag);
    el.className = cls;
    if (text) el.textContent = text;
    return el;
  };
  // Characters in DM Mono: rows of runs [text, ink], each run with an ink a <span>.
  const art = (cls, rows) => {
    const el = node("div", "intro-pic__art " + cls);
    rows.forEach((runs, r) => {
      if (r) el.appendChild(document.createTextNode("\n"));
      for (const [text, ink] of runs) {
        if (!ink) el.appendChild(document.createTextNode(text));
        else el.appendChild(node("span", "g-" + ink, text));
      }
    });
    return el;
  };
  // A row of the wallet in runs of one ink, a blank taking the ink of the run before it.
  const inked = (row) => [...row].reduce((runs, ch) => {
    const last = runs[runs.length - 1], ink = walletInk(ch);
    if (last && (ch === " " || last[1] === ink)) last[0] += ch;
    else runs.push([ch, ink]);
    return runs;
  }, []);
  // A pulse: one <span> per cell, `between` between two (a new row for the Safe's).
  const pulse = (cls, n, between) => {
    const el = node("div", "intro-pic__art " + cls);
    const cells = [];
    for (let i = 0; i < n; i++) {
      if (i && between) el.appendChild(document.createTextNode(between));
      cells.push(el.appendChild(document.createElement("span")));
    }
    return { el, cells, shown: cells.map(() => "") };
  };
  const show = (p, cell, pos) => p.cells.forEach((span, i) => {
    const [ch, ink] = cell(i, pos);
    if (p.shown[i] === ch + ink) return;
    span.textContent = ch;
    span.className = "g-" + ink;
    p.shown[i] = ch + ink;
  });
  const plate = (cls, inside, words) => {
    const el = node("div", "intro-pic__plate" + cls);
    el.appendChild(node("div", "intro-pic__slot")).appendChild(inside);
    el.appendChild(node("span", "intro-pic__title", words[0]));
    el.appendChild(node("span", "intro-pic__sub", words[1]));
    return el;
  };
  const chipMark = () => {
    const svg = document.createElementNS(SVG, "svg");
    svg.setAttribute("class", "intro-pic__chip-mark");
    svg.setAttribute("viewBox", "0 0 32 32");
    svg.setAttribute("focusable", "false");
    for (const [cls, d] of [["mark__ink", MARK_INK], ["mark__light", MARK_LIGHT]]) {
      const path = svg.appendChild(document.createElementNS(SVG, "path"));
      path.setAttribute("class", cls);
      path.setAttribute("d", d);
    }
    return svg;
  };

  WLV.register("V-43", (el) => {
    const safe = el.classList.contains("intro-pic--safe");
    el.textContent = "";
    let p, cell, at, still;
    if (safe) {
      p = pulse("intro-pic__rise", 3, "\n");
      cell = riseCell, at = riseAt, still = RISE_STILL;
      const box = node("div", "intro-pic__box");
      box.appendChild(node("div", "intro-pic__top")).append(node("span", "intro-pic__name", WORDS.safe), node("span", "intro-pic__role", WORDS.signers));
      box.appendChild(art("intro-pic__bands", LEAD.map((_, r) => bandsRow(r))));
      const under = node("div", "intro-pic__under");
      under.appendChild(p.el);
      const chip = node("span", "intro-pic__chip");
      chip.append(chipMark(), document.createTextNode(el.dataset.signer || ""));
      el.append(box, under, chip);
    } else {
      p = pulse("intro-pic__pulse", 5, "");
      cell = sendCell, at = sendAt, still = SEND_STILL;
      const send = node("div", "intro-pic__send");
      send.append(node("span", "intro-pic__send-word", WORDS.send), p.el);
      const mark = node("div", "hero-mark intro-pic__mark");
      mark.dataset.v = "V-42";
      el.append(plate("", art("intro-pic__glyph", WALLET.map(inked)), WORDS.from), send, plate(" intro-pic__plate--new", mark, WORDS.to));
      // The turning mark, now that it is in the page; mountAll mounts each box once.
      if (WLV.mountAll) WLV.mountAll(el);
    }
    show(p, cell, WLV.reduced() ? still : at(0));

    // Drawn on the beat: each frame sleeps until the next beat. With reduced motion, the still frame.
    WLV.loop(el, (t) => {
      if (WLV.reduced()) { show(p, cell, still); return false; }
      const b = Math.floor(t / BEAT);
      show(p, cell, at(b % LOOP));
      return Math.max(0.02, (b + 1) * BEAT - t);
    }, { fps: 15, eager: true });
  }, { eager: true });
})();
