// V-43: the intro pictures (13 Dec). What a setup does, drawn in DM Mono characters and read top to
// bottom, on the extension's short screen before the password for "I have a wallet" and "I have a
// Safe" (components.css, 41). Two pictures, by the box's modifier class:
//   .intro-pic--wallet  an ordinary wallet, two cards in it, its stitching and its clasp; a column
//                       of funds, "$" on a track of "·" with an arrowhead, running down into the
//                       Winterlock Wallet: the # mark in characters, drawn from the brand mark's
//                       shape, its cell of light amber. Each icon under its title, all in one
//                       centred column: data-from over the wallet, data-to over the mark. The two
//                       icons in the small characters (--text-glyph-fine), the column of funds at
//                       the mono size, as it was.
//   .intro-pic--safe    a vault with the word "Safe" on it (never Safe's logo), a dial and a row of
//                       three signers with a dotted place for one more; under it your Winterlock
//                       signer, a figure whose head is the # in amber, an arrowhead pointing up to
//                       the vault's door. Its label beside it: data-signer.
// The motion, on the beat of the system's characters (BEAT, 0.34 s), a loop of LOOP beats:
//   wallet  three "$" leave the wallet three rows apart and run down the column a row a beat; as
//           each reaches the mark, its cell of light shows amber hex, new hex for each, until the
//           last has arrived; then the column rests, a "$" waiting under the wallet.
//   safe    the signer rests under the door, steps up through it into the empty place a row a
//           beat, stays there, and is back under the door.
// No character changes more than 3 times a second; only the characters that change are touched.
// Off screen it pauses (WLV.loop). With reduced motion each is its still frame, the picture
// complete: the wallet's column with a "$" under the wallet and its arrowhead; the signer under the
// Safe's door, the arrowhead pointing up to its place. Decoration only: kit.js sets aria-hidden,
// and the screen's lines say what the picture shows.
// A plain script: load kit.js first. It mounts at once, as it opens its screen.
//   <div class="intro-pic intro-pic--wallet" data-v="V-43" data-from="Your wallet now" data-to="Winterlock Wallet"></div>
//   <div class="intro-pic intro-pic--safe" data-v="V-43" data-signer="Your Winterlock signer"></div>
(function () {
  "use strict";
  const WLV = window.WLV;
  if (!WLV || !WLV.register) return;

  // The knobs. BEAT: seconds a step lasts, the beat of the system's characters. LOOP: beats in a
  // loop (24, 8.16 s). GAP: beats between two "$" leaving the wallet. RUN: rows of the column a "$"
  // crosses before it reaches the mark. REST: the wallet's beat from which the column rests. UP:
  // the Safe's beats at which the signer takes each step up; HOLD: the beat it is back under the door.
  const BEAT = 0.34, LOOP = 24, GAP = 3, COINS = 3, RUN = 3, UP = [6, 7, 8, 9], HOLD = 21;
  const REST = (COINS - 1) * GAP + RUN + 2;
  const HEX = "0123456789abcdef";

  // A picture's rows, each a string, and a string of classes over it: " " the heading ink, "a" the
  // light (.g-a), "m" muted (.g-m).
  const art = (rows, cls) => rows.map((row, r) => [...row].map((ch, c) => ({ ch, k: ((cls && cls[r]) || "")[c] || " " })));
  const copy = (rows) => rows.map((row) => row.map((x) => ({ ch: x.ch, k: x.k })));
  const put = (rows, r, c, s, k) => [...s].forEach((ch, i) => { rows[r][c + i] = { ch, k: k || " " }; });

  // The wallet, 30 by 8: an ordinary one, two cards in it, a stitched seam along its top and its
  // foot, and its clasp on the right, a snap on it.
  const WALLET = art([
    "  .--------.  .----------.    ",
    ".-|________|--|__________|---.",
    "|  . . . . . . . . . . . . . |",
    "|                   .--------|",
    "|                   |  (o)   |",
    "|                   '--------|",
    "|  . . . . . . . . . . . . . |",
    "'----------------------------'"
  ]);
  // The column of funds: a "$" waiting under the wallet, the track, the arrowhead.
  const FLOW = art(["$", "·", "·", "v"], ["a", "m", "m", "m"]);
  // The # mark, 30 by 14: the brand mark (kit.js, MARK_INK and MARK_LIGHT) on the grid of its
  // characters at the size it had in 16 by 8 at the mono size, 134.4 px, so a column is a unit of
  // its 32 and a row two. Its bars and its strokes' segments each two whole rows, a blank row
  // between, the strokes leaning as the brand mark's do (0.331 across for each unit up), their ends
  // on the ramp " .:-=+*%#" by how much of the cell they cover. The middle stroke on the right is
  // the cell of light; LIGHT, its cells drawn "#", show hex as the funds arrive.
  const MARK = art([
    "           *###-    -###*     ",
    "          =###+    .####.     ",
    "                              ",
    "##############################",
    "##############################",
    "                              ",
    "       *###-    -###*         ",
    "      =###*    .####:         ",
    "                              ",
    "##############################",
    "##############################",
    "                              ",
    "   *###-    -###*             ",
    "  -###*    .%###:             "
  ], ["", "", "", "", "", "", "                aaaaa", "               aaaaaa", "", "", "", "", "", ""]);
  const LIGHT = [];
  MARK.forEach((row, r) => row.forEach((x, c) => { if (x.k === "a" && x.ch === "#") LIGHT.push([r, c]); }));

  // The Safe: a vault 28 by 5, its walls double, a dial, the word "Safe" and three signers ("o" over
  // "/|\"), the fourth place dotted over a door in the floor; under the door three rows for your
  // signer, its head the # in amber. `head`: the row of the signer's head, 6 under the door, 2 in
  // its place.
  const W = 28, PLACE = 19, SIGNERS = [4, 9, 14];
  const safeArt = (head) => {
    const rows = [
      "." + "=".repeat(W - 2) + ".",
      "||" + " ".repeat(W - 4) + "||",
      "||" + " ".repeat(W - 4) + "||",
      "||" + " ".repeat(W - 4) + "||",
      "'" + "=".repeat(W - 2) + "'",
      " ".repeat(W), " ".repeat(W), " ".repeat(W)
    ];
    const a = art(rows);
    put(a, 1, 4, "Safe");
    put(a, 1, 21, "(+)");
    for (const c of SIGNERS) { put(a, 2, c + 1, "o"); put(a, 3, c, "/|\\"); }
    put(a, 4, PLACE, "   ");
    if (head > 2) { put(a, 2, PLACE + 1, ".", "m"); put(a, 3, PLACE, ".", "m"); put(a, 3, PLACE + 2, ".", "m"); }
    if (head === 6) put(a, 5, PLACE + 1, "^", "m");
    put(a, head, PLACE, " ");
    put(a, head, PLACE + 1, "#", "a");
    put(a, head, PLACE + 2, " ");
    if (head < 7) put(a, head + 1, PLACE, "/|\\");
    return a;
  };

  // Each picture's frame at beat b of its loop: its parts' rows.
  const walletFrame = (b) => {
    const flow = copy(FLOW), mark = copy(MARK);
    for (let r = 0; r < RUN; r++) flow[r][0] = { ch: "·", k: "m" };
    if (b >= REST - 2) flow[0][0] = { ch: "$", k: "a" };
    let lit = -1;
    for (let k = 0; k < COINS; k++) {
      const row = b - k * GAP;
      if (row >= 0 && row < RUN) flow[row][0] = { ch: "$", k: "a" };
      if (row >= RUN) lit = k;
    }
    if (lit >= 0 && b < REST) for (const [r, c] of LIGHT) mark[r][c] = { ch: HEX[(c * 7 + r * 3 + lit * 5) % 16], k: "a" };
    return [WALLET, flow, mark];
  };
  const safeFrame = (b) => {
    const step = UP.filter((u) => b >= u).length;
    return [safeArt(b >= HOLD ? 6 : 6 - step)];
  };

  // A part's element: a <span> for each character, so the ones that change are touched alone.
  const part = (rows, cls) => {
    const el = document.createElement("div");
    el.className = "intro-pic__art" + (cls ? " " + cls : "");
    const cells = rows.map((row, r) => {
      if (r) el.appendChild(document.createTextNode("\n"));
      return row.map(() => el.appendChild(document.createElement("span")));
    });
    return { el, cells, shown: rows.map((row) => row.map(() => ({ ch: "", k: "" }))) };
  };
  const show = (p, rows) => rows.forEach((row, r) => row.forEach((x, c) => {
    const was = p.shown[r][c];
    if (was.ch === x.ch && was.k === x.k) return;
    const span = p.cells[r][c];
    span.textContent = x.ch;
    span.className = x.k === "a" ? "g-a" : x.k === "m" ? "g-m" : "";
    p.shown[r][c] = { ch: x.ch, k: x.k };
  }));
  const label = (text) => {
    const el = document.createElement("span");
    el.className = "intro-pic__label";
    el.textContent = text || "";
    return el;
  };

  WLV.register("V-43", (el) => {
    const safe = el.classList.contains("intro-pic--safe");
    const frame = safe ? safeFrame : walletFrame;
    const still = safe ? safeFrame(0) : walletFrame(LOOP - 1);
    const first = frame(0);
    el.textContent = "";
    let parts;
    if (safe) {
      parts = [part(first[0])];
      const beside = document.createElement("span");
      beside.className = "intro-pic__beside";
      beside.appendChild(label(el.dataset.signer));
      el.append(parts[0].el, beside);
    } else {
      parts = [part(first[0], "intro-pic__wallet"), part(first[1], "intro-pic__flow"), part(first[2], "intro-pic__mark")];
      el.append(label(el.dataset.from), parts[0].el, parts[1].el, label(el.dataset.to), parts[2].el);
    }
    const paint = (rows) => rows.forEach((r, i) => show(parts[i], r));
    paint(WLV.reduced() ? still : first);

    // Drawn on the beat: each frame sleeps until the next beat. With reduced motion, the still frame.
    WLV.loop(el, (t) => {
      if (WLV.reduced()) { paint(still); return false; }
      const b = Math.floor(t / BEAT);
      paint(frame(b % LOOP));
      return Math.max(0.02, (b + 1) * BEAT - t);
    }, { fps: 15, eager: true });
  }, { eager: true });
})();
