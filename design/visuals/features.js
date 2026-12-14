// V-41: the feature pictures (F-1, "pictures in characters"). Each feature of the extension gets a
// small picture drawn in DM Mono characters, the # mark's family, with its light in amber, above
// its name and its line. Each picture plays once, when it is all but whole on screen (90 %), STAGGER
// seconds after the one before it started: a front crosses it at the slant (18.3°), quick at first
// and slowing on the system's ease (--ease), and each character it reaches shows a hex digit lit
// amber for one beat, then settles back to its own glyph and colour. Then it stays still: hover,
// focus or a tap never play it again. With reduced motion the pictures never move. Decoration only:
// kit.js sets aria-hidden on each picture, and the feature's words carry the meaning.
//
// A plain script, no modules: load kit.js first. It adds its own few rules to the page once (a
// <style id="wlv-features">, values from tokens.css only), so a page needs no CSS of its own for it.
// Without JavaScript each picture shows as plain DM Mono text (base.css's <pre>) above its words.
//
// The markup: a list of features, .features, laid out by .columns (components.css): three across
// on a wide screen, two, then one under the other on a phone. A feature is a picture, its name (a
// heading one level under the section's) and one sentence. A picture is at most 14 characters wide
// and 6 rows tall, and sits at the foot of a box of that size, --space-3 above its name, so a short
// one has no gap under it and the names in a row line up; in one column the box is the picture's
// own height. .g-a marks its light (amber), .g-m a muted part. Its text starts on the line after
// <pre ...>, at the line's start, as a <pre> keeps every space.
//
//   <ul class="columns features">
//     <li class="feature">
//   <pre class="feature__pic" data-v="V-41" aria-hidden="true">
//   .---------.
//   |<span class="g-a">#</span>  ===== |
//   '---------'
//   </pre>
//       <h3>The feature’s name</h3>
//       <p>One sentence on what it does.</p>
//     </li>
//   </ul>
//
// The knobs, below: CROSS, the seconds the front takes to cross a picture; BEAT, the seconds a
// stirred character shows its hex; STAGGER, the seconds between two pictures' starts; LIMIT and
// WINDOW, at most LIMIT changes of one character within WINDOW seconds, so no character changes
// more than 3 times a second. A play lasts CROSS + BEAT, 0.84 s. Only the characters that change
// are touched.
(function () {
  "use strict";
  const WLV = window.WLV;
  if (!WLV || !WLV.register) return;

  const CROSS = 0.5, BEAT = 0.34, STAGGER = 0.25, LIMIT = 3, WINDOW = 1.05;
  const ADVANCE = 0.6; // DM Mono's advance, in em
  const HEX = "0123456789abcdef";

  // A feature: its picture above its name and its line. The picture's row is 6 rows of text tall
  // whatever the picture holds, so the names in a row line up, and the picture sits at its foot, so
  // every picture is --space-3 above its name. In one column, narrower than .columns' two 17rem
  // tracks and the 36 px gap between them (--space-8), nothing beside a picture needs lining up:
  // its row is its own height, so the features stay evenly apart.
  const CSS = `
.features {
  padding: 0;
  list-style: none;
  container-type: inline-size;
}
.feature {
  display: grid;
  grid-template-columns: minmax(0, 1fr);
  grid-template-rows: calc(var(--text-mono) * var(--leading-tight) * 6);
  gap: var(--space-3);
  min-width: 0;
}
@container (width < calc(34rem + 36px)) {
  .feature { grid-template-rows: none; }
}
.feature__pic {
  align-self: end;
  width: 14ch;
  max-height: calc(var(--text-mono) * var(--leading-tight) * 6);
  overflow: hidden;
  font-weight: var(--weight-medium);
  line-height: var(--leading-tight);
  color: var(--heading-color);
}
.feature__pic :is(.g-a, .g-s) { color: var(--state-amber); }
.feature__pic .g-m { color: var(--text-muted); }`;
  if (!document.getElementById("wlv-features")) {
    const style = document.createElement("style");
    style.id = "wlv-features";
    style.textContent = CSS;
    document.head.appendChild(style);
  }

  // Plays each picture once, when 90 % of it is on screen, STAGGER seconds after the one before it
  // started, so pictures that come into view together play one after another. A picture is watched
  // only until it plays.
  const players = new Map();
  let next = 0;
  const io = new IntersectionObserver((entries) => {
    for (const e of entries) {
      if (!e.isIntersecting) continue;
      io.unobserve(e.target);
      const t = performance.now() / 1000, at = Math.max(t, next);
      next = at + STAGGER;
      setTimeout(players.get(e.target), (at - t) * 1000);
      players.delete(e.target);
    }
  }, { threshold: 0.9 });

  // The picture's rows, each a list of { ch, cls }: a character of the <pre>'s text and the class of
  // the span around it ("" outside one).
  const read = (pre) => {
    const rows = [[]];
    const walk = (node, cls) => node.childNodes.forEach((n) => {
      if (n.nodeType === 3) {
        for (const ch of n.nodeValue) {
          if (ch === "\n") rows.push([]);
          else rows[rows.length - 1].push({ ch, cls });
        }
      } else if (n.nodeType === 1) walk(n, n.getAttribute("class") || cls);
    });
    walk(pre, "");
    while (rows.length && !rows[rows.length - 1].length) rows.pop();
    return rows;
  };

  // When the front reaches the share y of its way, as a share of CROSS: the inverse of --ease, the
  // system's one soft ease (a cubic-bezier in tokens.css). Linear if --ease isn't a cubic-bezier.
  const easeInverse = (el) => {
    const m = /cubic-bezier\(([^)]*)\)/.exec(WLV.css("--ease", el));
    const p = m ? m[1].split(",").map(Number) : [];
    if (p.length !== 4 || p.some(isNaN)) return (y) => y;
    const [x1, y1, x2, y2] = p;
    const at = (a, b, s) => 3 * a * s * (1 - s) * (1 - s) + 3 * b * s * s * (1 - s) + s * s * s;
    return (y) => {
      let lo = 0, hi = 1;
      for (let i = 0; i < 24; i++) {
        const s = (lo + hi) / 2;
        if (at(y1, y2, s) < y) lo = s; else hi = s;
      }
      return at(x1, x2, (lo + hi) / 2);
    };
  };

  WLV.register("V-41", (pre) => {
    const rows = read(pre);

    // A span for each character that isn't a space; the spaces stay text.
    const frag = document.createDocumentFragment(), cells = [];
    rows.forEach((row, r) => {
      if (r) frag.appendChild(document.createTextNode("\n"));
      let gap = "";
      row.forEach((still, c) => {
        if (still.ch === " ") { gap += " "; return; }
        if (gap) { frag.appendChild(document.createTextNode(gap)); gap = ""; }
        const el = document.createElement("span");
        el.textContent = still.ch;
        if (still.cls) el.className = still.cls;
        frag.appendChild(el);
        cells.push({ r, c, el, still, ch: still.ch, cls: still.cls, changed: [] });
      });
    });
    pre.textContent = "";
    pre.appendChild(frag);
    if (!cells.length) return;

    // Where the front reaches each character: a line at the slant, leaning right, crossing from left
    // to right, its pace the ease.
    const k = WLV.slantSlope(), lead = parseFloat(WLV.css("--leading-tight", pre)) || 1.2;
    const last = rows.length - 1, ease = easeInverse(pre);
    cells.forEach((cell) => { cell.u = cell.c * ADVANCE + (last - cell.r) * lead * k; });
    const lo = Math.min(...cells.map((x) => x.u)), hi = Math.max(...cells.map((x) => x.u));
    cells.forEach((cell) => { cell.at = hi > lo ? ease((cell.u - lo) / (hi - lo)) * CROSS : 0; });

    const now = () => performance.now() / 1000;
    // Shows ch in class cls, unless the character already changed LIMIT times within WINDOW seconds:
    // then it waits for a later frame. `force` puts it back at once (reduced motion switched on).
    const paint = (cell, ch, cls, t, force) => {
      if (ch === cell.ch && cls === cell.cls) return;
      const n = cell.changed.length;
      if (!force && n >= LIMIT && t - cell.changed[n - LIMIT] < WINDOW) return;
      cell.el.textContent = ch;
      cell.el.className = cls;
      cell.ch = ch;
      cell.cls = cls;
      cell.changed.push(t);
      if (cell.changed.length > LIMIT) cell.changed.shift();
    };

    let start = 0;
    const frame = () => {
      const t = now(), e = t - start, still = WLV.reduced();
      let busy = false;
      for (const cell of cells) {
        const stirred = !still && e >= cell.at && e < cell.at + BEAT;
        if (stirred) paint(cell, HEX[(cell.c * 7 + cell.r * 3) % 16], "g-s", t, false);
        else paint(cell, cell.still.ch, cell.still.cls, t, still);
        // one the front hasn't reached, one still stirred, or one whose settling had to wait
        if ((!still && e < cell.at) || cell.ch !== cell.still.ch || cell.cls !== cell.still.cls) busy = true;
      }
      if (busy) requestAnimationFrame(frame);
    };
    const play = () => {
      if (WLV.reduced()) return;
      start = now();
      requestAnimationFrame(frame);
    };
    players.set(pre, play);
    io.observe(pre);
  });
})();
