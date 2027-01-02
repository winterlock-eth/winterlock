// The canary page: it reads the dormant wallet canary's API and puts the numbers into the page.
// A plain script, no modules. The page's words are in index.html; this file fills the elements
// marked data-canary="name" with text, shows or hides those marked data-canary-show="flag", and
// builds the rows of the tables. Everything from the API goes in as text, never as markup.
//
// The API is a set of files written every five minutes by the watcher (status.json, events.json,
// data/<chain>-list-1.json). This page is one reader of them and keeps no numbers of its own: if
// the files cannot be read it shows none, and if they are old it says so.
(function () {
  "use strict";

  // Where the canary's files are. Fixed here: a page that took this from its own address could be
  // made to show someone else's numbers under our name.
  const API = "https://canary.winterlock.app";
  // The watcher writes status.json every five minutes. Older than this, it has probably stopped.
  const STALE_MINUTES = 30;
  const REFRESH_MS = 5 * 60 * 1000;
  const EXPLORER = { bitcoin: "https://mempool.space", ethereum: "https://eth.blockscout.com" };
  const SHAPE = {
    bitcoin: {
      name: "Bitcoin", unit: "BTC", places: 8,
      address: /^(?:[13][1-9A-HJ-NP-Za-km-z]{25,34}|bc1[02-9ac-hj-np-z]{11,71})$/, tx: /^[0-9a-f]{64}$/, txShown: 12,
    },
    ethereum: { name: "Ethereum", unit: "ETH", places: 18, address: /^0x[0-9a-f]{40}$/, tx: /^0x[0-9a-f]{64}$/, txShown: 14 },
  };

  const whole = new Intl.NumberFormat("en-US", { maximumFractionDigits: 0 });
  const twoPlaces = new Intl.NumberFormat("en-US", { maximumFractionDigits: 2 });
  const fourPlaces = new Intl.NumberFormat("en-US", { maximumFractionDigits: 4 });
  const onePlace = new Intl.NumberFormat("en-US", { minimumFractionDigits: 1, maximumFractionDigits: 1 });

  // An exact decimal from the API ("289650.93047745") as a whole number of the smallest unit.
  function units(text, places) {
    if (typeof text !== "string" || !/^\d+(\.\d+)?$/.test(text)) throw new Error("not an amount: " + text);
    const [int, part = ""] = text.split(".");
    if (part.length > places) throw new Error("too many places: " + text);
    return BigInt(int) * 10n ** BigInt(places) + BigInt(part.padEnd(places, "0") || "0");
  }

  // Amounts for people: whole coins from 100 up, a few places below, every place under one bitcoin.
  function btcShort(sat) {
    if (sat < 100000000n) {
      const digits = sat.toString().padStart(9, "0");
      const part = digits.slice(-8).replace(/0+$/, "");
      return digits.slice(0, -8) + (part ? "." + part : "");
    }
    const v = Number(sat) / 1e8;
    return v >= 100 ? whole.format(v) : twoPlaces.format(v);
  }

  function ethShort(wei) {
    const v = Number(wei) / 1e18;
    return v >= 100 ? whole.format(v) : fourPlaces.format(v);
  }

  function short(network, text) {
    return (network === "bitcoin" ? btcShort : ethShort)(units(text, SHAPE[network].places));
  }

  function usdWords(v) {
    if (typeof v !== "number" || !(v >= 0)) throw new Error("not a dollar figure");
    return v >= 1e9 ? "$" + onePlace.format(v / 1e9) + " billion" : "$" + whole.format(v / 1e6) + " million";
  }

  function count(n) {
    if (typeof n !== "number" || !Number.isFinite(n)) throw new Error("not a number: " + n);
    return whole.format(n);
  }

  function plural(n, word) {
    return count(n) + " " + word + (n === 1 ? "" : "s");
  }

  // "2026-12-31T16:37:34Z" as "2026-12-31 16:37". Every time on the page is UTC.
  function minute(iso) {
    if (typeof iso !== "string" || !/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$/.test(iso)) throw new Error("not a time: " + iso);
    return iso.slice(0, 16).replace("T", " ");
  }

  function ageWords(minutes) {
    if (minutes < 120) return plural(Math.max(minutes, 0), "minute");
    if (minutes < 48 * 60) return plural(Math.floor(minutes / 60), "hour");
    return plural(Math.floor(minutes / 1440), "day");
  }

  // A link to a public explorer, only for a value of the expected form. Otherwise no link.
  function explorer(network, kind, value) {
    const shape = SHAPE[network];
    if (!shape || typeof value !== "string" || !shape[kind === "tx" ? "tx" : "address"].test(value)) return null;
    return EXPLORER[network] + (kind === "tx" ? "/tx/" : "/address/") + value;
  }

  // The newest moves, one row for each transaction. A move that was withdrawn is left out.
  function recent(events, most = 15) {
    const withdrawn = new Set(events.corrections.map((c) => c.network + " " + c.address + " " + c.transaction));
    const by = new Map();
    for (const e of events.events) { // newest first
      if (!SHAPE[e.network] || withdrawn.has(e.network + " " + e.address + " " + e.transaction)) continue;
      const key = e.network + " " + e.transaction;
      if (!by.has(key)) by.set(key, []);
      by.get(key).push(e);
    }
    return [...by.values()].slice(0, most).map((es) => {
      const shape = SHAPE[es[0].network];
      const field = es[0].network === "bitcoin" ? "moved_btc" : "moved_eth";
      const sum = es.reduce((a, e) => a + units(e[field], shape.places), 0n);
      const tx = String(es[0].transaction);
      return {
        time: minute(es[0].time), chain: shape.name, wallets: count(es.length),
        amount: (es[0].network === "bitcoin" ? btcShort : ethShort)(sum) + " " + shape.unit,
        tx: tx.slice(0, shape.txShown) + "…", href: explorer(es[0].network, "tx", tx),
      };
    });
  }

  // What the last column of a list says about each wallet that is no longer on it.
  function nowColumn(network, off) {
    const out = new Map();
    for (const o of off) {
      out.set(o.address, o.reason === "moved"
        ? { text: "moved " + minute(o.time).slice(0, 10), href: explorer(network, "tx", o.transaction) }
        : { text: "taken off the list", href: null });
    }
    return out;
  }

  // The rows of one list: the list file as it was fixed, and from the status who has left it since.
  function listRows(network, listing, off) {
    const now = nowColumn(network, off);
    return listing.wallets.map((w) => {
      const address = String(w.address);
      const bitcoin = network === "bitcoin";
      return {
        rank: count(w.rank), address,
        shown: address.length <= 44 ? address : address.slice(0, 22) + "…" + address.slice(-12),
        href: explorer(network, "address", address),
        amount: short(network, bitcoin ? w.balance_btc : w.balance_eth),
        last: bitcoin ? (w.never_spent ? "never" : w.last_spend || "over 3 years ago") : String(w.last_transaction),
        key: w.key_public_since || (bitcoin && address.startsWith("bc1p") ? "since first receipt" : ""),
        now: now.get(address) || { text: "on the list", href: null },
      };
    });
  }

  function chain(network, part) {
    const l = part.list;
    const bitcoin = network === "bitcoin";
    const amount = (text) => short(network, text);
    const f = {
      health: part.healthy ? "up to date" : "not up to date",
      read_block: count(part.read_up_to_block), read_time: minute(part.read_up_to_time) + " UTC",
      on_list: count(part.on_list_now), moved: count(part.moved_since_list),
      moved_amount: amount(bitcoin ? part.moved_btc_since_list : part.moved_eth_since_list) + " " + SHAPE[network].unit,
      top: count(l.rule.largest), list_block: count(l.fixed_at_block), list_date: minute(l.fixed_at).slice(0, 10),
      fixed: count(l.wallets_when_fixed), total: amount(bitcoin ? l.btc_when_fixed : l.eth_when_fixed),
      largest: amount(bitcoin ? l.largest_btc : l.largest_eth), smallest: amount(bitcoin ? l.smallest_btc : l.smallest_eth),
    };
    if (bitcoin) {
      f.blocks_read = count(part.blocks_read_since_list);
      f.removed = count(l.removed_because_not_dormant);
      f.checked_from = l.earlier_spends_checked_from_block === null ? "none yet" : count(l.earlier_spends_checked_from_block);
    } else {
      f.readings = plural(part.readings_since_list, "time");
    }
    return f;
  }

  // Everything the page shows, from the two files and the clock. It throws on data it cannot read:
  // the page then shows no numbers.
  function view(status, events, nowMs) {
    if (!status || status.version !== 1 || !events || events.version !== 1) throw new Error("unknown version");
    const b = status.bitcoin;
    const e = status.ethereum;
    const w = status.watched;
    const holds = short("bitcoin", w.bitcoin.btc) + " BTC and " + short("ethereum", w.ethereum.eth) + " ETH";
    const priced = typeof w.usd === "number" && !!w.prices;
    const fields = {
      "figure.number": priced ? usdWords(w.usd) : count(w.wallets),
      "figure.claim": priced
        ? "is being watched: " + holds + " in " + count(w.wallets) + " wallets."
        : "wallets are being watched: " + holds + ". No current price in dollars is at hand.",
      "figure.prices": priced
        ? "Prices of " + minute(w.prices.time) + " UTC: one bitcoin $" + count(Math.round(w.prices.btc_usd)) +
          ", one ether $" + count(Math.round(w.prices.eth_usd)) + "."
        : "",
      state: status.state === "collecting baseline"
        ? "Collecting baseline: " + count(status.baseline.complete_days) + " of " + count(status.baseline.of) + " complete days"
        : "Running",
      generated: minute(status.generated) + " UTC",
      years: count(b.list.rule.no_spend_for_at_least_years),
    };
    for (const [name, part] of [["bitcoin", b], ["ethereum", e]]) {
      for (const [k, v] of Object.entries(chain(name, part))) fields[name + "." + k] = v;
    }
    const age = Math.floor((nowMs - Date.parse(status.generated)) / 60000);
    const stale = !(age < STALE_MINUTES); // also when the time cannot be read
    fields.age = ageWords(age);
    const moves = recent(events);
    return {
      fields, moves,
      off: { bitcoin: b.off_list, ethereum: e.off_list },
      flags: {
        loading: false, failed: false, ready: true, stale, priced,
        bitcoin_ok: b.healthy === true, bitcoin_bad: b.healthy !== true,
        ethereum_ok: e.healthy === true, ethereum_bad: e.healthy !== true,
        behind: b.healthy !== true || e.healthy !== true,
        moves: moves.length > 0, no_moves: moves.length === 0,
      },
    };
  }

  if (typeof module === "object" && module.exports) {
    module.exports = { API, STALE_MINUTES, units, btcShort, ethShort, usdWords, minute, ageWords, explorer, recent, listRows, view };
  }
  if (typeof document === "undefined") return;

  // ------------------------------------------------------------------------------------------ the page

  let data = null; // the last two files that could be read
  const lists = {}; // list files that were opened, by chain

  function cell(row, text, numeric) {
    const td = document.createElement("td");
    if (numeric) td.className = "canary-n";
    td.textContent = text;
    row.append(td);
    return td;
  }

  function link(parent, text, href, mono) {
    const el = document.createElement(href ? "a" : "span");
    if (href) {
      el.href = href;
      el.rel = "noopener noreferrer";
    }
    if (mono) el.className = "mono";
    el.textContent = text;
    parent.append(el);
    return el;
  }

  function show(flags) {
    for (const el of document.querySelectorAll("[data-canary-show]")) el.hidden = !flags[el.dataset.canaryShow];
  }

  function drawList(network) {
    const body = document.querySelector('[data-canary-rows="' + network + '"]');
    if (!body || !lists[network] || !data) return;
    const rows = listRows(network, lists[network], data.off[network]);
    body.replaceChildren(...rows.map((r) => {
      const tr = document.createElement("tr");
      cell(tr, r.rank, true);
      link(cell(tr, ""), r.shown, r.href, true).title = r.address;
      cell(tr, r.amount, true);
      cell(tr, r.last);
      cell(tr, r.key);
      link(cell(tr, ""), r.now.text, r.now.href);
      return tr;
    }));
  }

  function draw() {
    if (!data) return;
    for (const el of document.querySelectorAll("[data-canary]")) {
      const text = data.fields[el.dataset.canary];
      if (text !== undefined) el.textContent = text;
    }
    const body = document.querySelector("[data-canary-moves]");
    if (body) {
      body.replaceChildren(...data.moves.map((m) => {
        const tr = document.createElement("tr");
        cell(tr, m.time);
        cell(tr, m.chain);
        cell(tr, m.wallets, true);
        cell(tr, m.amount, true);
        link(cell(tr, ""), m.tx, m.href, true);
        return tr;
      }));
    }
    show(data.flags);
    for (const network of Object.keys(lists)) drawList(network);
  }

  async function read(path) {
    const stop = new AbortController();
    const timer = setTimeout(() => stop.abort(), 20000);
    try {
      const r = await fetch(API + "/" + path, { cache: "no-store", credentials: "omit", referrerPolicy: "no-referrer", signal: stop.signal });
      if (!r.ok) throw new Error(path + ": " + r.status);
      return await r.json();
    } finally {
      clearTimeout(timer);
    }
  }

  let last = 0;
  async function load() {
    last = Date.now();
    try {
      const [status, events] = await Promise.all([read("status.json"), read("events.json")]);
      const next = view(status, events, Date.now());
      data = { status, events, ...next };
      draw();
    } catch (error) {
      // Numbers already on the page stay, and the clock marks them as old in time. With none, say so.
      if (!data) show({ failed: true });
    }
  }

  // The clock alone can make the data old, with no new file: look again every minute.
  function tick() {
    if (!data) return;
    Object.assign(data, view(data.status, data.events, Date.now()));
    draw();
  }

  for (const details of document.querySelectorAll("[data-canary-list]")) {
    const network = details.dataset.canaryList;
    const note = details.querySelector("[data-canary-list-note]");
    details.addEventListener("toggle", async () => {
      if (!details.open || lists[network] || details.dataset.loading) return;
      details.dataset.loading = "1";
      if (note) note.textContent = "Loading the list…";
      try {
        const listing = await read("data/" + network + "-list-1.json");
        if (!listing || listing.version !== 1 || listing.network !== network || !Array.isArray(listing.wallets)) throw new Error("unknown list");
        lists[network] = listing;
        drawList(network);
        if (note) note.hidden = true;
      } catch (error) {
        if (note) note.textContent = "The list could not be loaded. Close and open this section to try again.";
      } finally {
        delete details.dataset.loading;
      }
    });
  }

  load();
  setInterval(load, REFRESH_MS);
  setInterval(tick, 60 * 1000);
  document.addEventListener("visibilitychange", () => {
    if (document.visibilityState === "visible" && Date.now() - last > REFRESH_MS) load();
  });
})();
