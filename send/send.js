// The sending page: a transaction that a Winterlock wallet signed goes out from an ordinary account
// of the person's own, through another wallet in this browser, in place of a relayer. The page
// takes a call (a network, a target, data; never a value) from the link's fragment, which a browser
// sends to no server, or pasted as text. It sends only what it can read: a Safe's execTransaction,
// a management call of a Winterlock signer contract, or a batch of those. It shows what it read
// before anything is sent, checks through the chosen wallet that the target is what it should be,
// and asks the network whether the call would succeed. It stores nothing and loads nothing from
// another server. A classic script: the pure part is exported for the tests (send.test.mjs).
(function () {
  "use strict";

  const NETWORKS = { 1: "Ethereum", 8453: "Base", 42161: "Arbitrum One", 11155111: "Sepolia", 84532: "Base Sepolia", 421614: "Arbitrum Sepolia" };
  /** The most data one call carries here: an Ethereum node takes no larger transaction. */
  const MAX_DATA_BYTES = 131072;
  /** The runtime code of the proxies that Safe's own factories make, each with its release
   * (exposure/src/lib/known.ts pins their hashes; app/test/send-page.test.ts holds these against
   * them). A Safe keeps its proxy when it moves to a later release. */
  const SAFE_PROXIES = {
    "0x608060405273ffffffffffffffffffffffffffffffffffffffff600054167fa619486e0000000000000000000000000000000000000000000000000000000060003514156050578060005260206000f35b3660008037600080366000845af43d6000803e60008114156070573d6000fd5b3d6000f3fea2646970667358221220d1429297349653a4918076d650332de1a1068c5f3e07c5c82360c277770b955264736f6c63430007060033": "1.3.0",
    "0x608060405273ffffffffffffffffffffffffffffffffffffffff600054167fa619486e0000000000000000000000000000000000000000000000000000000060003514156050578060005260206000f35b3660008037600080366000845af43d6000803e60008114156070573d6000fd5b3d6000f3fea264697066735822122003d1488ee65e08fa41e58e888a9865554c535f2c77126a82cb4c0f917f31441364736f6c63430007060033": "1.4.1",
    "0x608060405260005463a619486e60003560e01c14156024578060601b606c5260206060f35b3660008037600080366000845af43d6000803e806040573d6000fd5b3d6000f3fea2646970667358221220e61834ebd2d8cd909d362bf67c47ef58fd665df38e6dd036ce65611101d072e964736f6c63430007060033": "1.5.0",
  };
  /** The Safe code such a proxy may point to: Safe's own releases 1.3.0 (both deployments), 1.4.1
   * and 1.5.0, each with and without the events for an L2, at their addresses on every network. */
  const SAFE_SINGLETONS = {
    "0xd9db270c1b5e3bd161e8c8503c55ceabee709552": "1.3.0",
    "0x69f4d1788e39c87893c980c06edf4b7f686e2938": "1.3.0",
    "0x3e5c63644e683549055b9be8653de26e0b4cd36e": "1.3.0",
    "0xfb1bffc9d739b8d520daf37df666da4c687191ea": "1.3.0",
    "0x41675c099f32341bf84bfc5382af534df5c7461a": "1.4.1",
    "0x29fcb43b46531bca003ddc8fcb67ffe91900c762": "1.4.1",
    "0xff51a5898e281db6dfc7855790607438df2ca44b": "1.5.0",
    "0xedd160febbd92e350d4d398fb636302fccd67c7e": "1.5.0",
  };
  /** The Safes the page knows, for its refusals. */
  const SAFES_KNOWN = "It sends only to a Safe made by one of Safe’s own factories, of version 1.3.0, 1.4.1 or 1.5.0.";
  /** A signer contract's code: the minimal proxy to the pinned owner contract, then its first key
   * (contracts/flat-owner.json, member.runtimePrefix). */
  const SIGNER_PREFIX = "0x363d3d373d3d3d363d7347d22e63549745e367be0cd71a9b5951b85198a35af43d82803e903d91602b57fd5bf3";
  /** Safe's MultiSendCallOnly v1.4.1, at the same address on every network it is on. */
  const BATCHER = "0x9641d764fc13c8b624c04430c7356c1c7c8102e2";
  const ZERO = "0x0000000000000000000000000000000000000000";
  const SELECTORS = {
    exec: "0x6a761202", // execTransaction(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,bytes)
    batch: "0x8d80ff0a", // multiSend(bytes)
    edit: "0xf61a85ee", // edit(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),(uint64,bytes),bytes,uint128)
    retireGroup: "0x5fb551ea", // retireGroup(uint128,uint64,(uint64,bytes),uint128)
    // a Safe's own settings, and a token's transfer, inside a Safe transaction
    swapOwner: "0xe318b52b",
    addOwner: "0x0d582f13",
    removeOwner: "0xf8dc5dd9",
    changeThreshold: "0x694e80c3",
    transfer: "0xa9059cbb",
  };

  /** A refusal in plain words: the page shows its message. */
  class Refused extends Error {}
  const refuse = (message) => {
    throw new Refused(message);
  };

  const isHex = (s) => typeof s === "string" && /^0x([0-9a-fA-F]{2})*$/.test(s);
  const isAddress = (s) => typeof s === "string" && /^0x[0-9a-fA-F]{40}$/.test(s);
  const bytesOf = (hex) => (hex.length - 2) / 2;

  /** The chain id of `v`: a whole number, as a number or as decimal or 0x text. */
  function chainOf(v) {
    const n = typeof v === "number" ? v : typeof v === "string" && /^(0x[0-9a-fA-F]+|\d+)$/.test(v.trim()) ? Number(v.trim()) : NaN;
    if (!Number.isSafeInteger(n) || n <= 0) refuse("The network’s number (chain id) is missing or can’t be read.");
    return n;
  }

  /** Checked: a call with its network, an address and even hex data of a size a node takes. Never a value. */
  function checked(chain, to, data, value) {
    if (value !== undefined && value !== null && !/^(0x0*|0+)$/.test(String(value).trim())) refuse("This transaction carries ETH from the sending account. This page sends none.");
    if (!isAddress(to)) refuse("The target address can’t be read.");
    if (!isHex(data) || bytesOf(data) < 4) refuse("The data can’t be read: it must be hex, starting with 0x.");
    if (bytesOf(data) > MAX_DATA_BYTES) refuse("The data is larger than a network takes in one transaction.");
    return { chain: chainOf(chain), to: to.toLowerCase(), data: data.toLowerCase() };
  }

  /** The call in `text`: the link's fragment (c, to, data), a link with it, or the text a wallet or
   * tool gives: {"chainId", "to", "value", "data"}. */
  function parseInput(text) {
    const t = String(text ?? "").trim();
    if (!t) refuse("Nothing to read yet.");
    if (t.startsWith("{")) {
      let o;
      try {
        o = JSON.parse(t);
      } catch {
        refuse("This text starts like a transaction, but it is cut off or changed.");
      }
      if (!o || typeof o !== "object" || Array.isArray(o)) refuse("This text is no transaction.");
      return checked(o.chainId ?? o.chain, o.to, o.data, o.value);
    }
    // name=value parts after the "#": each name once, the values plain hex and digits
    const at = t.indexOf("#");
    const q = new Map();
    for (const part of (at >= 0 ? t.slice(at + 1) : t).split("&")) {
      const eq = part.indexOf("=");
      if (eq <= 0) continue;
      if (q.has(part.slice(0, eq))) refuse("This link names a part twice. This page doesn’t send it.");
      q.set(part.slice(0, eq), part.slice(eq + 1));
    }
    if (!q.has("to") || !q.has("data")) refuse("This text is no transaction. Paste what your wallet copied with “Copy all as text”.");
    return checked(q.get("c"), q.get("to"), q.get("data"), q.get("value"));
  }

  // ABI words: the call's arguments as hex without 0x, 64 digits to a word.
  const word = (body, i) => body.slice(i * 64, i * 64 + 64);
  const enough = (body, words) => body.length >= words * 64 || refuse("The data is cut off.");
  const num = (w) => BigInt("0x" + w);
  function addr(w) {
    if (!/^0{24}/.test(w)) refuse("The data is written in an unusual way. This page doesn’t send it.");
    return "0x" + w.slice(24);
  }
  /** The bytes at offset `off` (in bytes, from the start of `body`): a length word, then the bytes. */
  function bytesAt(body, off) {
    if (off % 32n !== 0n || off * 2n + 64n > BigInt(body.length)) refuse("The data is cut off.");
    const start = Number(off) * 2;
    const len = num(body.slice(start, start + 64));
    if (len > BigInt(MAX_DATA_BYTES) || start + 64 + Number(len) * 2 > body.length) refuse("The data is cut off.");
    return body.slice(start + 64, start + 64 + Number(len) * 2);
  }
  const pad32 = (hex) => hex + "0".repeat((64 - (hex.length % 64)) % 64);
  const w256 = (n) => n.toString(16).padStart(64, "0");
  const lenWord = (hex) => w256(BigInt(hex.length / 2));

  /** Wei as ETH, exact: "0.0001", "12". */
  function eth(wei) {
    const s = wei.toString().padStart(19, "0");
    const frac = s.slice(-18).replace(/0+$/, "");
    return s.slice(0, -18) + (frac ? "." + frac : "");
  }

  /** The calls packed in a multiSend's bytes (hex without 0x): for each its operation (1 byte), to
   * (20), value (32), the data's length (32) and the data. */
  function unpack(packed) {
    const parts = [];
    for (let at = 0; at < packed.length; ) {
      if (at + 170 > packed.length) refuse("The data is cut off.");
      const len = num(packed.slice(at + 106, at + 170));
      if (len > BigInt(MAX_DATA_BYTES) || at + 170 + Number(len) * 2 > packed.length) refuse("The data is cut off.");
      parts.push({ operation: Number(num(packed.slice(at, at + 2))), to: "0x" + packed.slice(at + 2, at + 42), value: num(packed.slice(at + 42, at + 106)), data: packed.slice(at + 170, at + 170 + Number(len) * 2) });
      at += 170 + Number(len) * 2;
    }
    if (!parts.length) refuse("This batch is empty.");
    return parts;
  }

  /** The packed calls of a multiSend(bytes) call's arguments (hex without 0x), written in the one
   * usual way. */
  function batchOf(body) {
    enough(body, 2);
    if (num(word(body, 0)) !== 32n) refuse("The data is written in an unusual way. This page doesn’t send it.");
    const packed = bytesAt(body, 32n);
    if (word(body, 0) + lenWord(packed) + pad32(packed) !== body) refuse("The data is written in an unusual way. This page doesn’t send it.");
    return unpack(packed);
  }

  /** What a Safe transaction's inner call does, in one or two plain lines. `safe`: the Safe itself. */
  function innerLines(safe, inner) {
    const { to, value, data, operation } = inner;
    const sel = "0x" + data.slice(0, 8);
    const body = data.slice(8);
    const lines = [];
    // a Safe's own way to make several calls in one transaction: each call in words
    if (operation === 1 && to === BATCHER && sel === SELECTORS.batch && value === 0n) {
      const parts = batchOf(body);
      if (parts.some((p) => p.operation !== 0)) refuse("This batch has a part that runs another contract’s code as the Safe itself. This page doesn’t send it.");
      return parts.flatMap((p, i) => innerLines(safe, p).map((l) => ({ ...l, text: `Call ${i + 1} of ${parts.length}: ${l.text}` })));
    }
    if (operation === 1) lines.push({ warn: true, text: "It runs another contract’s code as the Safe itself (a delegate call). That code can do anything the Safe can." });
    if (to === safe && data === "" && value === 0n) return [...lines, { text: "A cancellation: it uses up the Safe’s next transaction number and does nothing else." }];
    if (to === safe) {
      const own = (n) => body.length === n * 64;
      if (sel === SELECTORS.swapOwner && own(3)) return [...lines, { warn: true, text: `It changes who controls the Safe: the owner ${addr(word(body, 1))} leaves, and ${addr(word(body, 2))} becomes an owner.` }];
      if (sel === SELECTORS.addOwner && own(2)) return [...lines, { warn: true, text: `It changes who controls the Safe: ${addr(word(body, 0))} becomes an owner, and ${num(word(body, 1))} of the owners must sign from then on.` }];
      if (sel === SELECTORS.removeOwner && own(3)) return [...lines, { warn: true, text: `It changes who controls the Safe: the owner ${addr(word(body, 1))} leaves, and ${num(word(body, 2))} of the owners must sign from then on.` }];
      if (sel === SELECTORS.changeThreshold && own(1)) return [...lines, { warn: true, text: `It changes how many owners must sign for the Safe: ${num(word(body, 0))} from then on.` }];
      return [...lines, { warn: true, text: `It calls the Safe itself, which can change who controls it. This page can’t read the call (${sel}).` }];
    }
    if (data === "") return [...lines, { text: `The Safe pays ${eth(value)} ETH to ${to}.` }];
    if (sel === SELECTORS.transfer && body.length === 128 && value === 0n)
      return [...lines, { text: `The Safe sends tokens of the contract ${to} to ${addr(word(body, 0))}: ${num(word(body, 1))} of the token’s smallest unit.` }];
    return [...lines, { text: `The Safe calls the contract ${to} with ${data.length / 2} bytes of data (${sel})${value ? `, and sends ${eth(value)} ETH with the call` : ""}.` }];
  }

  /** A Safe's execTransaction, read and written again: only a call that reads back to the same
   * bytes is shown, so what the page shows is what the Safe will read. */
  function readExec(call) {
    const body = call.data.slice(10);
    enough(body, 10);
    const inner = { to: addr(word(body, 0)), value: num(word(body, 1)), data: bytesAt(body, num(word(body, 2))), operation: Number(num(word(body, 3))) };
    const gas = { safeTxGas: num(word(body, 4)), baseGas: num(word(body, 5)), gasPrice: num(word(body, 6)), gasToken: addr(word(body, 7)), receiver: addr(word(body, 8)) };
    const signatures = bytesAt(body, num(word(body, 9)));
    if (inner.operation > 1) refuse("The data is written in an unusual way. This page doesn’t send it.");
    const dataAt = 320n;
    const sigAt = dataAt + 32n + BigInt(pad32(inner.data).length / 2);
    const again = word(body, 0) + word(body, 1) + w256(dataAt) + word(body, 3) + word(body, 4) + word(body, 5) + word(body, 6) + word(body, 7) + word(body, 8) + w256(sigAt) +
      lenWord(inner.data) + pad32(inner.data) + lenWord(signatures) + pad32(signatures);
    if (again !== body) refuse("The data is written in an unusual way. This page doesn’t send it.");
    if (!signatures) refuse("This transaction has no signature. Nobody can send it yet.");
    const most = (gas.safeTxGas + gas.baseGas) * gas.gasPrice;
    const fee = most === 0n ? null
      : gas.gasToken !== ZERO ? { text: `The Safe pays a fee in the token ${gas.gasToken}: up to ${most} of its smallest unit, to ${gas.receiver === ZERO ? "the account that sends it" : gas.receiver}.` }
      : { text: `The Safe pays a fee of up to ${eth(most)} ETH to ${gas.receiver === ZERO ? "the account that sends it" : gas.receiver}, as it was signed, whoever sends it.` };
    return { kind: "safe", target: call.to, targets: [{ address: call.to, is: "safe" }], lines: innerLines(call.to, inner), fee, deadline: null };
  }

  /** The deadline of the signed part at `off`: its first word, in seconds. */
  function deadlineAt(body, off) {
    if (off % 32n !== 0n || off * 2n + 128n > BigInt(body.length)) refuse("The data is cut off.");
    const d = num(body.slice(Number(off) * 2, Number(off) * 2 + 64));
    if (d >= 1n << 64n) refuse("The data is written in an unusual way. This page doesn’t send it.");
    return Number(d);
  }

  /** A row of a signer contract, in words: its group and its place there. */
  const rowWords = (n) => `row ${n & ((1n << 64n) - 1n)} of group ${n >> 64n}`;

  /** A management call of a signer contract: which function, on which rows, and until when the
   * signature in it counts. */
  function readSigner(call) {
    const sel = call.data.slice(0, 10);
    const body = call.data.slice(10);
    let text;
    let deadlines;
    if (sel === SELECTORS.edit) {
      enough(body, 11);
      // an all-zero key removes the row (FlatOwner.edit)
      const target = num(word(body, 1));
      const scope = addr(word(body, 4));
      text = /^0+$/.test(word(body, 2))
        ? `It removes the key in ${rowWords(target)} of this signer contract.`
        : `It puts a key in ${rowWords(target)} of this signer contract${scope === ZERO ? "" : `, for the Safe ${scope}`}.`;
      deadlines = [deadlineAt(body, num(word(body, 8)))];
    } else if (sel === SELECTORS.retireGroup) {
      enough(body, 4);
      text = `It ends every key in group ${num(word(body, 1))} of this signer contract.`;
      deadlines = [deadlineAt(body, num(word(body, 2)))];
    } else return null;
    return { kind: "signer", target: call.to, targets: [{ address: call.to, is: "signer" }], lines: [{ text }], fee: null, deadline: Math.min(...deadlines) };
  }

  /** A batch through Safe's MultiSendCallOnly: each part a call with no value to a signer contract. */
  function readBatch(call) {
    const parts = batchOf(call.data.slice(10)).map((p) => {
      if (p.operation !== 0 || p.value !== 0n) refuse("This batch has a part this page doesn’t send: it moves ETH or runs another contract’s code.");
      const part = p.data.length >= 8 ? readSigner({ to: p.to, data: "0x" + p.data }) : null;
      if (!part) refuse("This batch has a part this page doesn’t send. It sends only management calls of a Winterlock signer contract in a batch.");
      return part;
    });
    const targets = [{ address: call.to, is: "batcher" }];
    for (const p of parts) if (!targets.some((t) => t.address === p.target)) targets.push({ address: p.target, is: "signer" });
    const many = new Set(parts.map((p) => p.target)).size > 1;
    return {
      kind: "batch", target: call.to, targets,
      lines: parts.map((p) => ({ ...p.lines[0], text: many ? `${p.lines[0].text.replace(/\.$/, "")} (${p.target}).` : p.lines[0].text })),
      fee: null, deadline: Math.min(...parts.map((p) => p.deadline)),
    };
  }

  /** What `call` is and does, or a refusal: the page sends nothing it can't read. */
  function describe(call) {
    const sel = call.data.slice(0, 10);
    if (sel === SELECTORS.exec) return readExec(call);
    if (sel === SELECTORS.batch) {
      if (call.to !== BATCHER) refuse("This page sends a batch only through Safe’s own batch contract.");
      return readBatch(call);
    }
    const signer = readSigner(call);
    if (signer) return signer;
    refuse("This page doesn’t send this kind of transaction. It sends a Safe’s signed transaction, or a management call of a Winterlock signer contract.");
  }

  /** Whether the contract at a target is what the call needs there. `code`: its code; `slot0`: a
   * Safe proxy's first storage word. Returns what it is, in words, or refuses. */
  function checkTarget(target, code, slot0) {
    const c = String(code ?? "0x").toLowerCase();
    if (target.is === "safe") {
      if (c === "0x") refuse(`There is no contract at ${target.address} on this network. A Safe that isn’t made yet can’t run a transaction.`);
      // Safe's own proxy in front of Safe's own code: the version is that of the code it runs
      const version = Object.hasOwn(SAFE_PROXIES, c) && typeof slot0 === "string" && /^0x[0-9a-fA-F]{64}$/.test(slot0) && Object.hasOwn(SAFE_SINGLETONS, addrOfWord(slot0)) ? SAFE_SINGLETONS[addrOfWord(slot0)] : undefined;
      if (!version) refuse(`${target.address} is not a Safe this page knows. ${SAFES_KNOWN}`);
      return `${target.address} is a Safe, version ${version}.`;
    }
    if (target.is === "signer") {
      const key = c.startsWith(SIGNER_PREFIX) ? c.slice(SIGNER_PREFIX.length) : "";
      if (key.length !== 64 || /^0+$/.test(key)) refuse(`${target.address} is not a Winterlock signer contract of the version this page knows.`);
      return `${target.address} is a Winterlock signer contract.`;
    }
    if (target.address !== BATCHER || c === "0x") refuse("Safe’s batch contract is not on this network.");
    return "The batch goes through Safe’s own batch contract.";
  }
  const addrOfWord = (w) => (/^0x0{24}/.test(w) ? "0x" + w.slice(26).toLowerCase() : "");

  /** Whether the account that sends is an ordinary one, by its code: a contract account wraps the
   * call in one of its own, and a Winterlock wallet then doesn't find its transaction. An account
   * that only points to code (EIP-7702) still sends the call itself. */
  function checkSender(code) {
    const c = String(code ?? "0x").toLowerCase();
    if (c !== "0x" && !/^0xef0100[0-9a-f]{40}$/.test(c)) refuse("This account is a contract account. Send from an ordinary account: your Winterlock wallet finds its transaction only then.");
  }

  /** A moment as the person's own clock shows it, and how far off it is: "14:05, in 12 minutes". */
  function untilWords(deadline, nowMs) {
    const left = deadline - Math.floor(nowMs / 1000);
    const at = new Date(deadline * 1000).toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" });
    if (left <= 0) return { over: true, text: `It was valid until ${at}. That time is over: sign it again in your wallet.` };
    const minutes = Math.floor(left / 60);
    return { over: false, text: `Valid until ${at}: ${minutes >= 2 ? `${minutes} minutes` : left >= 60 ? "1 minute" : `${left} seconds`} left.` };
  }

  /** What a wallet's refusal says, in plain words. */
  function walletError(e) {
    const code = e && typeof e === "object" ? e.code : undefined;
    if (code === 4001) return "You declined in your wallet. Nothing was sent.";
    if (code === 4902) return "Your wallet doesn’t know this network yet. Add the network in your wallet, then try again.";
    if (code === -32002) return "Your wallet is waiting for you: open it and answer its request.";
    const m = e && typeof e === "object" && typeof e.message === "string" ? e.message.split("\n")[0].slice(0, 300) : "";
    return m ? `Your wallet answered: ${m}` : "Your wallet gave no answer.";
  }

  const networkName = (chain) => NETWORKS[chain] ?? `the network with chain id ${chain}`;

  const api = { parseInput, describe, checkTarget, checkSender, untilWords, walletError, networkName, eth, Refused, SELECTORS, SAFE_PROXIES, SAFE_SINGLETONS, SIGNER_PREFIX, BATCHER, MAX_DATA_BYTES };
  if (typeof module !== "undefined" && module.exports) module.exports = api;
  if (typeof document === "undefined") return;

  // ---- the page ----

  const $ = (name) => document.querySelector(`[data-send="${name}"]`);
  const show = (name, on) => {
    for (const el of document.querySelectorAll(`[data-send-show~="${name}"]`)) el.hidden = !on;
  };
  const say = (name, text) => {
    const el = $(name);
    if (el) el.textContent = text;
  };

  /** What the page holds: the call and what it does; the wallets found; the one chosen and its
   * account; what was checked through it; the transaction sent. */
  const state = { call: null, what: null, wallets: [], wallet: null, account: null, checked: false, sent: null };
  let clock;

  function reset() {
    Object.assign(state, { call: null, what: null, wallet: null, account: null, checked: false, sent: null });
    clearInterval(clock);
    draw();
  }

  function read(text, from) {
    try {
      const call = parseInput(text);
      const what = describe(call);
      Object.assign(state, { call, what, wallet: null, account: null, checked: false, sent: null });
      say("problem", "");
      show("problem", false);
    } catch (e) {
      if (!(e instanceof Refused)) throw e;
      Object.assign(state, { call: null, what: null, wallet: null, account: null, checked: false, sent: null });
      clearInterval(clock);
      // a page opened without a transaction has no problem; a link that can't be read has
      const none = from === "link" && !String(text).replace(/^#/, "");
      say("problem", none ? "" : e.message);
      show("problem", !none);
    }
    draw();
  }

  function lineItem(line) {
    const li = document.createElement("li");
    li.textContent = line.text;
    if (line.warn) li.className = "send-warn";
    return li;
  }

  function draw() {
    const { call, what } = state;
    show("empty", !call);
    show("read", !!call);
    show("sent", !!state.sent);
    if (!call || !what) return;
    say("network", networkName(call.chain));
    say("target", call.to);
    say("target-kind", what.kind === "safe" ? "The Safe" : what.kind === "signer" ? "The signer contract" : "Safe’s batch contract");
    $("does").replaceChildren(...what.lines.map(lineItem));
    show("fee", !!what.fee);
    if (what.fee) say("fee", what.fee.text);
    say("size", `${(call.data.length - 2) / 2} bytes`);
    clearInterval(clock);
    show("deadline", what.deadline !== null);
    const tick = () => {
      if (what.deadline === null) return false;
      const u = untilWords(what.deadline, Date.now());
      say("deadline", u.text);
      $("deadline").classList.toggle("send-warn", u.over);
      return u.over;
    };
    const over = tick();
    if (what.deadline !== null && !over)
      clock = setInterval(() => {
        if (!tick()) return;
        clearInterval(clock);
        drawSteps(true);
      }, 1000);
    drawSteps(over);
  }

  function drawSteps(overNow) {
    const { what, wallet, account, checked, sent } = state;
    if (!what) return;
    const over = overNow ?? (what.deadline !== null && untilWords(what.deadline, Date.now()).over);
    show("wallets", !wallet && !sent && !over);
    show("no-wallet", !wallet && !sent && !over && state.wallets.length === 0);
    show("connected", !!wallet && !sent);
    show("over", over && !sent);
    const list = $("wallet-list");
    if (list && !wallet) {
      list.replaceChildren(...state.wallets.map((w) => {
        const b = document.createElement("button");
        b.type = "button";
        b.className = "btn btn--secondary";
        b.textContent = w.name;
        b.addEventListener("click", () => void connect(w));
        return b;
      }));
    }
    if (wallet) {
      say("wallet-name", wallet.name);
      say("account", account ?? "");
    }
    const send = $("send");
    if (send) send.disabled = !checked || over || !!sent;
  }

  function step(text, bad) {
    const el = $("status");
    if (!el) return;
    el.textContent = text;
    el.classList.toggle("send-warn", !!bad);
  }

  const ask = (provider, method, params) => provider.request(params === undefined ? { method } : { method, params });

  /** Connects the chosen wallet, puts it on the call's network, and checks the call through it:
   * each target's code, and whether the network expects the call to succeed. */
  async function connect(w) {
    Object.assign(state, { wallet: w, account: null, checked: false });
    $("checks").replaceChildren();
    drawSteps();
    const { call, what } = state;
    try {
      step("Waiting for your wallet to connect…");
      const accounts = await ask(w.provider, "eth_requestAccounts");
      const account = Array.isArray(accounts) && /^0x[0-9a-fA-F]{40}$/.test(accounts[0]) ? accounts[0] : null;
      if (!account) throw new Refused("Your wallet named no account.");
      state.account = account;
      drawSteps();
      checkSender(await ask(w.provider, "eth_getCode", [account, "latest"]));
      const want = "0x" + call.chain.toString(16);
      if (Number(await ask(w.provider, "eth_chainId")) !== call.chain) {
        step(`Asking your wallet to switch to ${networkName(call.chain)}…`);
        await ask(w.provider, "wallet_switchEthereumChain", [{ chainId: want }]);
        if (Number(await ask(w.provider, "eth_chainId")) !== call.chain) throw new Refused(`Your wallet is not on ${networkName(call.chain)}. Switch it there, then choose it again.`);
      }
      step("Checking the transaction on the network…");
      const notes = [`Your wallet is on ${networkName(call.chain)}.`];
      for (const t of what.targets) {
        const code = await ask(w.provider, "eth_getCode", [t.address, "latest"]);
        const slot0 = t.is === "safe" ? await ask(w.provider, "eth_getStorageAt", [t.address, "0x0", "latest"]) : undefined;
        notes.push(checkTarget(t, code, slot0));
      }
      if (state.call !== call || state.wallet !== w) return;
      $("checks").replaceChildren(...notes.map((text) => lineItem({ text })));
      let gas;
      try {
        gas = BigInt(await ask(w.provider, "eth_estimateGas", [{ from: account, to: call.to, data: call.data, value: "0x0" }]));
      } catch (e) {
        if (e && typeof e === "object" && e.code === 4001) throw e;
        const said = e && typeof e === "object" && typeof e.message === "string" ? e.message.split("\n")[0].slice(0, 200) : "";
        throw new Refused(`The network didn’t confirm that this transaction would succeed, so this page doesn’t send it. It may be sent already, be out of date, or lack a signature.${said ? ` The answer was: ${said}` : ""}`);
      }
      if (state.call !== call || state.wallet !== w) return;
      // room above the estimate: a Safe keeps gas back for its own bookkeeping
      const limit = (gas * 5n) / 4n + 30000n;
      state.gas = "0x" + limit.toString(16);
      state.checked = true;
      step(`Checked: the network expects it to succeed. It takes about ${gas.toLocaleString("en-US")} units of gas; your wallet shows what that costs.`);
    } catch (e) {
      state.checked = false;
      step(e instanceof Refused ? e.message : walletError(e), true);
    }
    drawSteps();
  }

  async function sendNow() {
    const { call, wallet, account } = state;
    if (!call || !wallet || !account || !state.checked || state.sent) return;
    $("send").disabled = true;
    try {
      step("Waiting for you to confirm in your wallet…");
      if (Number(await ask(wallet.provider, "eth_chainId")) !== call.chain) throw new Refused("Your wallet changed its network. Choose it again.");
      const hash = await ask(wallet.provider, "eth_sendTransaction", [{ from: account, to: call.to, data: call.data, value: "0x0", gas: state.gas }]);
      if (typeof hash !== "string" || !/^0x[0-9a-fA-F]{64}$/.test(hash)) throw new Refused("Your wallet gave no transaction hash. Check in your wallet whether it was sent.");
      state.sent = hash;
      say("hash", hash);
      say("outcome", "Sent. Waiting for the network to put it in a block…");
      draw();
      void follow(wallet.provider, hash);
    } catch (e) {
      step(e instanceof Refused ? e.message : walletError(e), true);
      drawSteps();
    }
  }

  /** Asks for the receipt for about three minutes, and says how it ended. */
  async function follow(provider, hash) {
    for (let i = 0; i < 45; i++) {
      await new Promise((r) => setTimeout(r, 4000));
      if (state.sent !== hash) return;
      const receipt = await ask(provider, "eth_getTransactionReceipt", [hash]).catch(() => null);
      if (!receipt) continue;
      const ok = receipt.status === "0x1";
      say("outcome", ok ? "It is in a block, and it succeeded. Your Winterlock wallet shows the outcome once the network has confirmed it: open it and choose Check receipt."
        : "It is in a block, but it failed: the network refused it, and the account that sent it paid the network fee. Check it in your Winterlock wallet.");
      $("outcome").classList.toggle("send-warn", !ok);
      return;
    }
    say("outcome", "It is sent, but not in a block yet. Look at the transaction in the wallet you sent it from.");
  }

  // Wallets announce themselves to a page (EIP-6963). Winterlock's own extension is a wallet of
  // the Safe, not an ordinary account: it is left out.
  function found(detail) {
    const info = detail && detail.info;
    const provider = detail && detail.provider;
    if (!info || !provider || typeof provider.request !== "function" || typeof info.name !== "string" || info.rdns === "eth.winterlock") return;
    if (state.wallets.some((w) => w.provider === provider || (info.uuid && w.uuid === info.uuid))) return;
    state.wallets.push({ name: info.name.slice(0, 60), uuid: info.uuid, provider });
    drawSteps();
  }
  window.addEventListener("eip6963:announceProvider", (e) => found(e.detail));
  window.dispatchEvent(new Event("eip6963:requestProvider"));
  // a wallet that only sets window.ethereum, if none announced itself
  setTimeout(() => {
    if (!state.wallets.length && window.ethereum && typeof window.ethereum.request === "function" && !window.ethereum.isWinterlock)
      found({ info: { name: "The wallet in this browser", uuid: "window.ethereum" }, provider: window.ethereum });
  }, 400);

  $("paste-form")?.addEventListener("submit", (e) => {
    e.preventDefault();
    read($("paste").value, "paste");
  });
  $("parts-form")?.addEventListener("submit", (e) => {
    e.preventDefault();
    read(JSON.stringify({ chainId: $("parts-network").value, to: $("parts-to").value.trim(), data: $("parts-data").value.trim() }), "paste");
  });
  $("another")?.addEventListener("click", () => {
    history.replaceState(null, "", location.pathname + location.search);
    reset();
  });
  $("other-wallet")?.addEventListener("click", () => {
    Object.assign(state, { wallet: null, account: null, checked: false });
    step("");
    drawSteps();
  });
  $("send")?.addEventListener("click", () => void sendNow());
  window.addEventListener("hashchange", () => read(location.hash, "link"));
  read(location.hash, "link");
})();
