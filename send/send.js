// The sending page: a transaction that a Winterlock wallet signed goes out from an ordinary account
// of the person's own, through another wallet in this browser, in place of a relayer. The page
// takes a call (a network, a target, data; never a value) from the link's fragment, which a browser
// sends to no server, or pasted as text. It sends only what it can read: a Safe's execTransaction,
// a management call of a Winterlock signer contract, or a batch of those. It shows what it read
// before anything is sent, checks through the chosen wallet that the target is what it should be,
// and asks the network whether the call would succeed: all of it once when the wallet is chosen,
// and all of it again at the press of the button. It stores nothing and loads nothing from
// another server. A classic script: the pure part is exported for the tests (send.test.mjs).
(function () {
  "use strict";

  /** The networks the page sends on, for now: the wallet's test networks, in its order
   * (app/src/lib/flat-networks.ts). A call for any other network is refused when it is read. */
  const NETWORKS = [[84532, "Base Sepolia"], [421614, "Arbitrum Sepolia"], [11155111, "Sepolia"]];
  /** The most data one call carries here: an Ethereum node takes no larger transaction. */
  const MAX_DATA_BYTES = 131072;
  /** The runtime code of the proxies that Safe's own factories make, each with its release
   * (exposure/src/lib/known.ts pins their hashes; app/test/send-page.test.ts holds these against
   * them). A signer contract answers only a Safe of 1.4.1 or later, so earlier proxies are not here. */
  const SAFE_PROXIES = {
    "0x608060405273ffffffffffffffffffffffffffffffffffffffff600054167fa619486e0000000000000000000000000000000000000000000000000000000060003514156050578060005260206000f35b3660008037600080366000845af43d6000803e60008114156070573d6000fd5b3d6000f3fea264697066735822122003d1488ee65e08fa41e58e888a9865554c535f2c77126a82cb4c0f917f31441364736f6c63430007060033": "1.4.1",
    "0x608060405260005463a619486e60003560e01c14156024578060601b606c5260206060f35b3660008037600080366000845af43d6000803e806040573d6000fd5b3d6000f3fea2646970667358221220e61834ebd2d8cd909d362bf67c47ef58fd665df38e6dd036ce65611101d072e964736f6c63430007060033": "1.5.0",
  };
  /** The Safe code such a proxy may point to: Safe's own releases 1.4.1 and 1.5.0, each with and
   * without the events for an L2 (Safe and SafeL2), at their addresses on every network. */
  const SAFE_SINGLETONS = {
    "0x41675c099f32341bf84bfc5382af534df5c7461a": "1.4.1",
    "0x29fcb43b46531bca003ddc8fcb67ffe91900c762": "1.4.1",
    "0xff51a5898e281db6dfc7855790607438df2ca44b": "1.5.0",
    "0xedd160febbd92e350d4d398fb636302fccd67c7e": "1.5.0",
  };
  /** The Safes the page knows, for its refusals. */
  const SAFES_KNOWN = "It sends only to a Safe made by one of Safe’s own factories, of version 1.4.1 or 1.5.0.";
  /** What a Safe writes in the receipt when it has run a transaction, by the event's first topic:
   * ExecutionSuccess(bytes32,uint256) and ExecutionFailure(bytes32,uint256), the same in both
   * releases (app/test/send-page.test.ts holds them against the wallet's ABI). */
  const SAFE_EVENTS = {
    success: "0x442e715f626346e8c54381002da614f62bee8d27386535b2521ec8540898556e",
    failure: "0x23428b18acfb3ea64b08dc0c1d296ea9c09702c09083ca5272e64d115b687d23",
  };
  /** A signer contract's code: the minimal proxy to the pinned owner contract, then its first key
   * (contracts/flat-owner.json, member.runtimePrefix). */
  const SIGNER_PREFIX = "0x363d3d373d3d3d363d7347d22e63549745e367be0cd71a9b5951b85198a35af43d82803e903d91602b57fd5bf3";
  /** What a key of a signer contract may do, as the contract numbers it (FlatOwner.sol). */
  const RIGHTS = { MANAGE: 1, ROTATE: 2, ISSUE: 4, TX: 8, MESSAGE: 16, RECOVER: 32 };
  /** Each right in words, after "This key". */
  const RIGHT_WORDS = [
    [RIGHTS.MANAGE, "adds and removes every other key"],
    [RIGHTS.ROTATE, "may replace itself"],
    [RIGHTS.ISSUE, "may register one-time keys for payments"],
    [RIGHTS.TX, "approves the Safe’s transactions"],
    [RIGHTS.MESSAGE, "signs messages for the Safe"],
    [RIGHTS.RECOVER, "can reset the signer contract to a new manager"],
  ];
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
  /** What a Safe's execTransaction returns where the call inside the Safe went well, and where not. */
  const TRUE_WORD = "0x" + "0".repeat(63) + "1";
  const FALSE_WORD = "0x" + "0".repeat(64);
  const UNUSUAL = "The data is written in an unusual way. This page doesn’t send it.";
  const INCOMPLETE = "The data is incomplete.";

  /** A refusal in plain words: the page shows its message. */
  class Refused extends Error {}
  const refuse = (message) => {
    throw new Refused(message);
  };

  const isHex = (s) => typeof s === "string" && /^0x([0-9a-fA-F]{2})*$/.test(s);
  const isAddress = (s) => typeof s === "string" && /^0x[0-9a-fA-F]{40}$/.test(s);
  const bytesOf = (hex) => (hex.length - 2) / 2;
  /** "a", "a and b", "a, b and c". */
  const listed = (parts) => (parts.length < 2 ? parts.join("") : `${parts.slice(0, -1).join(", ")} and ${parts[parts.length - 1]}`);

  const networkName = (chain) => (NETWORKS.find(([id]) => id === chain) ?? [])[1] ?? `the network with chain id ${chain}`;

  /** The chain id of `v`: a whole number, as a number or as decimal or 0x text, and one of the
   * page's networks. */
  function chainOf(v) {
    const n = typeof v === "number" ? v : typeof v === "string" && /^(0x[0-9a-fA-F]+|\d+)$/.test(v.trim()) ? Number(v.trim()) : NaN;
    if (!Number.isSafeInteger(n) || n <= 0) refuse("The network’s number (chain id) is missing or can’t be read.");
    if (!NETWORKS.some(([id]) => id === n)) refuse(`This transaction is for ${networkName(n)}. For now this page sends only on the test networks ${listed(NETWORKS.map(([, name]) => name))}.`);
    return n;
  }

  /** Checked: a call with its network, an address and even hex data of a size a node takes. Never a value. */
  function checked(chain, to, data, value) {
    if (value !== undefined && value !== null && !/^(0x0*|0+)$/.test(String(value).trim())) refuse("This transaction carries ETH from the sending account. This page sends none.");
    if (!isAddress(to)) refuse("The target address can’t be read.");
    // by its length first: nothing reads through data that is too large
    if (typeof data === "string" && data.length > 2 + 2 * MAX_DATA_BYTES) refuse("The data is larger than a network accepts in one transaction.");
    if (!isHex(data) || bytesOf(data) < 4) refuse("The data can’t be read: it must be hex, starting with 0x.");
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
        refuse("This text starts like a transaction, but a part of it is missing or changed.");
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
  const enough = (body, words) => body.length >= words * 64 || refuse(INCOMPLETE);
  const num = (w) => BigInt("0x" + w);
  /** The whole number in the word `w`, of at most `bits` bits: a contract refuses a larger one. */
  function uint(w, bits) {
    const n = num(w);
    if (n >> BigInt(bits)) refuse(UNUSUAL);
    return n;
  }
  function addr(w) {
    if (!/^0{24}/.test(w)) refuse(UNUSUAL);
    return "0x" + w.slice(24);
  }
  /** The bytes at offset `off` (in bytes, from the start of `body`): a length word, then the bytes. */
  function bytesAt(body, off) {
    if (off % 32n !== 0n || off * 2n + 64n > BigInt(body.length)) refuse(INCOMPLETE);
    const start = Number(off) * 2;
    const len = num(body.slice(start, start + 64));
    if (len > BigInt(MAX_DATA_BYTES) || start + 64 + Number(len) * 2 > body.length) refuse(INCOMPLETE);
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
      if (at + 170 > packed.length) refuse(INCOMPLETE);
      const len = num(packed.slice(at + 106, at + 170));
      if (len > BigInt(MAX_DATA_BYTES) || at + 170 + Number(len) * 2 > packed.length) refuse(INCOMPLETE);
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
    if (num(word(body, 0)) !== 32n) refuse(UNUSUAL);
    const packed = bytesAt(body, 32n);
    if (word(body, 0) + lenWord(packed) + pad32(packed) !== body) refuse(UNUSUAL);
    return unpack(packed);
  }

  /** What a Safe transaction's inner call does, in one or two plain lines. `safe`: the Safe itself;
   * `part`: the call is one of a batch's. */
  function innerLines(safe, inner, part) {
    const { to, value, data, operation } = inner;
    const sel = "0x" + data.slice(0, 8);
    const body = data.slice(8);
    const lines = [];
    // a Safe's own way to make several calls in one transaction: each call in words
    if (operation === 1 && to === BATCHER && sel === SELECTORS.batch && value === 0n) {
      const parts = batchOf(body);
      if (parts.some((p) => p.operation !== 0)) refuse("This batch has a part that runs another contract’s code as the Safe itself. This page doesn’t send it.");
      return parts.flatMap((p, i) => innerLines(safe, p, true).map((l) => ({ ...l, text: `Call ${i + 1} of ${parts.length}: ${l.text}` })));
    }
    if (operation === 1) lines.push({ warn: true, text: "It runs another contract’s code as the Safe itself (a delegate call). That code can do anything the Safe can." });
    // The Safe sends to itself, with no data. Alone, and with no ETH, that is a cancellation: all
    // it does is to use the Safe's next transaction number. As a part of a batch it is one call
    // among the others.
    if (to === safe && data === "") {
      if (value === 0n && operation === 0 && !part) return [...lines, { text: "A cancellation: it uses the Safe’s next transaction number and does nothing else." }];
      return [...lines, { text: value ? `The Safe sends ${eth(value)} ETH to itself, which changes nothing.` : "The Safe calls itself with no data, which changes nothing." }];
    }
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

  /** The fee a Safe transaction was signed with, in words, or none. Safe's rule (handlePayment):
   * with a gas price of 0 the Safe pays nothing. Otherwise it pays (the gas its call used + baseGas)
   * × the price: in ETH, at the signed price or the sending transaction's own gas price where that
   * is lower, or in the named token at the signed price. The call gets safeTxGas, so with a signed
   * safeTxGas or baseGas there is a figure, (safeTxGas + baseGas) × price, which is near the amount
   * and no ceiling; with both 0 there is none. The fee goes to the named receiver, or with none
   * named to the account that sends the transaction. */
  function feeOf(gas) {
    if (gas.gasPrice === 0n) return null;
    const who = gas.receiver === ZERO ? "the account that sends it" : gas.receiver;
    const about = (gas.safeTxGas + gas.baseGas) * gas.gasPrice;
    const open = about === 0n;
    if (gas.gasToken === ZERO)
      return {
        text: open
          ? `The Safe pays a fee in ETH to ${who}. No amount is fixed: the Safe pays for the gas the transaction uses, at up to ${eth(gas.gasPrice)} ETH for each unit of gas.`
          : `The Safe pays a fee in ETH to ${who}: about ${eth(about)} ETH. This is not a limit: the amount depends on the gas the transaction uses.`,
      };
    return {
      text: open
        ? `The Safe pays a fee in the token ${gas.gasToken} to ${who}. No amount is fixed: the Safe pays for the gas the transaction uses, at ${gas.gasPrice} of the token’s smallest unit for each unit of gas.`
        : `The Safe pays a fee in the token ${gas.gasToken} to ${who}: about ${about} of the token’s smallest unit. This is not a limit: the amount depends on the gas the transaction uses.`,
    };
  }

  /** The ETH that leaves the Safe with its call: what a plain call sends to another address, and
   * what the parts of a batch send. Other code run as the Safe is not counted. */
  function ethSent(safe, inner) {
    if (inner.operation === 0) return inner.to === safe ? 0n : inner.value;
    if (inner.to !== BATCHER || "0x" + inner.data.slice(0, 8) !== SELECTORS.batch) return 0n;
    return batchOf(inner.data.slice(8)).reduce((sum, p) => (p.operation === 0 && p.to !== safe ? sum + p.value : sum), 0n);
  }

  /** What a Safe must hold for a transaction signed with a fee in ETH, or nothing to check: the
   * ETH it sends, and the fee's fixed part, baseGas at the signed price. The network is asked
   * about a transaction at a gas price of 0, where a Safe charges no fee, so a Safe that can't
   * pay it is not found there. */
  function holdsOf(safe, inner, gas) {
    return gas.gasPrice !== 0n && gas.gasToken === ZERO ? { value: ethSent(safe, inner), baseGas: gas.baseGas, gasPrice: gas.gasPrice } : null;
  }

  /** Whether the Safe holds what `holds` says, by its balance; `price`: the network's gas price,
   * where the wallet gives it. A Safe pays its fee at the signed price or at the sending
   * transaction's own where that is lower, so the lower of the two counts. An answer that is no
   * balance is no check. */
  function checkHolds(holds, balance, price) {
    const quantity = (v) => typeof v === "string" && /^0x[0-9a-fA-F]+$/.test(v);
    if (!quantity(balance)) refuse("This page could not read the Safe’s balance through your wallet. It sends nothing to a Safe it could not check.");
    const at = quantity(price) && BigInt(price) < holds.gasPrice ? BigInt(price) : holds.gasPrice;
    if (BigInt(balance) < holds.value + holds.baseGas * at)
      refuse("This page doesn’t send this transaction: the Safe holds less ETH than it sends and pays as its fee. It would fail, and the account that sends it would pay the network fee.");
  }

  /** A Safe's execTransaction, read and written again: only a call that reads back to the same
   * bytes is shown, so what the page shows is what the Safe will read. */
  function readExec(call) {
    const body = call.data.slice(10);
    enough(body, 10);
    const inner = { to: addr(word(body, 0)), value: num(word(body, 1)), data: bytesAt(body, num(word(body, 2))), operation: Number(num(word(body, 3))) };
    const gas = { safeTxGas: num(word(body, 4)), baseGas: num(word(body, 5)), gasPrice: num(word(body, 6)), gasToken: addr(word(body, 7)), receiver: addr(word(body, 8)) };
    const signatures = bytesAt(body, num(word(body, 9)));
    if (inner.operation > 1) refuse(UNUSUAL);
    const dataAt = 320n;
    const sigAt = dataAt + 32n + BigInt(pad32(inner.data).length / 2);
    const again = word(body, 0) + word(body, 1) + w256(dataAt) + word(body, 3) + word(body, 4) + word(body, 5) + word(body, 6) + word(body, 7) + word(body, 8) + w256(sigAt) +
      lenWord(inner.data) + pad32(inner.data) + lenWord(signatures) + pad32(signatures);
    if (again !== body) refuse(UNUSUAL);
    if (!signatures) refuse("This transaction has no signature. Nobody can send it yet.");
    return { kind: "safe", target: call.to, targets: [{ address: call.to, is: "safe" }], lines: innerLines(call.to, inner), fee: feeOf(gas), holds: holdsOf(call.to, inner, gas), deadline: null };
  }

  /** The signed part of a signer contract's call, at byte `off` of `body`: a deadline in seconds
   * and a proof, (uint64, bytes). Returns the deadline, and the part as the one usual way writes it. */
  function signedAt(body, off) {
    const at = off * 2;
    if (at + 128 > body.length) refuse(INCOMPLETE);
    const deadline = uint(body.slice(at, at + 64), 64);
    if (num(body.slice(at + 64, at + 128)) !== 64n) refuse(UNUSUAL);
    const proof = bytesAt(body, BigInt(off) + 64n);
    return { deadline: Number(deadline), hex: w256(deadline) + w256(64n) + lenWord(proof) + pad32(proof) };
  }

  /** A row of a signer contract, in words: its group and its place there. */
  const rowWords = (n) => `row ${n & ((1n << 64n) - 1n)} of group ${n >> 64n}`;

  /** What a key may do, in words, from its rights; `set`: a set of one-time keys. A key that
   * controls the wallet, or that can reset the signer contract, is said as a warning, and so is a
   * number of rights that the page doesn't know in full. */
  function rightsLines(rights, set) {
    const known = RIGHT_WORDS.filter(([bit]) => rights & bit).map(([, words]) => words);
    const manages = (rights & RIGHTS.MANAGE) !== 0;
    const lines = [];
    if (known.length) {
      const text = `${set ? "Each of these keys" : "This key"} ${listed(known)}.${manages ? " Whoever holds it controls the wallet." : ""}`;
      lines.push(manages || rights & RIGHTS.RECOVER ? { warn: true, text } : { text });
    }
    if (rights === 0 || rights > 63) lines.push({ warn: true, text: `The rights of this key are written as the number ${rights}. This page doesn’t know ${known.length ? "all that it allows" : "what it allows"}.` });
    return lines;
  }

  /** A management call of a signer contract: which function, on which rows, with which key, and
   * until when the signature in it counts. Like a Safe's call it is read and written again, and
   * only a call that reads back to the same bytes is shown. `named`: say which signer contract,
   * where a batch has several. Null for any other call. */
  function readSigner(call, named) {
    const sel = call.data.slice(0, 10);
    const body = call.data.slice(10);
    const where = named ? `this signer contract (${call.to})` : "this signer contract";
    const result = (lines, deadline) => ({ kind: "signer", target: call.to, targets: [{ address: call.to, is: "signer" }], lines, fee: null, deadline });
    if (sel === SELECTORS.edit) {
      // edit(signer, target, key, (deadline, proof), possession, survivor): eleven words, then the
      // signed part, then the new key's own proof
      enough(body, 11);
      uint(word(body, 0), 128);
      const target = uint(word(body, 1), 128);
      const key = { profile: word(body, 2), material: word(body, 3), scope: addr(word(body, 4)), start: uint(word(body, 5), 64), height: Number(uint(word(body, 6), 8)), rights: Number(uint(word(body, 7), 8)) };
      uint(word(body, 10), 128);
      const grantAt = 352;
      const grant = signedAt(body, grantAt);
      const possessionAt = BigInt(grantAt + grant.hex.length / 2);
      if (num(word(body, 8)) !== BigInt(grantAt) || num(word(body, 9)) !== possessionAt) refuse(UNUSUAL);
      const possession = bytesAt(body, possessionAt);
      if (body.slice(0, 512) + w256(BigInt(grantAt)) + w256(possessionAt) + word(body, 10) + grant.hex + lenWord(possession) + pad32(possession) !== body) refuse(UNUSUAL);
      // an all-zero key removes the row (FlatOwner.edit); the contract refuses a key that names no
      // kind and is not all zero
      if (/^0+$/.test(key.profile)) {
        if (!/^0+$/.test(body.slice(128, 512)) || possession) refuse(UNUSUAL);
        return result([{ text: `It removes the key in ${rowWords(target)} of ${where}.` }], grant.deadline);
      }
      const short = `0x${key.material.slice(0, 8)}…${key.material.slice(-8)}`;
      const set = key.height > 0;
      const forSafe = key.scope === ZERO ? "" : `, for the Safe ${key.scope}`;
      const puts = set
        ? `It puts a set of one-time keys (${short}) in ${rowWords(target)} of ${where}${forSafe}.`
        : `It puts the key ${short} in ${rowWords(target)} of ${where}${forSafe}.`;
      return result([{ text: puts }, ...rightsLines(key.rights, set)], grant.deadline);
    }
    if (sel === SELECTORS.retireGroup) {
      // retireGroup(signer, group, (deadline, proof), survivor): four words, then the signed part
      enough(body, 4);
      uint(word(body, 0), 128);
      const group = uint(word(body, 1), 64);
      uint(word(body, 3), 128);
      const signedPartAt = 128;
      const signed = signedAt(body, signedPartAt);
      if (body.slice(0, 128) + w256(BigInt(signedPartAt)) + word(body, 3) + signed.hex !== body) refuse(UNUSUAL);
      return result([{ text: `It ends every key in group ${group} of ${where}.` }], signed.deadline);
    }
    return null;
  }

  /** A batch through Safe's MultiSendCallOnly: each part a call with no value to a signer contract. */
  function readBatch(call) {
    const packed = batchOf(call.data.slice(10));
    if (packed.some((p) => p.operation !== 0 || p.value !== 0n)) refuse("This batch has a part this page doesn’t send: it moves ETH or runs another contract’s code.");
    const many = new Set(packed.map((p) => p.to)).size > 1;
    const parts = packed.map((p) => {
      const part = p.data.length >= 8 ? readSigner({ to: p.to, data: "0x" + p.data }, many) : null;
      if (!part) refuse("This batch has a part this page doesn’t send. It sends only management calls of a Winterlock signer contract in a batch.");
      return part;
    });
    const targets = [{ address: call.to, is: "batcher" }];
    for (const p of parts) if (!targets.some((t) => t.address === p.target)) targets.push({ address: p.target, is: "signer" });
    return { kind: "batch", target: call.to, targets, lines: parts.flatMap((p) => p.lines), fee: null, deadline: Math.min(...parts.map((p) => p.deadline)) };
  }

  /** What `call` is and does, or a refusal: the page sends nothing it can't read. */
  function describe(call) {
    const sel = call.data.slice(0, 10);
    if (sel === SELECTORS.exec) return readExec(call);
    if (sel === SELECTORS.batch) {
      if (call.to !== BATCHER) refuse("This page sends a batch only through Safe’s own batch contract.");
      return readBatch(call);
    }
    const signer = readSigner(call, false);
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

  /** Whether the account that sends is an ordinary one, by its code as the wallet's network gives
   * it: this page sends from an ordinary account only. An account that only points to code
   * (EIP-7702) is one. An answer that is no code at all is no answer: the account stays unchecked,
   * and nothing is sent from it. */
  function checkSender(code) {
    if (!isHex(code)) refuse("This page could not check this account through your wallet. It sends nothing from an account it could not check.");
    const c = code.toLowerCase();
    if (c !== "0x" && !/^0xef0100[0-9a-f]{40}$/.test(c)) refuse("This account is a contract account. This page sends from an ordinary account only.");
  }

  /** The refusal for a call that the network doesn't expect to go through; `said`: its answer. */
  function wontSucceed(said) {
    return new Refused(`The network didn’t confirm that this transaction would succeed, so this page doesn’t send it. It may be sent already, the Safe may have run another transaction in its place, or a signature may be missing.${said ? ` The answer was: ${said}` : ""}`);
  }

  /** Whether a Safe would run its call well, by what execTransaction returns to a call that sends
   * nothing (eth_call). A Safe transaction signed with a fee, or with gas of its own, doesn't fail
   * as a whole where the call inside the Safe fails: the Safe writes down the failure, keeps its
   * transaction number used and pays the fee. Only the one word for "true" passes. */
  function checkRan(answer) {
    const a = typeof answer === "string" ? answer.toLowerCase() : "";
    if (a === TRUE_WORD) return;
    if (a === FALSE_WORD) refuse("This page doesn’t send this transaction: it would run, but what it does inside the Safe would fail, and the Safe would still use its transaction number, and pay the fee where one is signed.");
    throw wontSucceed("");
  }

  /** How a sent transaction ended, by its receipt: in words, and whether it went well. A signer
   * contract's call and a batch fail as a whole, so the receipt's status says it. A Safe's
   * transaction can be in a block with a good status while its call inside the Safe failed: the
   * Safe's own event says which, the last one of the Safe in the receipt. A good status without
   * that event is not called a success. */
  function outcomeOf(what, receipt) {
    const status = receipt && typeof receipt === "object" ? receipt.status : undefined;
    const check = " Check it in your Winterlock wallet.";
    if (status === "0x0") return { ok: false, text: `It is in a block, but it failed: the network refused it, and the account that sent it paid the network fee.${check}` };
    if (status !== "0x1") return { ok: false, text: `It is in a block, but this page can’t read how it ended.${check}` };
    if (what.kind === "safe") {
      let last;
      for (const log of Array.isArray(receipt.logs) ? receipt.logs : []) {
        if (!log || typeof log !== "object" || typeof log.address !== "string" || log.address.toLowerCase() !== what.target) continue;
        const topic = Array.isArray(log.topics) && typeof log.topics[0] === "string" ? log.topics[0].toLowerCase() : "";
        if (topic === SAFE_EVENTS.success || topic === SAFE_EVENTS.failure) last = topic;
      }
      if (last === SAFE_EVENTS.failure) return { ok: false, text: `It is in a block, but what it does inside the Safe failed. The Safe used its transaction number, and paid the fee where one was signed.${check}` };
      if (last !== SAFE_EVENTS.success) return { ok: false, text: `It is in a block, but the receipt doesn’t say that the Safe ran it.${check}` };
    }
    return { ok: true, text: "It is in a block, and it succeeded. Your Winterlock wallet shows the outcome once the network has confirmed it: open it and choose Check receipt." };
  }

  /** A moment as the person's own clock shows it, and how far off it is: "14:05, in 12 minutes". */
  function untilWords(deadline, nowMs) {
    const left = deadline - Math.floor(nowMs / 1000);
    const when = new Date(deadline * 1000);
    // a moment no clock shows: further off than a date can be
    if (Number.isNaN(when.getTime())) return { over: false, text: "Valid for longer than a clock can show." };
    // within a day the time of day says it; further off, or longer ago, the day as well
    const at = Math.abs(left) < 86400
      ? when.toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" })
      : when.toLocaleString([], { year: "numeric", month: "short", day: "numeric", hour: "2-digit", minute: "2-digit" });
    if (left <= 0) return { over: true, text: `It was valid until ${at}. That time is over: sign it again in your wallet.` };
    const minutes = Math.floor(left / 60);
    const span = left >= 172800 ? `${Math.floor(left / 86400)} days` : left >= 7200 ? `${Math.floor(left / 3600)} hours` : minutes >= 2 ? `${minutes} minutes` : left >= 60 ? "1 minute" : `${left} seconds`;
    return { over: false, text: `Valid until ${at}: ${span} left.` };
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

  const api = { parseInput, describe, checkTarget, checkSender, checkRan, checkHolds, outcomeOf, untilWords, walletError, networkName, eth, Refused, NETWORKS, SELECTORS, SAFE_PROXIES, SAFE_SINGLETONS, SAFE_EVENTS, SIGNER_PREFIX, RIGHTS, BATCHER, MAX_DATA_BYTES };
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

  /** What the page holds.
   *  call, what   the transaction and what it does
   *  wallets      the wallets found
   *  wallet       the one chosen, and `account`, the account it named
   *  checked      once every check passed: the wallet and the account they passed for. Send sends
   *               through that wallet from that account, and from no other
   *  run          the number of the latest run of the checks. A run that is no longer the latest
   *               writes nothing: not its account, not its result
   *  flight       "sending" from the press of Send until the wallet has answered; "unclear" where
   *               it answered without a transaction hash, or with an error that is not the
   *               person's own "no", so the transaction may be sent
   *  sent         the hash of the transaction sent
   *  skipped      the link's fragment changed while the page was held to its transaction */
  const state = { call: null, what: null, wallets: [], wallet: null, account: null, checked: null, run: 0, flight: null, sent: null, skipped: false };
  let clock;

  /** A run that is no longer the latest ends with this, and writes nothing. */
  class Stale extends Error {}

  /** Whether the page is held to its transaction: a send is in flight, or its result is shown.
   * Then nothing makes Send work again, no other wallet is chosen, and no other transaction is
   * read, until the person asks for another one or loads the page again. */
  const held = () => state.flight !== null || state.sent !== null;
  const isOver = (what) => what.deadline !== null && untilWords(what.deadline, Date.now()).over;

  /** Puts `call` (or none) in the place of what the page held. Whatever a wallet still answers for
   * the earlier one is dropped (`run`). */
  function hold(call, what) {
    state.run++;
    Object.assign(state, { call, what, wallet: null, account: null, checked: null, flight: null, sent: null, skipped: false });
    clearInterval(clock);
    step("");
    $("checks")?.replaceChildren();
    say("hash", "");
    say("outcome", "");
    $("outcome")?.classList.toggle("send-warn", false);
  }

  function read(text, from) {
    if (held()) return;
    try {
      const call = parseInput(text);
      hold(call, describe(call));
      say("problem", "");
      show("problem", false);
    } catch (e) {
      if (!(e instanceof Refused)) throw e;
      hold(null, null);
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
    const over = overNow ?? isOver(what);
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
    // Send works only with every check passed, in time, and while nothing is in flight or sent
    const send = $("send");
    if (send) send.disabled = !checked || over || held();
    const other = $("other-wallet");
    if (other) other.disabled = held();
    // while the wallet waits for the person's answer, the page stays with this transaction
    const another = $("another");
    if (another) another.disabled = state.flight === "sending";
  }

  function step(text, bad) {
    const el = $("status");
    if (!el) return;
    el.textContent = text;
    el.classList.toggle("send-warn", !!bad);
  }

  /** Starts a run of the checks through `provider`, the latest from now on, and gives the way to
   * ask the wallet in it. An answer that comes when the run is no longer the latest, good or bad,
   * ends the run (Stale): the run then asks nothing more and writes nothing. */
  function startRun(provider) {
    const run = ++state.run;
    const ask = async (method, params) => {
      let answer;
      try {
        answer = await provider.request(params === undefined ? { method } : { method, params });
      } catch (e) {
        if (run !== state.run) throw new Stale();
        throw e;
      }
      if (run !== state.run) throw new Stale();
      return answer;
    };
    return { ask, latest: () => run === state.run };
  }

  const onChain = async (ask, call) => Number(await ask("eth_chainId")) === call.chain;

  /** Every check of the call on its network, through a wallet that is on it: that the account
   * that sends is an ordinary one, that each target is what the call needs there, that the network
   * expects the transaction to go through and how much gas it takes, that a Safe would run its
   * call well with the gas the page sends and holds the ETH for a fee it signed, and at the end
   * that the wallet is still on the network, so all of it was read there. Returns the gas it takes and the gas limit to send with. */
  async function checkAll(ask, account, call, what) {
    checkSender(await ask("eth_getCode", [account, "latest"]));
    const notes = [`Your wallet is on ${networkName(call.chain)}.`];
    for (const t of what.targets) {
      const code = await ask("eth_getCode", [t.address, "latest"]);
      const slot0 = t.is === "safe" ? await ask("eth_getStorageAt", [t.address, "0x0", "latest"]) : undefined;
      notes.push(checkTarget(t, code, slot0));
    }
    $("checks").replaceChildren(...notes.map((text) => lineItem({ text })));
    const tx = { from: account, to: call.to, data: call.data, value: "0x0" };
    /** a request whose refusal by the network means that the transaction would not go through */
    const expect = async (method, params) => {
      try {
        return await ask(method, params);
      } catch (e) {
        if (e instanceof Stale || (e && typeof e === "object" && e.code === 4001)) throw e;
        throw wontSucceed(e && typeof e === "object" && typeof e.message === "string" ? e.message.split("\n")[0].slice(0, 200) : "");
      }
    };
    const estimate = await expect("eth_estimateGas", [tx]);
    if (typeof estimate !== "string" || !/^0x[0-9a-fA-F]+$/.test(estimate)) throw wontSucceed("");
    const gas = BigInt(estimate);
    // room above the estimate: a Safe keeps gas back for its own bookkeeping
    const limit = "0x" + ((gas * 5n) / 4n + 30000n).toString(16);
    // a Safe's answer with exactly the gas that is sent: a call inside the Safe that fails, or
    // that would run out of gas there, is found here and not in a block
    if (what.kind === "safe") checkRan(await expect("eth_call", [{ ...tx, gas: limit }, "latest"]));
    // a fee in ETH: the Safe's balance against what it sends and pays. A wallet that names no gas
    // price leaves the signed one
    if (what.holds) {
      const balance = await ask("eth_getBalance", [call.to, "latest"]);
      const price = await ask("eth_gasPrice").catch((e) => {
        if (e instanceof Stale) throw e;
        return undefined;
      });
      checkHolds(what.holds, balance, price);
    }
    if (!(await onChain(ask, call))) {
      // what was read may be another network's: none of it stays on the page
      $("checks").replaceChildren();
      throw new Refused(`Your wallet left ${networkName(call.chain)} during the checks. Switch it there, then choose it again.`);
    }
    return { gas, limit };
  }

  /** Connects the chosen wallet, puts it on the call's network, and checks the call through it. */
  async function connect(w) {
    const { call, what } = state;
    if (!call || !what || held() || isOver(what)) return;
    const { ask, latest } = startRun(w.provider);
    Object.assign(state, { wallet: w, account: null, checked: null });
    $("checks").replaceChildren();
    step("Waiting for your wallet to connect…");
    drawSteps();
    try {
      const accounts = await ask("eth_requestAccounts");
      const account = Array.isArray(accounts) && isAddress(accounts[0]) ? accounts[0] : null;
      if (!account) throw new Refused("Your wallet named no account.");
      state.account = account;
      drawSteps();
      if (!(await onChain(ask, call))) {
        step(`Asking your wallet to switch to ${networkName(call.chain)}…`);
        await ask("wallet_switchEthereumChain", [{ chainId: "0x" + call.chain.toString(16) }]);
        if (!(await onChain(ask, call))) throw new Refused(`Your wallet is not on ${networkName(call.chain)}. Switch it there, then choose it again.`);
      }
      step("Checking the transaction on the network…");
      const { gas } = await checkAll(ask, account, call, what);
      state.checked = { wallet: w, account };
      step(`Checked: the network expects it to succeed. It takes about ${gas.toLocaleString("en-US")} units of gas; your wallet shows what that costs.`);
    } catch (e) {
      if (e instanceof Stale || !latest()) return;
      state.checked = null;
      step(e instanceof Refused ? e.message : walletError(e), true);
    }
    drawSteps();
  }

  /** The press of Send. Every check runs again, through the wallet and for the account they
   * passed for: the wallet still names that account, it is on the call's network, and all that
   * checkAll asks. Only then the wallet is asked to send, once. From the press until the wallet has
   * answered a send is in flight: another press does nothing. */
  async function sendNow() {
    const { call, what, checked } = state;
    if (!call || !what || !checked || held() || isOver(what)) return;
    const { wallet, account } = checked;
    const { ask, latest } = startRun(wallet.provider);
    state.flight = "sending";
    // what the first round of checks found is said again only once this round has found it
    $("checks").replaceChildren();
    drawSteps();
    let asked = false;
    try {
      step("Checking the transaction once more…");
      const accounts = await ask("eth_accounts");
      if (!Array.isArray(accounts) || typeof accounts[0] !== "string" || accounts[0].toLowerCase() !== account.toLowerCase()) throw new Refused("Your wallet now names another account, or none. Choose the wallet again.");
      if (!(await onChain(ask, call))) throw new Refused("Your wallet changed its network. Choose it again.");
      const { limit } = await checkAll(ask, account, call, what);
      if (isOver(what)) throw new Refused("The time for this transaction is over. Nothing was sent.");
      if (!latest() || state.flight !== "sending") return;
      step("Waiting for you to confirm in your wallet…");
      asked = true;
      // with the network's id: a wallet that was moved to another network while it asked refuses, and sends nothing there
      const hash = await wallet.provider.request({ method: "eth_sendTransaction", params: [{ from: account, to: call.to, data: call.data, value: "0x0", gas: limit, chainId: "0x" + call.chain.toString(16) }] });
      if (typeof hash !== "string" || !/^0x[0-9a-fA-F]{64}$/.test(hash)) {
        // the wallet may have sent it: the page doesn't send it a second time
        state.flight = "unclear";
        step("Your wallet gave no transaction hash. Check in your wallet whether it was sent. This page doesn’t send it again.", true);
        drawSteps();
        return;
      }
      Object.assign(state, { flight: null, sent: hash });
      say("hash", hash);
      say("outcome", "Sent. Waiting for the network to put it in a block…");
      $("outcome").classList.toggle("send-warn", false);
      draw();
      void follow(wallet.provider, hash, what, state.run);
    } catch (e) {
      if (e instanceof Stale) return;
      // Asked to send, the wallet answered with an error that is not the person's own "no": it
      // may have sent the transaction all the same, or still hold the request. The page stays held
      // to it, and doesn't send it a second time.
      if (asked && !(e instanceof Refused) && !(e && typeof e === "object" && e.code === 4001)) {
        state.flight = "unclear";
        step(`${walletError(e)} It may have sent the transaction all the same: check in your wallet. This page doesn’t send it again.`, true);
        drawSteps();
        return;
      }
      state.flight = null;
      // a check that failed must pass again before Send works; the person's own "no" in the wallet leaves the checks as they are
      if (!asked) state.checked = null;
      step(e instanceof Refused ? e.message : walletError(e), true);
      drawSteps();
      // a link that came while the wallet was asked is read now: nothing was sent
      if (state.skipped) {
        state.skipped = false;
        read(location.hash, "link");
      }
    }
  }

  /** Asks for the receipt for about three minutes, and says how it ended. */
  async function follow(provider, hash, what, run) {
    const mine = () => state.run === run && state.sent === hash;
    for (let i = 0; i < 45; i++) {
      await new Promise((r) => setTimeout(r, 4000));
      if (!mine()) return;
      const receipt = await Promise.resolve().then(() => provider.request({ method: "eth_getTransactionReceipt", params: [hash] })).catch(() => null);
      if (!mine()) return;
      if (!receipt) continue;
      const outcome = outcomeOf(what, receipt);
      say("outcome", outcome.text);
      $("outcome").classList.toggle("send-warn", !outcome.ok);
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
    if (state.flight === "sending") return;
    // a link that came while the page was held is the other transaction
    const came = state.skipped;
    hold(null, null);
    if (came) return read(location.hash, "link");
    history.replaceState(null, "", location.pathname + location.search);
    draw();
  });
  $("other-wallet")?.addEventListener("click", () => {
    if (held()) return;
    state.run++;
    Object.assign(state, { wallet: null, account: null, checked: null });
    $("checks").replaceChildren();
    step("");
    drawSteps();
  });
  $("send")?.addEventListener("click", () => void sendNow());
  // the link changed: another transaction, unless the page is held to the one it shows
  window.addEventListener("hashchange", () => {
    if (held()) state.skipped = true;
    else read(location.hash, "link");
  });
  read(location.hash, "link");
})();
