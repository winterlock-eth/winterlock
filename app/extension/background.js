// The extension's background: Chromium's service worker, Firefox's background script (the same file;
// the manifest names it either way, scripts/manifests.mjs). The toolbar button opens the app, which
// runs unchanged in Chromium's side panel or Firefox's sidebar; the app's storage and the board's
// serial port belong to that page (Web Serial isn't exposed to service workers, and a side panel
// stays open across tabs). This script holds no keys: it drops the unlocked key when the auto-lock
// is due, and counts on the toolbar icon the transactions that wait for this browser's signer
// (below).
const firefox = !!globalThis.browser?.sidebarAction
const api = firefox ? browser : chrome

// The auto-lock while no page of the extension is open (src/lib/vault.ts): the app asks for an alarm
// named after its database for when the lock is due, and asks again at each input it keeps, which
// replaces the alarm. When it fires, the unlocked key and the input time leave storage.session; an
// open page sees that and locks too. If the key was there, why it locked follows, for the locked
// screen: "idle" and the time (the get is asked for first, so it reads the key before it goes).
const LOCK_ALARM = 'winterlock-lock:'
// one listener for both alarms, the lock's and the count's (below)
api.alarms.onAlarm.addListener((alarm) => {
  if (alarm.name === WAIT_ALARM) return serial(check)
  if (!alarm.name.startsWith(LOCK_ALARM)) return
  const db = alarm.name.slice(LOCK_ALARM.length)
  const s = api.storage.session
  const key = `winterlock-vault:${db}`
  const was = s.get([key])
  return s
    .remove([key, `winterlock-vault-active:${db}`])
    .then(() => was)
    .then((got) => (got?.[key] ? s.set({ [`winterlock-vault-locked:${db}`]: { reason: 'idle', at: Date.now() } }) : undefined))
})

if (firefox) {
  // Firefox opens a sidebar only inside the handler of the member's own action: the toolbar button
  browser.action.onClicked.addListener(() => {
    browser.sidebarAction.toggle()
  })
} else {
  chrome.sidePanel.setPanelBehavior({ openPanelOnActionClick: true }).catch((e) => console.error(e))
}

// A page's request found no app open in its window (content.js): open the side panel there, which
// then answers the page's requests itself (src/lib/dapp-ext.ts). Only a tab's own content script
// asks; Chrome may refuse without the member's gesture, and Firefox always does (its sidebar opens
// only on the member's action), and then the page is told to open it.
api.runtime.onMessage.addListener((m, sender, reply) => {
  if (m?.type !== 'winterlock:open-panel' || !sender.tab) return
  if (firefox) {
    reply({ opened: false, error: 'Firefox opens the sidebar only from Winterlock’s toolbar button' })
    return
  }
  chrome.sidePanel.open({ windowId: sender.tab.windowId }).then(
    () => reply({ opened: true }),
    (e) => reply({ opened: false, error: String(e?.message ?? e) }),
  )
  return true
})

// What waits for this browser's signer (#172): the count on the toolbar icon, and a notification for
// each new one where the person asked for them.
//
// The side panel hands this script, per profile, what to watch, 'winterlock-waiting:<database>'
// (src/lib/waiting-badge.ts): whether Safe's Transaction Service is switched on (Settings, Outside
// services), whether notifications are on, this browser's Winterlock signer, and each account: its
// chain, address and name, the queues the panel reads for it (the relayer's and, while it is on, Safe's
// service: their API bases) and the entries hidden on it. While a profile has the service on and
// holds an account, an alarm wakes this script every WAIT_EVERY minutes. For each account it asks
// each queue what the panel asks it (src/lib/service.ts, inRange): the Safe's transactions from the
// nonce it knows, 100 nonces on. 5 minutes: a proposal shows within minutes, a co-signer's wait is
// minutes to hours, and the requests stay a few an hour per account (two per account a check).
//
// What waits: a transaction whose listed fields hash to its SafeTx hash, computed here as the panel
// computes it (safeTxHashOf), from the Safe's nonce on (raised past any such transaction a queue
// lists as executed, so one that lost its nonce to another drops out), not executed, not hidden
// here, with no confirmation listed for this browser's signer, and still short of the Safe's
// threshold: fewer of its signers' confirmations listed than it needs. As Activity's To sign
// (src/lib/activity.ts, pendingGroups), so a forged or broken listing counts for no one, nor a fully
// signed one waiting to be sent. The confirmations count as listed, unchecked (waitingIn). The
// threshold and the signers are those of the panel's last read of the account, kept with what
// waits; before one, the threshold a queue lists with the transaction (confirmationsRequired). Home
// lists the same entries, its "waiting" count also those already signed here or fully signed.
//
// Kept, 'winterlock-waited:<database>', per account: what waits (the SafeTx hashes), the nonce and
// when it was read. A check skips an account read in the last 4 minutes, by the panel or here; the
// panel sends what each of its own reads found (WAIT_MESSAGE), so the badge counts what the person
// just saw, and nothing in it is told again. A queue that fails or doesn't
// answer is asked again after 10 minutes, then 20 and 40, then every hour (or after its Retry-After
// if longer), 'winterlock-waiting-away'; the account keeps its last count meanwhile. A queue that
// takes more than WAIT_FOR to answer counts as one that failed. An account the panel hasn't read
// yet, or found nothing to sign in (a wallet still to be created, a Safe this signer isn't a signer
// of), isn't asked.
//
// All of it is kept in an IndexedDB database of the extension's own (KEPT), which no content script
// reaches: what is watched names this browser's signer and its accounts, and steers what this
// script asks and shows, and storage.local is open to content scripts (Firefox can't close it to
// them, Chrome only from version 140, storage.local.setAccessLevel). What
// the panel hands over is written at once, in the order it was sent, not after a check under way;
// a check or a read keeps its results, and tells them, only while the profile is still watched
// (saveSeen), so a profile deleted meanwhile keeps nothing and is told nothing.
//
// A notification names the account and, while the profile is unlocked (its key in storage.session,
// src/lib/vault.ts), what the transaction does in a few words from the queue's listing; while locked,
// only that one waits. A click opens the side panel where the browser allows it (Chrome: the
// notification carries the window it was shown in; Firefox: the sidebar).
const WAIT_ALARM = 'winterlock-waiting'
const WAIT_EVERY = 5
const WAIT_MESSAGE = 'winterlock:waiting'
const WATCH = 'winterlock-waiting:'
const SEEN = 'winterlock-waited:'
const AWAY = 'winterlock-waiting-away'
const FRESH = 4 * 60_000
const NONCES = 100
const AWAY_MOST = 60 * 60_000
const NOTICE = 'winterlock-waiting|'
const WAIT_FOR = 20_000
const KEPT = 'winterlock-waiting'
const STORE = 'kept'
// Alpenglow (design/tokens.css): --state-amber, and --state-amber-ink on it (7.3:1)
const BADGE = '#F0A23A'
const BADGE_INK = '#1D243B'
const TITLE = 'Open Winterlock'

const lower = (s) => String(s ?? '').toLowerCase()
const idOf = (chain, safe) => `${chain}:${lower(safe)}`
/** A profile whose accounts are asked: Safe's service on, a signer and an account. */
const watching = (w) => !!w?.on && !!w.owner && Array.isArray(w.safes) && w.safes.length > 0

// one thing at a time: a check, the panel's read, the plan
let line = Promise.resolve()
const serial = (f) => (line = line.then(() => f()).catch((e) => console.error(e)))

let opening
/** The database KEPT, opened once. */
function base() {
  opening ??= new Promise((ok, no) => {
    const r = indexedDB.open(KEPT, 1)
    r.onupgradeneeded = () => r.result.createObjectStore(STORE)
    r.onsuccess = () => {
      const d = r.result
      // a page that deletes it (the play page, at each of its states) isn't kept waiting
      d.onversionchange = () => {
        d.close()
        opening = undefined
      }
      ok(d)
    }
    r.onerror = () => {
      opening = undefined
      no(r.error)
    }
  })
  return opening
}

/** One transaction on what is kept: `f` makes its requests, and answers what the function it
 * returns gives once the transaction is done. */
const tx = (mode, f) =>
  base().then(
    (d) =>
      new Promise((ok, no) => {
        const t = d.transaction(STORE, mode)
        const out = f(t.objectStore(STORE))
        t.oncomplete = () => ok(out?.())
        t.onabort = () => no(t.error)
      }),
  )
/** Everything kept, by key. */
const all = () =>
  tx('readonly', (s) => {
    const k = s.getAllKeys()
    const v = s.getAll()
    return () => Object.fromEntries(k.result.map((key, i) => [key, v.result[i]]))
  })
const put = (o) =>
  tx('readwrite', (s) => {
    for (const [k, v] of Object.entries(o)) s.put(v, k)
  })
const drop = (keys) =>
  tx('readwrite', (s) => {
    for (const k of keys) s.delete(k)
  })

/** Keeps a profile's results by account, `f(watch)`, with those it kept before, in one transaction
 * with what it watches now: a profile whose watch went meanwhile keeps nothing. Answers that watch,
 * or null. */
const saveSeen = (db, f) =>
  tx('readwrite', (s) => {
    const w = s.get(WATCH + db)
    const was = s.get(SEEN + db)
    let watch = null
    was.onsuccess = () => {
      if (!w.result?.owner) return
      watch = w.result
      s.put(kept(watch, { ...was.result, ...f(watch) }), SEEN + db)
    }
    return () => watch
  })

// --- a listing's SafeTx hash, computed here as the panel computes it ---

// Keccak-256: Keccak-f[1600], its 64-bit lanes as BigInts
const M64 = (1n << 64n) - 1n
const rotl = (v, n) => ((v << BigInt(n)) | (v >> BigInt(64 - n))) & M64
// the rounds' constants, rho's rotations along pi's path, and that path (FIPS 202, 3.2)
const RC = []
const ROT = []
const PI = []
for (let t = 0, R = 1, x = 1, y = 0; t < 24; t++) {
  ;[x, y] = [y, (2 * x + 3 * y) % 5]
  PI.push(x + 5 * y)
  ROT.push((((t + 1) * (t + 2)) / 2) % 64)
  let rc = 0n
  for (let j = 0; j < 7; j++) {
    R = ((R << 1) ^ ((R >> 7) * 0x71)) % 256
    if (R & 2) rc ^= 1n << BigInt((1 << j) - 1)
  }
  RC.push(rc)
}
function keccakF(s) {
  const c = new Array(5)
  for (let round = 0; round < 24; round++) {
    for (let x = 0; x < 5; x++) c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20]
    for (let x = 0; x < 5; x++) {
      const d = c[(x + 4) % 5] ^ rotl(c[(x + 1) % 5], 1)
      for (let y = 0; y < 25; y += 5) s[x + y] ^= d
    }
    let cur = s[1]
    for (let t = 0; t < 24; t++) {
      const was = s[PI[t]]
      s[PI[t]] = rotl(cur, ROT[t])
      cur = was
    }
    for (let y = 0; y < 25; y += 5) {
      for (let x = 0; x < 5; x++) c[x] = s[y + x]
      for (let x = 0; x < 5; x++) s[y + x] ^= ~c[(x + 1) % 5] & c[(x + 2) % 5]
    }
    s[0] ^= RC[round]
  }
}
/** Keccak-256 of `bytes`: rate 136 bytes, Keccak's padding (0x01 … 0x80). */
function keccak(bytes) {
  const RATE = 136
  const p = new Uint8Array((Math.floor(bytes.length / RATE) + 1) * RATE)
  p.set(bytes)
  p[bytes.length] ^= 0x01
  p[p.length - 1] ^= 0x80
  const s = new Array(25).fill(0n)
  for (let at = 0; at < p.length; at += RATE) {
    for (let i = 0; i < RATE / 8; i++) {
      let lane = 0n
      for (let b = 7; b >= 0; b--) lane = (lane << 8n) | BigInt(p[at + 8 * i + b])
      s[i] ^= lane
    }
    keccakF(s)
  }
  return Uint8Array.from({ length: 32 }, (_, i) => Number((s[i >> 3] >> BigInt(8 * (i & 7))) & 0xffn))
}

const concat = (parts) => {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0))
  parts.reduce((at, p) => (out.set(p, at), at + p.length), 0)
  return out
}
/** The hex digits after a string's first two characters as bytes, a leading 0 where they're odd in
 * number (as viem's hexToBytes, which the panel's encoding uses); throws on anything else. */
function bytesOf(hex) {
  if (typeof hex !== 'string') throw new Error('not hex')
  let h = hex.slice(2)
  if (h.length % 2) h = `0${h}`
  if (!/^[0-9a-f]*$/i.test(h)) throw new Error('not hex')
  return Uint8Array.from({ length: h.length / 2 }, (_, i) => parseInt(h.slice(2 * i, 2 * i + 2), 16))
}
/** An unsigned integer of at most 256 bits, as BigInt() reads it, in one word; throws otherwise. */
function uint(v) {
  const n = BigInt(v)
  if (n < 0n || n >= 1n << 256n) throw new Error('out of range')
  return bytesOf(`0x${n.toString(16).padStart(64, '0')}`)
}
/** An address (0x and 40 hex digits in either case, as viem's getAddress takes it) in one word;
 * throws otherwise. */
function address(a) {
  if (!/^0x[0-9a-f]{40}$/i.test(a)) throw new Error('not an address')
  return concat([new Uint8Array(12), bytesOf(a)])
}
const utf8 = (s) => new TextEncoder().encode(s)
const DOMAIN_TYPE = keccak(utf8('EIP712Domain(uint256 chainId,address verifyingContract)'))
const SAFE_TX_TYPE = keccak(utf8('SafeTx(address to,uint256 value,bytes data,uint8 operation,uint256 safeTxGas,uint256 baseGas,uint256 gasPrice,address gasToken,address refundReceiver,uint256 nonce)'))
const ZERO = `0x${'0'.repeat(40)}`
const hexOf = (b) => `0x${Array.from(b, (x) => x.toString(16).padStart(2, '0')).join('')}`

/** A Safe's EIP-712 domain separator: its chain id and address. */
const domainOf = (chain, safe) => keccak(concat([DOMAIN_TYPE, uint(chain), address(safe)]))

/** A queue's listing's SafeTx hash from its fields, in lower-case hex, under the Safe's `domain`
 * (domainOf): the panel's hash (src/lib/flows.ts, safeTxHash: the core's, core/src/safe.rs), whose
 * domain is the same for every Safe version the app takes (v1.3.0 on), with the fields read as
 * src/lib/safe.ts's fromService reads them. Null where they don't make a SafeTx, which the panel
 * doesn't list at all. */
function safeTxHashOf(domain, r) {
  try {
    const op = Number(r.operation ?? 0)
    if (op !== 0 && op !== 1) return null
    const fields = [address(r.to), uint(r.value ?? 0), keccak(bytesOf(r.data ?? '0x')), uint(op), uint(r.safeTxGas ?? 0), uint(r.baseGas ?? 0), uint(r.gasPrice ?? 0), address(r.gasToken ?? ZERO), address(r.refundReceiver ?? ZERO), uint(r.nonce)]
    return hexOf(keccak(concat([Uint8Array.of(0x19, 0x01), domain, keccak(concat([SAFE_TX_TYPE, ...fields]))])))
  } catch {
    return null
  }
}

/** What waits for `owner` in an account's queues' rows (each queue's list in `lists`), merged by
 * SafeTx hash: { nonce, waiting: [{ hash, row }] }, in nonce order. `at`: the account's chain and
 * address. A transaction is kept only where one of its listings' fields hashes to its SafeTx hash
 * (safeTxHashOf), and that listing is its row: the others, forged or broken, are dropped, as
 * Activity's To sign leaves them out, and don't move the nonce either (src/lib/queues.ts,
 * mergeChecked, keeps the fields that hash the same way). Its confirmations are its listings'
 * union, as listed, unchecked: checking them needs the chain (a contract signer's
 * isValidSignature, as Winterlock's signers are; a hash approved on the Safe), which this script
 * doesn't read. `safe`: the
 * account's signers and threshold as the panel last read them, where it has; only their
 * confirmations count toward the threshold. */
function waitingIn(at, lists, nonce, owner, hidden, safe = {}) {
  let domain
  try {
    domain = domainOf(at.chain, at.safe)
  } catch {
    return { nonce, waiting: [] }
  }
  const byHash = new Map()
  for (const rows of lists)
    for (const r of rows) {
      const h = lower(r?.safeTxHash)
      if (!h) continue
      const signers = (r.confirmations ?? []).map((c) => lower(c?.owner))
      const had = byHash.get(h)
      // a listing whose fields hash to it: the row kept (the first one there is)
      const ok = !had?.ok && safeTxHashOf(domain, r) === h
      if (!had) byHash.set(h, { row: r, ok, executed: !!r.isExecuted, signers: new Set(signers) })
      else {
        if (ok) Object.assign(had, { row: r, ok })
        had.executed ||= !!r.isExecuted
        for (const o of signers) had.signers.add(o)
      }
    }
  for (const [h, t] of byHash) if (!t.ok) byHash.delete(h)
  let n = nonce
  for (const t of byHash.values()) if (t.executed && Number(t.row.nonce) >= n) n = Number(t.row.nonce) + 1
  const owners = Array.isArray(safe.owners) ? new Set(safe.owners.map(lower)) : null
  // still short of the threshold: the panel's, else the one the queue lists with it, else none known
  const short = (t) => {
    const of = Number(safe.threshold) || Number(t.row.confirmationsRequired) || 0
    return !of || [...t.signers].filter((o) => !owners || owners.has(o)).length < of
  }
  const waiting = [...byHash]
    .filter(([h, t]) => !t.executed && Number(t.row.nonce) >= n && !hidden.has(h) && !t.signers.has(lower(owner)) && short(t))
    .sort((a, b) => Number(a[1].row.nonce) - Number(b[1].row.nonce))
    .map(([hash, t]) => ({ hash, row: t.row }))
  return { nonce: n, waiting }
}

/** The signers and the threshold of an account as the panel read them, to keep with what waits. */
function signersOf(r) {
  return {
    ...(Array.isArray(r?.owners) ? { owners: r.owners.map(lower) } : {}),
    ...(Number.isSafeInteger(r?.threshold) && r.threshold > 0 ? { threshold: r.threshold } : {}),
  }
}

/** The account's transactions at a queue from `nonce` on, as the panel reads them; a queue that
 * doesn't know the Safe yet lists none. Fails with the queue's Retry-After where it names one. */
async function rowsAt(base, safe, nonce) {
  const out = []
  let path = `/v2/safes/${safe}/multisig-transactions/?nonce__gte=${nonce}&nonce__lt=${nonce + NONCES}&limit=100&ordering=nonce`
  for (let page = 0; path && page < 5; page++) {
    const res = await fetch(base + path, { headers: { Accept: 'application/json' }, signal: AbortSignal.timeout(WAIT_FOR) })
    if (res.status === 404) return out
    if (res.status !== 200) throw Object.assign(new Error(`HTTP ${res.status}`), { retryAfter: Number(res.headers.get('Retry-After')) || 0 })
    const j = await res.json()
    out.push(...(Array.isArray(j?.results) ? j.results : []))
    // the next page at the same queue, as lib/service.ts follows it
    path = null
    try {
      if (j?.next) path = new URL(j.next).pathname.replace(/^.*\/api/, '') + new URL(j.next).search
    } catch {
      /* no next page */
    }
  }
  return out
}

/** How long a queue that failed `fails` times in a row is left alone. */
const awayFor = (fails, retryAfter) => Math.min(Math.max(WAIT_EVERY * 60_000 * 2 ** fails, retryAfter * 1000), AWAY_MOST)

/** Asks each watched account's queues, keeps what waits, tells what is new, and draws the count. */
async function check() {
  const store = await all()
  const now = Date.now()
  const away = { ...(store[AWAY] ?? {}) }
  for (const [key, watch] of Object.entries(store)) {
    if (!key.startsWith(WATCH) || !watching(watch)) continue
    const db = key.slice(WATCH.length)
    const seen = kept(watch, store[SEEN + db])
    const results = {}
    const fresh = []
    for (const s of watch.safes) {
      const id = idOf(s.chain, s.safe)
      const was = seen[id]
      if (!was || was.quiet || now - was.at < FRESH) continue
      const asked = (s.queues ?? []).filter((b) => !(away[b]?.until > now))
      if (!asked.length) continue
      const got = await Promise.allSettled(asked.map((b) => rowsAt(b, s.safe, was.nonce)))
      const lists = []
      got.forEach((g, i) => {
        const b = asked[i]
        if (g.status === 'fulfilled') {
          delete away[b]
          lists.push(g.value)
        } else {
          const fails = (away[b]?.fails ?? 0) + 1
          away[b] = { fails, until: now + awayFor(fails, g.reason?.retryAfter ?? 0) }
        }
      })
      if (!lists.length) continue
      const r = waitingIn(s, lists, was.nonce, watch.owner, new Set((s.hidden ?? []).map(lower)), was)
      const before = new Set(was.waiting)
      for (const w of r.waiting) if (!before.has(w.hash)) fresh.push({ s, w })
      results[id] = { nonce: r.nonce, waiting: r.waiting.map((w) => w.hash), at: now, ...signersOf(was) }
    }
    // told as the profile stands now: not at all if it went or stopped notifying meanwhile, only its
    // accounts still watched, by their names now
    const still = await saveSeen(db, () => results)
    if (!still?.notify || !watching(still)) continue
    const byId = new Map(still.safes.map((s) => [idOf(s.chain, s.safe), s]))
    const told = fresh.flatMap(({ s, w }) => (byId.has(idOf(s.chain, s.safe)) ? [{ s: byId.get(idOf(s.chain, s.safe)), w }] : []))
    if (told.length) await notify(db, told)
  }
  await put({ [AWAY]: away })
  await draw()
}

/** A profile's kept results, for the accounts it still watches only. */
function kept(watch, seen) {
  const ids = new Set((watch?.safes ?? []).map((s) => idOf(s.chain, s.safe)))
  return Object.fromEntries(Object.entries(seen ?? {}).filter(([id]) => ids.has(id)))
}

/** What the panel's own read of an account found (src/lib/flows.ts, queue): the Safe's nonce and
 * owners as it read them on the chain, and the queues' rows. Nothing in it is told. */
async function applyRead(db, read) {
  if (!Number.isSafeInteger(read?.nonce)) return
  const id = idOf(read.chain, read.safe)
  // an account the profile doesn't watch is left out (kept)
  await saveSeen(db, (watch) => {
    // nothing waits for a signer that isn't one of the Safe's
    const quiet = !!read.quiet || !(read.owners ?? []).some((o) => lower(o) === lower(watch.owner))
    const r = quiet ? { nonce: read.nonce, waiting: [] } : waitingIn(read, [read.rows ?? []], read.nonce, watch.owner, new Set((read.hidden ?? []).map(lower)), read)
    return { [id]: { nonce: r.nonce, waiting: r.waiting.map((w) => w.hash), at: Date.now(), ...signersOf(read), ...(quiet ? { quiet: true } : {}) } }
  })
}

/** The alarm while a profile is watched, none otherwise; then the count. */
async function plan() {
  const store = await all()
  const any = Object.entries(store).some(([k, w]) => k.startsWith(WATCH) && watching(w))
  if (!any) await api.alarms.clear(WAIT_ALARM)
  else if (!(await api.alarms.get(WAIT_ALARM))) await api.alarms.create(WAIT_ALARM, { periodInMinutes: WAIT_EVERY })
  await draw()
}

/** The count on the toolbar icon, across the watched profiles' accounts; none at 0. */
async function draw() {
  const a = api.action
  if (!a) return
  const store = await all()
  let n = 0
  for (const [key, watch] of Object.entries(store)) {
    if (!key.startsWith(WATCH) || !watching(watch)) continue
    const seen = store[SEEN + key.slice(WATCH.length)] ?? {}
    for (const s of watch.safes) n += seen[idOf(s.chain, s.safe)]?.waiting?.length ?? 0
  }
  await a.setBadgeText({ text: n > 99 ? '99+' : n ? String(n) : '' })
  if (n) {
    await a.setBadgeBackgroundColor({ color: BADGE })
    await a.setBadgeTextColor?.({ color: BADGE_INK })
  }
  await a.setTitle({ title: n ? `${TITLE}: ${n === 1 ? '1 transaction waits' : `${n} transactions wait`} for your signature` : TITLE })
}

/** An address in short, as the switcher shows it (src/lib/wallet-view.ts). */
const short = (a) => `${String(a).slice(0, 8)}…${String(a).slice(-6)}`

/** Wei as ETH, at most 6 decimals, rounded down. */
function eth(wei) {
  const v = BigInt(wei)
  const frac = (v % 10n ** 18n).toString().padStart(18, '0').slice(0, 6).replace(/0+$/, '')
  return `${v / 10n ** 18n}${frac ? `.${frac}` : ''}`
}

// the Safe's own calls on itself (Safe v1.4.1), by selector
const SAFE_CALLS = { '0x0d582f13': 'Add a signer', '0xf8dc5dd9': 'Remove a signer', '0xe318b52b': 'Replace a signer', '0x694e80c3': 'Change the threshold' }

/** What a listed transaction does, in a few words, from the queue's fields that hash to its SafeTx
 * hash (waitingIn); the panel decodes them again before it shows or signs anything. */
function what(row, safe) {
  try {
    const data = lower(row.data ?? '0x')
    const to = String(row.to ?? '')
    const value = BigInt(row.value ?? 0)
    const call = Number(row.operation ?? 0)
    if (lower(to) === lower(safe) && value === 0n && (data === '0x' || data === '') && call === 0) return `Cancel at nonce ${row.nonce}`
    if (data === '0x' || data === '') return `Send ${eth(value)} ETH to ${short(to)}`
    const sel = data.slice(0, 10)
    if (lower(to) === lower(safe)) return SAFE_CALLS[sel] ?? 'A change to the Safe’s settings'
    if (sel === '0x8d80ff0a') return 'A batch of calls'
    if (sel === '0xa9059cbb' && data.length >= 74) return `Send tokens to ${short(`0x${data.slice(34, 74)}`)}`
    return `A call to ${short(to)}`
  } catch {
    return `A transaction at nonce ${row?.nonce}`
  }
}

/** One notification per new waiting transaction. */
async function notify(db, fresh) {
  const n = api.notifications
  if (!n?.create) return
  const vault = `winterlock-vault:${db}`
  const unlocked = !!(await api.storage.session?.get([vault]).catch(() => null))?.[vault]
  const win = firefox ? undefined : await api.windows?.getLastFocused?.().then((w) => w?.id, () => undefined)
  for (const { s, w } of fresh)
    await n
      .create(`${NOTICE}${win ?? ''}|${w.hash}`, {
        type: 'basic',
        iconUrl: api.runtime.getURL('icons/icon-128.png'),
        title: `${s.name}: a transaction waits for you`,
        message: unlocked ? `${what(w.row, s.safe)}. Open Winterlock to review it.` : 'Unlock Winterlock to see it.',
      })
      .catch((e) => console.error(e))
}

/** A click on a notification opens the side panel where the browser allows it. The open is asked
 * for first, inside the click (Chrome and Firefox open their panel only on the person's action). */
function onNotice(id) {
  if (!id.startsWith(NOTICE)) return
  const win = Number(id.slice(NOTICE.length).split('|')[0])
  if (firefox) browser.sidebarAction.open().catch(() => {})
  else if (win) chrome.sidePanel.open({ windowId: win }).catch(() => {})
  Promise.resolve(api.notifications.clear(id)).catch(() => {})
}
let noticing = false
function listenToNotices() {
  if (noticing || !api.notifications?.onClicked) return
  noticing = true
  api.notifications.onClicked.addListener(onNotice)
}
listenToNotices()
// notifications allowed later, from Settings: listened to from then on
api.permissions?.onAdded?.addListener(listenToNotices)

// the panel's word (src/lib/waiting-badge.ts): what to watch, a profile's watch gone (its keys
// deleted), what a read of an account's queues found; only the extension's own pages say so, not a
// content script. What to watch is written or deleted at once, in the order sent, not after a check
// under way (saveSeen); the reply comes once it is counted, and the panel doesn't wait for it
api.runtime.onMessage.addListener((m, sender, reply) => {
  if (m?.type !== WAIT_MESSAGE || !String(sender?.url ?? '').startsWith(api.runtime.getURL(''))) return
  const db = String(m.db)
  const written = (m.forget ? drop([WATCH + db, SEEN + db]) : m.watch ? put({ [WATCH + db]: m.watch }) : Promise.resolve()).catch((e) => console.error(e))
  serial(async () => {
    await written
    if (m.read) await applyRead(db, m.read)
    await plan()
  }).then(() => reply({ ok: true }))
  return true
})
// the badge and the alarm after the browser starts or the extension is installed or updated
api.runtime.onStartup?.addListener(() => serial(plan))
api.runtime.onInstalled?.addListener(() => serial(plan))
