// The count on the extension's toolbar icon of what waits for this browser's signer, and the
// notifications (#172): extension/background.js with a fake chrome API and the queues' stand-ins,
// src/lib/waiting-badge.ts's watch list, the panel's reads that feed it (lib/flows.ts, queue), and
// Settings' switch with the browser's permission; what the background keeps, in its own IndexedDB
// database; the panel's words while a check waits on a queue. No network.

import { IDBFactory } from 'fake-indexeddb'
import { type Address, getAddress, toHex } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { readFileSync } from 'node:fs'
import { updateSafe } from '../src/lib/admin-join'
import { CHAINS } from '../src/lib/chains'
import { openDb, putSetting, writeStrict } from '../src/lib/db'
import { queue, safeTxHash } from '../src/lib/flows'
import { hideEntry } from '../src/lib/queue-hidden'
import { fromService, safeTx, toService } from '../src/lib/safe'
import type { ServiceTx } from '../src/lib/service'
import { SAFE_SERVICE_ID, SERVICES, setServiceOn } from '../src/lib/services'
import { deleteEverything } from '../src/lib/vault'
import { WAITING_EVERY, askNotifications, forgetWatch, noteRead, notifyOn, setNotify, syncWatch, waitingForYou, waitingKey, watchList } from '../src/lib/waiting-badge'
import { ChainStandIn, safeTxHashOf, stubNetwork } from './chain-stand-in'
import { backgroundKept as kept, directCore, freshDb } from './helpers'
import { QueueStandIn, RelayerStandIn } from './queue-stand-in'

const CHAIN = CHAINS[0].id
const SERVICE = CHAINS[0].service!
const RELAYER_Q = `https://relayer.test/queue/${CHAIN}/api`
const ME = getAddress('0x00000000000000000000000000000000000000e1')
const CO = getAddress('0x00000000000000000000000000000000000000c0')
const SAFE_A = getAddress('0x00000000000000000000000000000000000005a1')
const SAFE_B = getAddress('0x00000000000000000000000000000000000005b2')
const TO = getAddress('0x00000000000000000000000000000000000000b0')
const EXT = 'chrome-extension://winterlock/'
const MIN = 60_000

let n = 0
/** A queue's row at `nonce` for `safe`, with confirmations by `signers`, listed under the SafeTx
 * hash of its fields (each row's safeTxGas its own, so no two rows hash alike). */
function row(safe: Address, nonce: number, more: { signers?: Address[]; executed?: boolean; value?: bigint; data?: string; to?: Address } = {}): ServiceTx {
  const fields = {
    safe,
    to: more.to ?? TO,
    value: String(more.value ?? 10n ** 16n),
    data: (more.data ?? null) as ServiceTx['data'],
    operation: 0,
    safeTxGas: String(++n),
    baseGas: '0',
    gasPrice: '0',
    gasToken: '0x0000000000000000000000000000000000000000' as Address,
    refundReceiver: '0x0000000000000000000000000000000000000000' as Address,
    nonce: String(nonce),
  }
  return {
    ...fields,
    safeTxHash: safeTxHashOf(CHAIN, safe, fromService(fields)),
    isExecuted: !!more.executed,
    confirmations: (more.signers ?? []).map((owner) => ({ owner, signature: '0x' as const })),
  }
}

/** A storage area as the browser's, in memory. */
function area() {
  const data: Record<string, any> = {}
  const pick = (keys: string | string[] | null) => (keys === null ? Object.keys(data) : typeof keys === 'string' ? [keys] : keys)
  return {
    data,
    async get(keys: string | string[] | null) {
      return structuredClone(Object.fromEntries(pick(keys).filter((k) => k in data).map((k) => [k, data[k]])))
    },
    async set(o: Record<string, unknown>) {
      Object.assign(data, structuredClone(o))
    },
    async remove(keys: string | string[]) {
      for (const k of pick(keys)) delete data[k]
    },
  }
}

/** The extension's APIs as the background and the panel see them, recording what they're asked. */
function fakeChrome(granted = true) {
  const local = area()
  const session = area()
  const alarms = new Map<string, any>()
  const on: { alarm?: (a: { name: string }) => any; messages: ((m: any, s: any, r: (x: unknown) => void) => any)[]; click?: (id: string) => void; startup?: () => void } = { messages: [] }
  const badge: { text?: string; color?: string; ink?: string; title?: string } = {}
  const notes: { id: string; title: string; message: string }[] = []
  const cleared: string[] = []
  const opened: number[] = []
  const permissions = { granted: false, asked: 0, removed: 0 }
  const sent: any[] = []
  const chrome = {
    storage: { local, session, onChanged: { addListener() {} } },
    alarms: {
      async get(name: string) {
        return alarms.get(name)
      },
      async create(name: string, info: any) {
        alarms.set(name, info)
      },
      async clear(name: string) {
        return alarms.delete(name)
      },
      onAlarm: { addListener: (f: any) => (on.alarm = f) },
    },
    action: {
      async setBadgeText(o: { text: string }) {
        badge.text = o.text
      },
      async setBadgeBackgroundColor(o: { color: string }) {
        badge.color = o.color
      },
      async setBadgeTextColor(o: { color: string }) {
        badge.ink = o.color
      },
      async setTitle(o: { title: string }) {
        badge.title = o.title
      },
    },
    notifications: {
      async create(id: string, o: { title: string; message: string }) {
        notes.push({ id, title: o.title, message: o.message })
      },
      async clear(id: string) {
        cleared.push(id)
      },
      onClicked: { addListener: (f: any) => (on.click = f) },
    },
    permissions: {
      async contains() {
        return permissions.granted
      },
      async request() {
        permissions.asked++
        permissions.granted = granted
        return granted
      },
      async remove() {
        permissions.removed++
        permissions.granted = false
        return true
      },
      onAdded: { addListener() {} },
    },
    runtime: {
      getURL: (p: string) => EXT + p,
      onMessage: { addListener: (f: any) => on.messages.push(f) },
      onStartup: { addListener: (f: any) => (on.startup = f) },
      onInstalled: { addListener() {} },
      // the panel's message reaches the background's listeners, from the extension's own page
      sendMessage: (m: unknown) =>
        new Promise((ok) => {
          sent.push(m)
          let waits = false
          for (const f of on.messages) if (f(m, { url: `${EXT}index.html` }, ok) === true) waits = true
          if (!waits) ok(undefined)
        }),
    },
    sidePanel: {
      async setPanelBehavior() {},
      async open(o: { windowId: number }) {
        opened.push(o.windowId)
      },
    },
    windows: {
      async getLastFocused() {
        return { id: 7 }
      },
    },
  }
  return { chrome, local, session, alarms, on, badge, notes, cleared, opened, permissions, sent }
}

/** background.js started afresh with the fake, and an IndexedDB of its own. */
async function boot(f = fakeChrome()) {
  vi.resetModules()
  vi.stubGlobal('chrome', f.chrome)
  vi.stubGlobal('indexedDB', new IDBFactory())
  // @ts-expect-error: a plain script of the extension, without types
  await import('../extension/background.js')
  return f
}

type Fake = ReturnType<typeof fakeChrome>
/** The panel's word to the background, awaited. */
const say = (f: Fake, m: unknown) => f.chrome.runtime.sendMessage(m)
/** The panel hands the background what to watch for a profile, as syncWatch does. */
const hand = (f: Fake, db: string, watch: unknown) => say(f, { type: 'winterlock:waiting', db, watch })
const tick = (f: Fake) => f.on.alarm!({ name: 'winterlock-waiting' })
const watched = (safe: Address, name: string, more: { hidden?: string[]; queues?: string[] } = {}) => ({ chain: CHAIN, safe, name, queues: more.queues ?? [RELAYER_Q, SERVICE], hidden: more.hidden ?? [] })
/** What the panel read of a Safe: its nonce and signers on the chain, and the queues' rows. */
const read = (safe: Address, nonce: number, rows: ServiceTx[], owners: Address[] = [ME, CO]) => ({ chain: CHAIN, safe, nonce, owners, rows })

/** Two queues at the services' bases, listing what a test puts there. */
function queues() {
  const relayer = new QueueStandIn({ kind: 'relayer', base: RELAYER_Q })
  const service = new QueueStandIn({ kind: 'service', base: SERVICE })
  stubNetwork(relayer, service)
  return { relayer, service }
}

const at = (t: number) => vi.setSystemTime(t)
const T0 = Date.UTC(2026, 11, 14, 12)

describe('background.js: the count on the toolbar icon', () => {
  afterEach(() => {
    vi.useRealTimers()
    vi.unstubAllGlobals()
  })

  it('counts what waits for this signer across accounts and profiles, from the panel’s reads and then the queues every 5 minutes', async () => {
    vi.useFakeTimers({ toFake: ['Date'] })
    at(T0)
    const f = await boot()
    const { relayer, service } = queues()
    const hidden = row(SAFE_A, 4)
    const mine = row(SAFE_A, 4, { signers: [CO, ME] })
    const theirs = row(SAFE_A, 5, { signers: [CO] })
    await hand(f, 'winterlock', { on: true, notify: false, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury', { hidden: [hidden.safeTxHash] }), watched(SAFE_B, 'Winterlock Wallet')] })
    // another profile, Safe's service off there: neither read nor counted
    await hand(f, 'second', { on: false, notify: false, owner: CO.toLowerCase(), safes: [watched(SAFE_B, 'Safe 0x0000…0005b2')] })
    // the panel read both of the first profile's Safes: what it found counts at once (the entries
    // hidden here come with it, from the watch list, as syncWatch sends them)
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: { ...read(SAFE_A, 4, [hidden, mine, theirs]), hidden: [hidden.safeTxHash] } })
    expect(f.badge).toMatchObject({ text: '1', color: '#F0A23A', ink: '#1D243B', title: 'Open Winterlock: 1 transaction waits for your signature' })
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: read(SAFE_B, 0, []) })
    await say(f, { type: 'winterlock:waiting', db: 'second', read: read(SAFE_B, 0, [row(SAFE_B, 0)], [CO]) })
    expect(f.badge.text).toBe('1')
    // the alarm, every 5 minutes while a profile is watched
    expect(f.alarms.get('winterlock-waiting')).toEqual({ periodInMinutes: WAITING_EVERY })

    // meanwhile: a co-signer proposes at Safe A's nonce 5 on Safe's service only, another listed at
    // both queues with this signer's confirmation at one of them; on Safe B, one at the relayer
    const proposed = row(SAFE_A, 5)
    const signedAtOne = row(SAFE_A, 6, { signers: [CO] })
    service.put(hidden, mine, theirs, proposed, signedAtOne)
    relayer.put(hidden, mine, theirs, { ...signedAtOne, confirmations: [{ owner: ME, signature: '0x' }] })
    relayer.put(row(SAFE_B, 0))
    // a check within 4 minutes of a read asks nothing
    at(T0 + 3 * MIN)
    await tick(f)
    expect(relayer.reads.length + service.reads.length).toBe(0)
    at(T0 + 5 * MIN)
    await tick(f)
    expect(f.badge.text).toBe('3')
    expect(f.badge.title).toBe('Open Winterlock: 3 transactions wait for your signature')
    // the same request the panel's inRange makes, at each queue, from the nonce the panel read
    expect(service.reads).toContain(`/v2/safes/${SAFE_A}/multisig-transactions/?nonce__gte=4&nonce__lt=104&limit=100&ordering=nonce`)
    expect(relayer.reads.filter((r) => r.includes(SAFE_B))).toEqual([`/v2/safes/${SAFE_B}/multisig-transactions/?nonce__gte=0&nonce__lt=100&limit=100&ordering=nonce`])
    // the profile with Safe's service off: nothing asked
    expect((await kept())['winterlock-waited:second']).toMatchObject({ [`${CHAIN}:${SAFE_B.toLowerCase()}`]: { waiting: [expect.any(String)] } })

    // nonce 4 executed (the other one there lost its nonce), and this signer confirmed nonce 5's
    // proposal: what waits is one on Safe A, and Safe B's
    service.put({ ...mine, isExecuted: true }, { ...proposed, confirmations: [{ owner: ME, signature: '0x' }] })
    at(T0 + 10 * MIN)
    await tick(f)
    expect(f.badge.text).toBe('2')
    expect((await kept())['winterlock-waited:winterlock'][`${CHAIN}:${SAFE_A.toLowerCase()}`]).toMatchObject({ nonce: 5, waiting: [theirs.safeTxHash.toLowerCase()] })
    // the next check asks from there
    at(T0 + 15 * MIN)
    await tick(f)
    expect(service.reads.at(-2)).toContain('nonce__gte=5&nonce__lt=105')
    expect(f.notes).toEqual([])
    // all of it in the background's own database, none in storage.local, which content scripts reach
    expect(Object.keys(await kept()).sort()).toEqual(['winterlock-waited:second', 'winterlock-waited:winterlock', 'winterlock-waiting-away', 'winterlock-waiting:second', 'winterlock-waiting:winterlock'])
    expect(f.local.data).toEqual({})
  })

  it('counts only what still needs a signature, as Activity’s To sign: a transaction its signers have signed to the threshold waits for no one; a confirmation from outside the signers doesn’t count toward it', async () => {
    vi.useFakeTimers({ toFake: ['Date'] })
    at(T0)
    const f = await boot()
    const { relayer } = queues()
    const X = getAddress('0x00000000000000000000000000000000000000d0')
    const OUTSIDER = getAddress('0x00000000000000000000000000000000000000ee')
    const oneOfTwo = row(SAFE_A, 4, { signers: [CO] })
    const twoOfTwo = row(SAFE_A, 5, { signers: [CO, X] })
    const outsider = row(SAFE_A, 6, { signers: [CO, OUTSIDER] })
    await hand(f, 'winterlock', { on: true, notify: false, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury'), watched(SAFE_B, 'Other')] })
    // the panel's read, with the Safe's signers and threshold on the chain (2 of 3)
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: { ...read(SAFE_A, 4, [oneOfTwo, twoOfTwo, outsider], [ME, CO, X]), threshold: 2 } })
    expect(f.badge.text).toBe('2')
    const A = `${CHAIN}:${SAFE_A.toLowerCase()}`
    expect((await kept())['winterlock-waited:winterlock'][A]).toMatchObject({ waiting: [oneOfTwo.safeTxHash, outsider.safeTxHash], threshold: 2, owners: [ME, CO, X].map((a) => a.toLowerCase()) })
    // the check 5 minutes on, with the threshold and signers the panel read: the first gets X's
    // signature, and is fully signed
    relayer.put({ ...oneOfTwo, confirmations: [...oneOfTwo.confirmations!, { owner: X, signature: '0x' }] }, twoOfTwo, outsider)
    at(T0 + 5 * MIN)
    await tick(f)
    expect(f.badge.text).toBe('1')
    expect((await kept())['winterlock-waited:winterlock'][A]).toMatchObject({ waiting: [outsider.safeTxHash], threshold: 2 })
    // a read without the threshold: the one the queue lists with the transaction
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: read(SAFE_B, 0, [{ ...row(SAFE_B, 0, { signers: [CO] }), confirmationsRequired: 1 }, { ...row(SAFE_B, 1, { signers: [CO] }), confirmationsRequired: 2 }], [ME, CO]) })
    expect(f.badge.text).toBe('2')
  })

  it('counts only a transaction whose listed fields hash to its SafeTx hash, as Activity’s To sign: a forged or broken one isn’t counted and doesn’t move the nonce; a real one is (#263)', async () => {
    vi.useFakeTimers({ toFake: ['Date'] })
    at(T0)
    const f = await boot()
    const { relayer, service } = queues()
    f.session.data['winterlock-vault:winterlock'] = 'the key'
    const real = row(SAFE_A, 4, { signers: [CO] })
    // listed under the hash of other fields: another recipient than the one it was proposed with
    const forged = { ...row(SAFE_A, 5, { signers: [CO] }), to: getAddress('0x00000000000000000000000000000000000000ba') }
    // fields that make no SafeTx
    const broken = { ...row(SAFE_A, 6), operation: 2 }
    // an execution listed with fields that don't hash: what waits before it stays
    const executed = { ...row(SAFE_A, 9, { executed: true }), value: '1' }
    await hand(f, 'winterlock', { on: true, notify: true, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury')] })
    const A = `${CHAIN}:${SAFE_A.toLowerCase()}`
    // the panel's read
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: read(SAFE_A, 4, [real, forged, broken, executed]) })
    expect(f.badge.text).toBe('1')
    expect((await kept())['winterlock-waited:winterlock'][A]).toMatchObject({ nonce: 4, waiting: [real.safeTxHash.toLowerCase()] })
    // the check 5 minutes on, the queues listing the same; and a new one that the relayer's queue
    // lists with other fields than Safe's service under its hash: counted once, told by the fields
    // that hash
    const both = row(SAFE_A, 7, { signers: [CO] })
    relayer.put(real, forged, broken, executed, { ...both, value: '1' })
    service.put(both)
    at(T0 + 5 * MIN)
    await tick(f)
    expect(f.badge.text).toBe('2')
    expect((await kept())['winterlock-waited:winterlock'][A]).toMatchObject({ nonce: 4, waiting: [real.safeTxHash, both.safeTxHash].map((h) => h.toLowerCase()) })
    expect(f.notes.map((x) => x.message)).toEqual(['Send 0.01 ETH to 0x000000…0000B0. Open Winterlock to review it.'])
  })

  it('hashes a listing as the panel does (the core’s SafeTx hash), whatever its fields: under another Safe’s or network’s hash it isn’t counted (#263)', async () => {
    const core = directCore()
    const f = await boot()
    queues()
    const bytes = (len: number) => toHex(new Uint8Array(len).map((_, i) => i * 7 + len))
    const txs = [
      safeTx({ to: TO, nonce: 0n }),
      safeTx({ to: TO, nonce: 1n, value: 2n ** 256n - 1n, data: '0x01' }),
      // data on each side of Keccak's 136-byte block
      ...[31, 32, 135, 136, 137, 300].map((len, i) => safeTx({ to: TO, nonce: BigInt(2 + i), data: bytes(len), operation: 1 })),
      safeTx({ to: SAFE_A, nonce: 1_000_000n, safeTxGas: 123_456n, baseGas: 7_890n, gasPrice: 10n ** 9n, gasToken: getAddress('0x000000000000000000000000000000000000dead'), refundReceiver: CO }),
    ]
    const listed = (tx: (typeof txs)[number], hash: string) => ({ ...toService(tx), safe: SAFE_A, safeTxHash: hash, isExecuted: false, confirmations: [] })
    const rows = []
    for (const tx of txs) {
      rows.push(listed(tx, await safeTxHash(core, CHAIN, SAFE_A, tx)))
      rows.push(listed(tx, await safeTxHash(core, CHAIN, SAFE_B, tx)))
      rows.push(listed(tx, await safeTxHash(core, 1, SAFE_A, tx)))
    }
    await hand(f, 'winterlock', { on: true, notify: false, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury')] })
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: read(SAFE_A, 0, rows as ServiceTx[]) })
    expect((await kept())['winterlock-waited:winterlock'][`${CHAIN}:${SAFE_A.toLowerCase()}`].waiting).toEqual(rows.filter((_, i) => i % 3 === 0).map((r) => r.safeTxHash.toLowerCase()))
    expect(f.badge.text).toBe(String(txs.length))
  })

  it('no account, or Safe’s service off: no alarm, no requests, an empty badge', async () => {
    const f = await boot()
    const { relayer, service } = queues()
    await hand(f, 'winterlock', { on: true, notify: false, owner: ME.toLowerCase(), safes: [] })
    expect(f.alarms.size).toBe(0)
    expect(f.badge).toMatchObject({ text: '', title: 'Open Winterlock' })
    await hand(f, 'winterlock', { on: true, notify: false, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury')] })
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: read(SAFE_A, 0, [row(SAFE_A, 0)]) })
    expect(f.alarms.has('winterlock-waiting')).toBe(true)
    expect(f.badge.text).toBe('1')
    // switched off: the alarm goes and the count with it
    await hand(f, 'winterlock', { on: false, notify: false, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury')] })
    expect(f.alarms.size).toBe(0)
    expect(f.badge.text).toBe('')
    await tick(f)
    expect(relayer.reads.length + service.reads.length).toBe(0)
    // a content script's word isn't taken: not what to watch (a queue of its choosing, a name to
    // show), not a read, not a profile's watch gone
    const evil = { on: true, notify: true, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Open evil.example now', { queues: ['https://evil.example/api'] })] }
    const before = await kept()
    for (const m of [{ db: 'evil', watch: evil }, { db: 'winterlock', watch: evil }, { db: 'winterlock', read: read(SAFE_A, 0, [row(SAFE_A, 0)]) }, { db: 'winterlock', forget: true }])
      for (const l of f.on.messages) l({ type: 'winterlock:waiting', ...m }, { url: 'https://evil.example/', tab: { id: 1 } }, () => {})
    await say(f, { type: 'winterlock:waiting', db: 'winterlock' })
    expect(await kept()).toEqual(before)
    expect(f.alarms.size).toBe(0)
  })

  it('a Safe this signer isn’t a signer of, or one the panel hasn’t read: nothing waits there, nothing is asked', async () => {
    vi.useFakeTimers({ toFake: ['Date'] })
    at(T0)
    const f = await boot()
    const { relayer, service } = queues()
    service.put(row(SAFE_A, 0), row(SAFE_B, 0))
    await hand(f, 'winterlock', { on: true, notify: false, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury'), watched(SAFE_B, 'Other')] })
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: read(SAFE_A, 0, [row(SAFE_A, 0)], [CO]) })
    expect(f.badge.text).toBe('')
    at(T0 + 5 * MIN)
    await tick(f)
    expect(f.badge.text).toBe('')
    expect(relayer.reads.length + service.reads.length).toBe(0)
  })

  it('a queue that fails is left alone 10, 20, 40 minutes, then an hour, or its Retry-After; the count stays meanwhile', async () => {
    vi.useFakeTimers({ toFake: ['Date'] })
    at(T0)
    const f = await boot()
    const { relayer, service } = queues()
    await hand(f, 'winterlock', { on: true, notify: false, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury')] })
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: read(SAFE_A, 0, [row(SAFE_A, 0)]) })
    expect(f.badge.text).toBe('1')
    relayer.down = true
    service.failReads = 503
    const asked = () => relayer.reads.length + service.reads.length
    let t = T0 + 5 * MIN
    at(t)
    await tick(f)
    expect(service.reads.length).toBe(1)
    expect(f.badge.text).toBe('1')
    expect((await kept())['winterlock-waiting-away']).toEqual({ [RELAYER_Q]: { fails: 1, until: t + 10 * MIN }, [SERVICE]: { fails: 1, until: t + 10 * MIN } })
    // each check 5 minutes on: asked again only once its time has come, each time twice as late
    const checks: number[] = []
    for (let i = 0; i < 40; i++) {
      const before = service.reads.length
      t += 5 * MIN
      at(t)
      await tick(f)
      if (service.reads.length > before) checks.push((t - T0) / MIN)
    }
    expect(checks).toEqual([15, 35, 75, 135, 195])
    expect((await kept())['winterlock-waiting-away'][SERVICE].fails).toBe(6)
    expect(f.badge.text).toBe('1')
    // a Retry-After longer than its turn is kept, an hour at most
    service.failReads = undefined
    service.intercept = (method) => (method === 'GET' ? new Response('{}', { status: 429, headers: { 'Retry-After': '7200' } }) : undefined)
    relayer.down = false
    t += 60 * MIN
    at(t)
    await tick(f)
    expect((await kept())['winterlock-waiting-away'][SERVICE]).toEqual({ fails: 7, until: t + 60 * MIN })
    // the relayer's queue answered: its time is forgotten, and the count is what it lists
    expect((await kept())['winterlock-waiting-away'][RELAYER_Q]).toBeUndefined()
    expect(f.badge.text).toBe('')
    // answering again: forgotten too
    service.intercept = undefined
    service.put(row(SAFE_A, 0))
    t += 60 * MIN
    at(t)
    await tick(f)
    expect((await kept())['winterlock-waiting-away']).toEqual({})
    expect(f.badge.text).toBe('1')
    expect(asked()).toBeGreaterThan(0)
  })

  it('a queue that doesn’t answer within 20 seconds counts as one that failed, so a check ends', async () => {
    vi.useFakeTimers({ toFake: ['Date'] })
    at(T0)
    const f = await boot()
    queues()
    await hand(f, 'winterlock', { on: true, notify: false, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury')] })
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: read(SAFE_A, 0, [row(SAFE_A, 0)]) })
    // each request's time limit, and queues that answer nothing until a request is given up
    const limits: { ms: number; c: AbortController }[] = []
    const timeout = vi.spyOn(AbortSignal, 'timeout').mockImplementation((ms) => {
      const c = new AbortController()
      limits.push({ ms, c })
      return c.signal
    })
    vi.stubGlobal('fetch', (_u: string, init: RequestInit) => new Promise((_ok, no) => init.signal!.addEventListener('abort', () => no(init.signal!.reason))))
    const t = T0 + 5 * MIN
    at(t)
    let done = false
    const checking = tick(f).then(() => (done = true))
    // (vi.waitFor would move the faked clock)
    for (let i = 0; limits.length < 2 && i < 200; i++) await new Promise((r) => setTimeout(r, 5))
    expect(limits.map((x) => x.ms)).toEqual([20_000, 20_000])
    expect(done).toBe(false)
    for (const x of limits) x.c.abort(new DOMException('The operation timed out.', 'TimeoutError'))
    await checking
    expect((await kept())['winterlock-waiting-away']).toEqual({ [RELAYER_Q]: { fails: 1, until: t + 10 * MIN }, [SERVICE]: { fails: 1, until: t + 10 * MIN } })
    expect(f.badge.text).toBe('1')
    timeout.mockRestore()
  })
})

describe('background.js: a notification for each new waiting transaction', () => {
  afterEach(() => {
    vi.useRealTimers()
    vi.unstubAllGlobals()
  })

  it('once each, naming the account; what it does only while unlocked; a click opens the side panel', async () => {
    vi.useFakeTimers({ toFake: ['Date'] })
    at(T0)
    const f = await boot()
    const { service } = queues()
    const seen = row(SAFE_A, 3)
    await hand(f, 'winterlock', { on: true, notify: true, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury', { queues: [SERVICE] })] })
    await say(f, { type: 'winterlock:waiting', db: 'winterlock', read: read(SAFE_A, 3, [seen]) })
    // what the panel showed isn't told
    service.put(seen)
    at(T0 + 5 * MIN)
    await tick(f)
    expect(f.notes).toEqual([])

    // locked (no key in storage.session): the account's name and that one waits
    const send = row(SAFE_A, 4, { signers: [CO], value: 5n * 10n ** 17n })
    service.put(send)
    at(T0 + 10 * MIN)
    await tick(f)
    expect(f.notes).toEqual([{ id: `winterlock-waiting|7|${send.safeTxHash}`, title: 'Treasury: a transaction waits for you', message: 'Unlock Winterlock to see it.' }])
    // not told again at the next check
    at(T0 + 15 * MIN)
    await tick(f)
    expect(f.notes.length).toBe(1)

    // unlocked: what each one does, in a few words
    f.session.data['winterlock-vault:winterlock'] = 'the key'
    const token = row(SAFE_A, 5, { to: getAddress('0x0000000000000000000000000000000000000c01'), value: 0n, data: `0xa9059cbb${TO.slice(2).toLowerCase().padStart(64, '0')}${'1'.padStart(64, '0')}` })
    const cancel = row(SAFE_A, 5, { to: SAFE_A, value: 0n })
    const add = row(SAFE_A, 6, { to: SAFE_A, value: 0n, data: `0x0d582f13${'0'.repeat(128)}` })
    service.put(token, cancel, add)
    at(T0 + 20 * MIN)
    await tick(f)
    expect(f.notes.slice(1).map((x) => x.message)).toEqual([
      'Send tokens to 0x000000…0000b0. Open Winterlock to review it.',
      'Cancel at nonce 5. Open Winterlock to review it.',
      'Add a signer. Open Winterlock to review it.',
    ])
    expect(f.badge.text).toBe('5')

    // the click: the side panel in the window the notification was shown in
    f.on.click!(f.notes[0].id)
    expect(f.opened).toEqual([7])
    expect(f.cleared).toEqual([f.notes[0].id])

    // switched off: nothing told
    await hand(f, 'winterlock', { on: true, notify: false, owner: ME.toLowerCase(), safes: [watched(SAFE_A, 'Treasury', { queues: [SERVICE] })] })
    service.put(row(SAFE_A, 7))
    at(T0 + 25 * MIN)
    await tick(f)
    expect(f.notes.length).toBe(4)
    expect(f.badge.text).toBe('6')
  })
})

describe('the panel’s side (lib/waiting-badge.ts)', () => {
  afterEach(() => {
    vi.useRealTimers()
    vi.unstubAllGlobals()
  })

  /** Each profile's IndexedDB, for a second window's connection to it. */
  const factories = new WeakMap<IDBDatabase, IDBFactory>()
  /** A profile with this browser's signer and three Safes, one hidden from the switcher. */
  async function profile() {
    const { db, factory } = await freshDb()
    factories.set(db, factory)
    await writeStrict(db, 'device', [{ id: 'this', kind: 'admin', owner: ME }])
    await putSetting(db, 'adminSafes', [
      { chain: CHAIN, safe: SAFE_A, at: 1, name: 'Treasury' },
      { chain: CHAIN, safe: SAFE_B, at: 2, solo: true },
      { chain: CHAIN, safe: getAddress('0x00000000000000000000000000000000000005c3'), at: 3, hidden: true },
      { chain: 1, safe: SAFE_A, at: 4 },
    ])
    return db
  }

  it('the watch list: the signer, the Safes in the switcher with their names, the queues the panel reads, the entries hidden here', async () => {
    const chain = new ChainStandIn({ chainId: CHAIN })
    const r = new RelayerStandIn({ chain })
    stubNetwork(chain, r)
    const db = await profile()
    await putSetting(db, 'relayer', r.url)
    const forged = row(SAFE_A, 0)
    await hideEntry(db, CHAIN, SAFE_A, { hashOk: false, hash: forged.safeTxHash, service: forged, confirmations: 0, signatures: [] })
    expect(await watchList(db)).toEqual({
      on: true,
      notify: false,
      owner: ME.toLowerCase(),
      safes: [
        { chain: CHAIN, safe: SAFE_A, name: 'Treasury', queues: [`${r.url}/queue/${CHAIN}/api`, SERVICE], hidden: [forged.safeTxHash.toLowerCase()] },
        { chain: CHAIN, safe: SAFE_B, name: 'Winterlock Wallet', queues: [`${r.url}/queue/${CHAIN}/api`, SERVICE], hidden: [] },
      ],
    })
    // Safe's service off: the relayer's queue only (and the background reads nothing)
    await setServiceOn(db, SAFE_SERVICE_ID, false)
    expect((await watchList(db)).safes[0].queues).toEqual([`${r.url}/queue/${CHAIN}/api`])
    expect((await watchList(db)).on).toBe(false)
  })

  it('in the web app: nothing is written or sent', async () => {
    const db = await profile()
    const f = fakeChrome()
    vi.stubGlobal('chrome', f.chrome)
    noteRead(db, CHAIN, SAFE_A, 0, [ME], [row(SAFE_A, 0)])
    await syncWatch(db)
    await forgetWatch(db)
    expect([f.local.data, f.sent]).toEqual([{}, []])
  })

  it('the panel’s queue read reaches the badge; deleting the keys forgets the watch', async () => {
    const core = directCore()
    const chain = new ChainStandIn({ chainId: CHAIN })
    chain.addSafe({ address: SAFE_A, owners: [ME, CO], threshold: 2, nonce: 4 })
    const r = new RelayerStandIn({ chain })
    const s = new QueueStandIn({ kind: 'service', base: SERVICE, chain })
    stubNetwork(chain, r, s)
    const db = await profile()
    await putSetting(db, `rpc:${CHAIN}`, chain.rpcUrl)
    await putSetting(db, 'relayer', r.url)
    s.put(row(SAFE_A, 4, { signers: [CO] }), row(SAFE_A, 5, { signers: [ME] }))
    vi.stubGlobal('location', { protocol: 'chrome-extension:' })
    const f = await boot()
    const { items } = await queue({ db, core }, null, CHAIN, SAFE_A, 4)
    expect(items.length).toBe(2)
    await vi.waitFor(() => expect(f.badge.text).toBe('1'))
    expect((await kept())[`winterlock-waiting:${db.name}`].safes.length).toBe(2)
    expect(f.alarms.has('winterlock-waiting')).toBe(true)
    await forgetWatch(db)
    await vi.waitFor(() => expect(f.badge.text).toBe(''))
    expect(await kept()).toEqual({})
    expect(f.alarms.size).toBe(0)
    expect(f.local.data).toEqual({})
  })

  it('the panel reads back what the background counted, by account, for the switcher’s marks; none before it counted, none while Safe’s service is off, and its database is left for it to make', async () => {
    const db = await profile()
    await putSetting(db, 'relayer', 'https://relayer.test')
    vi.stubGlobal('location', { protocol: 'chrome-extension:' })
    const f = await boot()
    queues()
    // nothing kept yet: none, and the read made no database the background would then find empty
    expect(await waitingForYou(db)).toEqual(new Map())
    expect(await indexedDB.databases()).toEqual([])
    // the panel's reads: on Safe A one waits for this signer (the other has its signature), on Safe B none
    noteRead(db, CHAIN, SAFE_A, 4, [ME, CO], [row(SAFE_A, 4, { signers: [CO] }), row(SAFE_A, 5, { signers: [ME] })])
    noteRead(db, CHAIN, SAFE_B, 0, [ME], [])
    await vi.waitFor(() => expect(f.badge.text).toBe('1'))
    await vi.waitFor(async () => expect(Object.keys((await kept())[`winterlock-waited:${db.name}`] ?? {}).length).toBe(2))
    expect(await waitingForYou(db)).toEqual(new Map([[waitingKey(CHAIN, SAFE_A), 1]]))
    expect(waitingKey(CHAIN, SAFE_A)).toBe(`${CHAIN}:${SAFE_A.toLowerCase()}`)
    // the web app has no background to ask
    vi.stubGlobal('location', { protocol: 'https:' })
    expect(await waitingForYou(db)).toEqual(new Map())
    vi.stubGlobal('location', { protocol: 'chrome-extension:' })
    // Safe's service off: the background watches nothing, and the toolbar icon counts nothing
    await setServiceOn(db, SAFE_SERVICE_ID, false)
    await syncWatch(db)
    await vi.waitFor(() => expect(f.badge.text).toBe(''))
    expect(await waitingForYou(db)).toEqual(new Map())
  })

  /** The profile in the extension with the background running, the relayer's queue and Safe's
   * service at the stand-ins' bases, notifications on, and the panel's read of each Safe at nonce 0
   * with nothing to sign; then every request for a Safe's queue waits until `release`, and the
   * relayer's terms (which the watch list reads) while `holdTerms` holds them. */
  async function watchedProfile() {
    vi.useFakeTimers({ toFake: ['Date'] })
    at(T0)
    const db = await profile()
    await putSetting(db, 'relayer', 'https://relayer.test')
    vi.stubGlobal('location', { protocol: 'chrome-extension:' })
    const f = await boot()
    const { service } = queues()
    expect(await askNotifications()).toBe(true)
    await setNotify(db, true)
    for (const safe of [SAFE_A, SAFE_B]) noteRead(db, CHAIN, safe, 0, [ME, CO], [])
    await vi.waitFor(async () => expect((await kept())[`winterlock-waiting:${db.name}`]).toMatchObject({ notify: true }))
    const W = `winterlock-waiting:${db.name}`
    const SEEN = `winterlock-waited:${db.name}`
    await vi.waitFor(async () => expect(Object.keys((await kept())[SEEN] ?? {}).length).toBe(2))
    let release!: () => void
    const gate = new Promise<void>((ok) => (release = ok))
    const real = globalThis.fetch
    const held: string[] = []
    const heldTerms: string[] = []
    let terms: Promise<void> | null = null
    vi.stubGlobal('fetch', async (u: string, init?: RequestInit) => {
      if (String(u).includes('/multisig-transactions/')) {
        held.push(String(u))
        await gate
      } else if (String(u).startsWith('https://relayer.test') && terms) {
        heldTerms.push(String(u))
        await terms
      }
      return real(u, init)
    })
    const holdTerms = () => {
      let go!: () => void
      terms = new Promise<void>((ok) => (go = ok))
      return () => {
        terms = null
        go()
      }
    }
    return { db, f, service, W, SEEN, held, heldTerms, release, holdTerms }
  }
  /** Whether `p` settles within a moment, while a check still waits on a queue. */
  const soon = (p: Promise<unknown>) => Promise.race([p.then(() => 'settled'), new Promise((r) => setTimeout(() => r('waits'), 300))])
  /** Waits for the check's first request, without moving the faked clock. */
  async function asking(held: string[]) {
    for (let i = 0; !held.length && i < 200; i++) await new Promise((r) => setTimeout(r, 5))
    expect(held.length).toBeGreaterThan(0)
  }

  it('“Delete everything” while a check waits on a queue: the watch and what was found go at once, the check keeps nothing and tells nothing; neither deleting nor Settings’ switch waits for the check', async () => {
    const { db, f, service, W, SEEN, held, release, holdTerms } = await watchedProfile()
    // a co-signer proposes on Safe A; the check is under way, its queues slow to answer
    service.put(row(SAFE_A, 0, { signers: [CO] }))
    at(T0 + 5 * MIN)
    let checked = false
    const checking = tick(f).then(() => (checked = true))
    await asking(held)
    // a watch list being read as the keys go, the relayer's terms slow to come (a queue read's)
    const releaseTerms = holdTerms()
    const late = syncWatch(db)
    // Settings' switch, and "Delete everything" (lib/vault.ts), both done while the check waits
    expect(await soon(setNotify(db, true))).toBe('settled')
    expect(await soon(forgetWatch(db))).toBe('settled')
    // the lists read before it aren't sent after it
    releaseTerms()
    await late
    await new Promise((r) => setTimeout(r, 20))
    expect(f.sent.slice(f.sent.findIndex((m) => m.forget)).filter((m) => m.watch)).toEqual([])
    // gone at once, not after the check
    for (let i = 0; i < 200 && W in (await kept()); i++) await new Promise((r) => setTimeout(r, 5))
    expect(Object.keys(await kept()).filter((k) => k === W || k === SEEN)).toEqual([])
    expect(checked).toBe(false)
    // the queues answer: nothing of the profile written back, no notification naming its account
    release()
    await checking
    expect(Object.keys(await kept())).toEqual(['winterlock-waiting-away'])
    expect(f.notes).toEqual([])
    // the alarm cleared once the line reaches the forget, after the check
    await vi.waitFor(() => expect([f.badge.text, f.alarms.size]).toEqual(['', 0]))
  })

  it('“Delete everything” in one window while another reads its watch list, the relayer’s terms slow to come: the list read before it isn’t sent after it, and the background reads nothing for the profile', async () => {
    const { db, f, W, SEEN, heldTerms, holdTerms } = await watchedProfile()
    // a second window: the panel's modules of its own, and its own connection to the profile
    vi.resetModules()
    const other = await import('../src/lib/waiting-badge')
    const db2 = await openDb(factories.get(db)!)
    // there, a watch list waits on the relayer's terms (lib/queues.ts, queuesFor)
    const releaseTerms = holdTerms()
    const late = other.syncWatch(db2)
    for (let i = 0; !heldTerms.length && i < 200; i++) await new Promise((r) => setTimeout(r, 5))
    expect(heldTerms.length).toBeGreaterThan(0)
    // here, "Delete everything" (lib/vault.ts): the watch and what was found go
    await deleteEverything(db)
    await vi.waitFor(async () => expect(Object.keys(await kept()).filter((k) => k === W || k === SEEN)).toEqual([]))
    // the terms come: the other window's list, read before the keys went, stays there
    releaseTerms()
    await late
    await new Promise((r) => setTimeout(r, 20))
    const forgot = f.sent.findIndex((m) => m.forget)
    expect(forgot).toBeGreaterThan(-1)
    expect(f.sent.slice(forgot).filter((m) => m.watch)).toEqual([])
    expect(Object.keys(await kept()).filter((k) => k === W || k === SEEN)).toEqual([])
    await vi.waitFor(() => expect([f.badge.text, f.alarms.size]).toEqual(['', 0]))
    // a list read after it, there, names no signer and no account
    await other.syncWatch(db2)
    await vi.waitFor(async () => expect((await kept())[W]).toMatchObject({ owner: null, safes: [] }))
    expect(f.alarms.size).toBe(0)
  })

  it('hiding or renaming a Safe in the switcher reaches the background: a hidden Safe isn’t read, counted or told, a renamed one is named as it is now, also by a check under way', async () => {
    const { db, f, service, W, held, release } = await watchedProfile()
    service.put(row(SAFE_A, 0, { signers: [CO] }), row(SAFE_B, 0, { signers: [CO] }))
    at(T0 + 5 * MIN)
    const checking = tick(f)
    await asking(held)
    // meanwhile, in the switcher: Safe A renamed, Safe B hidden (lib/account-menu.ts)
    await updateSafe(db, CHAIN, SAFE_A, { name: 'Ops' })
    await updateSafe(db, CHAIN, SAFE_B, { hidden: true })
    for (let i = 0; i < 200 && (await kept())[W].safes.length !== 1; i++) await new Promise((r) => setTimeout(r, 5))
    expect((await kept())[W].safes.map((s: { safe: string; name: string }) => [s.safe, s.name])).toEqual([[SAFE_A, 'Ops']])
    release()
    await checking
    // told under its name now; the hidden one neither told nor counted
    expect(f.notes.map((n) => n.title)).toEqual(['Ops: a transaction waits for you'])
    await vi.waitFor(() => expect(f.badge.text).toBe('1'))
    // the next check doesn't ask about the hidden Safe
    const before = service.reads.filter((r) => r.includes(SAFE_B)).length
    at(T0 + 10 * MIN)
    await tick(f)
    expect(service.reads.filter((r) => r.includes(SAFE_A)).length).toBeGreaterThan(1)
    expect(service.reads.filter((r) => r.includes(SAFE_B)).length).toBe(before)
    // shown again: watched again
    await updateSafe(db, CHAIN, SAFE_B, { hidden: undefined })
    for (let i = 0; i < 200 && (await kept())[W].safes.length !== 2; i++) await new Promise((r) => setTimeout(r, 5))
    expect((await kept())[W].safes.length).toBe(2)
    // choosing a Safe (when it was used) changes nothing the background is told
    const told = f.sent.length
    await updateSafe(db, CHAIN, SAFE_A, { used: Date.now() })
    await new Promise((r) => setTimeout(r, 20))
    expect(f.sent.length).toBe(told)
  })

  it('notifications: asked of the browser on turning on, kept only if it allows them, its permission given back on turning off', async () => {
    const db = await profile()
    vi.stubGlobal('location', { protocol: 'chrome-extension:' })
    let f = fakeChrome(false)
    vi.stubGlobal('chrome', f.chrome)
    expect(await askNotifications()).toBe(false)
    expect(f.permissions.asked).toBe(1)
    expect(await notifyOn(db)).toBe(false)

    f = fakeChrome(true)
    vi.stubGlobal('chrome', f.chrome)
    expect(await askNotifications()).toBe(true)
    await setNotify(db, true)
    expect(await notifyOn(db)).toBe(true)
    await vi.waitFor(() => expect(f.sent.at(-1)).toMatchObject({ type: 'winterlock:waiting', db: db.name, watch: { notify: true } }))
    // taken back in the browser's settings: off here too
    f.permissions.granted = false
    expect(await notifyOn(db)).toBe(false)
    f.permissions.granted = true
    await setNotify(db, false)
    expect(f.permissions.removed).toBe(1)
    expect(await notifyOn(db)).toBe(false)
    await vi.waitFor(() => expect(f.sent.at(-1)).toMatchObject({ type: 'winterlock:waiting', db: db.name, watch: { notify: false } }))
  })

  it('says how often in one place: Settings, the services, the privacy page and background.js', () => {
    const bg = readFileSync(new URL('../extension/background.js', import.meta.url), 'utf8')
    expect(bg).toContain(`const WAIT_EVERY = ${WAITING_EVERY}\n`)
    const safe = SERVICES.find((x) => x.id === SAFE_SERVICE_ID)!
    expect(safe.gets).toContain(`every ${WAITING_EVERY} minutes`)
    expect(safe.more.join(' ')).toContain(`every ${WAITING_EVERY} minutes`)
    expect(SERVICES.find((x) => x.id === 'relayer')!.more.join(' ')).toContain(`every ${WAITING_EVERY} minutes`)
    const page = readFileSync(new URL('../../extension/privacy/index.html', import.meta.url), 'utf8')
    expect(page.match(new RegExp(`every ${WAITING_EVERY} minutes`, 'g'))?.length).toBe(2)
    const manifest = JSON.parse(readFileSync(new URL('../extension/manifest.json', import.meta.url), 'utf8'))
    expect(manifest.optional_permissions).toEqual(['notifications'])
    expect(manifest.permissions).not.toContain('notifications')
  })
})
