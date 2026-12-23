// Our result screen over a flat payment (screens/flat-send.tsx, FlatResult), rendered into a small
// DOM (test/mini-dom.ts) with the result screen itself a stand-in that keeps the props it is given:
// each way flatPayment and the read after it can end, back to the review with why where the payment
// was never saved, and the screen's own check of a payment in its
// block every RECHECK_MS until the wallet records it, and its Transaction details once Activity lists
// it, opening that payment's details in the wallet (screens/wallet-shell.tsx, FlatDetail). Then the
// flat wallet's payment that waits as the waiting screen lists it (screens/safe-home.tsx): a
// transfer as the queue's are, its recipient named as theirs are, a site's call and a cancellation
// as what they are, never "Send 0 ETH".

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { getAddress } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import type { Sent } from '../src/screens/flat-send'
import type { PendingTransfer } from '../src/screens/wallet-send'
import { MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const F = vi.hoisted(() => ({
  readPendingFlat: vi.fn(),
  lastFlatOutcome: vi.fn(),
  resolveFlatPayment: vi.fn(),
  recordRecipient: vi.fn(),
  /** the address book */
  book: [] as { address: string; name: string }[],
  readFlatActivity: vi.fn(),
  /** the props of each render of the result screen, the last at the end */
  shown: [] as Record<string, unknown>[],
}))
const LOCAL = vi.hoisted(() => ({ chain: 11155111 }))

vi.mock('../src/lib/flat-owner', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-owner')>()),
  connectFlat: async () => LOCAL,
  readPendingFlat: F.readPendingFlat,
  lastFlatOutcome: F.lastFlatOutcome,
  resolveFlatPayment: F.resolveFlatPayment,
}))
vi.mock('../src/lib/flat-home', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-home')>()),
  readFlatActivity: F.readFlatActivity,
}))
vi.mock('../src/lib/recipient-book', async (orig) => ({
  ...(await orig<typeof import('../src/lib/recipient-book')>()),
  addressBook: async () => F.book,
  recordRecipient: F.recordRecipient,
}))
vi.mock('../src/screens/send-result', async (orig) => ({
  ...(await orig<typeof import('../src/screens/send-result')>()),
  SendResult: (p: Record<string, unknown>) => {
    F.shown.push(p)
    return null
  },
}))

const { FlatResult } = await import('../src/screens/flat-send')
const { RECHECK_MS } = await import('../src/screens/wallet-send')
const { AppContext } = await import('../src/app')
const { OwnWaitingContext, SafeScreen } = await import('../src/screens/safe-home')
const { SHELL_TEXTS, ownWaiting, walletRoutes } = await import('../src/screens/wallet-shell')
const { route } = await import('../src/screens/router')
const { detailPage, keepListed } = await import('../src/lib/activity')
const { openDb } = await import('../src/lib/db')

const CHAIN = 11155111
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const OWNER = getAddress('0x0000000000000000000000000000000000000a11')
const TO = getAddress('0x0000000000000000000000000000000000000b0b')
const TOKEN = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
const HASH = `0x${'ab'.repeat(32)}` as const
const TX = `0x${'cd'.repeat(32)}` as const
const WAITING = `/safe/${CHAIN}/${SAFE}/send/waiting`
const env = { db: {} as IDBDatabase, core: {} as never }
const own = { accounts: [], wallets: [] } as never

let doc: MiniDocument
let root: MiniElement
let location: { hash: string }
beforeEach(() => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  location = { hash: '' }
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', location)
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  vi.stubGlobal('fetch', async () => {
    throw new Error('offline')
  })
  root = doc.body.appendChild(doc.createElement('div'))
  F.shown.length = 0
  F.book = []
  for (const f of [F.readPendingFlat, F.lastFlatOutcome, F.resolveFlatPayment, F.recordRecipient, F.readFlatActivity]) f.mockReset()
  F.recordRecipient.mockResolvedValue(undefined)
  onUnsent.mockReset()
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.useRealTimers()
  vi.unstubAllGlobals()
})

/** Lets the screen's reads come back, and renders what they set. */
const settle = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))

/** The result screen over a payment of 0.001 ETH to TO whose run of flatPayment is `run`. */
async function result(run: Promise<unknown>, onItsWay: Promise<void> = new Promise(() => {}), saved: Promise<void> = Promise.resolve()) {
  run.catch(() => {})
  const sent = { review: { to: TO, amount: 10n ** 15n, decimals: 18, unit: 'ETH' }, flat: { quote: { hash: HASH } }, run, saved, onItsWay } as unknown as Sent
  // a screen of its own each time, as after each hold
  await act(() => render(null, root as never))
  await act(() => render(h(FlatResult, { env: env as never, sent, chain: CHAIN, safe: SAFE, home: `/safe/${CHAIN}/${SAFE}`, own, onAgain: () => {}, onUnsent }), root as never))
  for (let i = 0; i < 5; i++) await settle()
}
const onUnsent = vi.fn()
const last = () => F.shown[F.shown.length - 1]
/** The error line the screen shows under the result (ErrorLine), null where none. */
const error = () => (last().children as { props: { error?: string | null } }[])[1].props.error

describe('the result after the hold', () => {
  it('Sending while flatPayment runs', async () => {
    await result(new Promise(() => {}))
    expect(last()).toMatchObject({ phase: 'sending', hash: null, safeTxHash: HASH, onCheck: undefined })
  })

  it('Sent once the relayer has put it on its way, on its word alone: no hash, no details, nothing recorded; Paid only as the wallet records it', async () => {
    let way = () => {}
    let done = () => {}
    await result(new Promise<void>((r) => (done = r)), new Promise<void>((r) => (way = r)))
    expect(last()).toMatchObject({ phase: 'sending', relayed: true })
    way()
    await settle()
    expect(last()).toMatchObject({ phase: 'sent', hash: null, details: undefined, settling: undefined })
    expect(F.recordRecipient).not.toHaveBeenCalled()
    F.lastFlatOutcome.mockResolvedValue({ status: 'paid', hash: HASH, transaction: TX })
    done()
    for (let i = 0; i < 5; i++) await settle()
    expect(last()).toMatchObject({ phase: 'paid', hash: TX })
    expect(F.shown.filter((p, i) => p.phase === 'sent' && F.shown[i - 1]?.phase !== 'sent')).toHaveLength(1)
  })

  it('the relayer’s word that comes after the outcome changes nothing', async () => {
    let way = () => {}
    F.lastFlatOutcome.mockResolvedValue({ status: 'paid', hash: HASH, transaction: TX })
    await result(Promise.resolve(), new Promise<void>((r) => (way = r)))
    way()
    await settle()
    expect(last()).toMatchObject({ phase: 'paid', hash: TX })
  })

  it('paid as the wallet records it, the recipient kept for the next Send', async () => {
    F.lastFlatOutcome.mockResolvedValue({ status: 'paid', hash: HASH, transaction: TX })
    await result(Promise.resolve())
    expect(last()).toMatchObject({ phase: 'paid', hash: TX })
    expect(F.recordRecipient).toHaveBeenCalledWith(env.db, CHAIN, SAFE, TO)
  })

  it('Paid from its block on, final in a few minutes, its details open; a call that failed there, or one another transaction replaced, never is', async () => {
    F.readPendingFlat.mockResolvedValue({ hash: HASH, included: { transaction: TX, block: 7n, status: 'paid' } })
    await result(Promise.resolve())
    expect(last()).toMatchObject({ phase: 'paid', settling: true, hash: TX, onCheck: undefined })
    expect(last().details).toBeTypeOf('string')
    for (const status of ['failed', 'superseded', undefined]) {
      F.readPendingFlat.mockResolvedValue({ hash: HASH, included: { transaction: TX, block: 7n, status } })
      await result(Promise.resolve())
      expect(last(), String(status)).toMatchObject({ phase: 'included', settling: undefined, details: undefined })
    }
  })

  it('Paid in a block a reorganization then drops: pending again, by its own check', async () => {
    vi.useFakeTimers({ toFake: ['setInterval', 'clearInterval'] })
    F.readPendingFlat.mockResolvedValue({ hash: HASH, included: { transaction: TX, block: 7n, status: 'paid' } })
    await result(Promise.resolve())
    expect(last()).toMatchObject({ phase: 'paid', settling: true })
    F.resolveFlatPayment.mockRejectedValue(new Error('Not in a final block yet.'))
    await act(async () => void vi.advanceTimersByTime(RECHECK_MS))
    for (let i = 0; i < 5; i++) await settle()
    expect(location.hash).toBe('')
    F.readPendingFlat.mockResolvedValue({ hash: HASH, included: undefined })
    await act(async () => void vi.advanceTimersByTime(RECHECK_MS))
    for (let i = 0; i < 5; i++) await settle()
    expect(location.hash).toBe(WAITING)
  })

  it('in its block, with Check receipt; left pending without one, or the read after it failing: johba’s pending screen', async () => {
    F.readPendingFlat.mockResolvedValue({ hash: HASH, included: { transaction: TX, block: 7n } })
    await result(Promise.resolve())
    expect(last()).toMatchObject({ phase: 'included', hash: TX, block: 7n })
    expect(last().onCheck).toBeTypeOf('function')
    F.readPendingFlat.mockResolvedValue({ hash: HASH, included: undefined })
    await result(Promise.resolve())
    expect(location.hash).toBe(WAITING)
    location.hash = ''
    F.readPendingFlat.mockRejectedValue(new Error('RPC down'))
    await result(Promise.resolve())
    expect(location.hash).toBe(WAITING)
  })

  it('signing until the signed payment is saved, then handing it on', async () => {
    let kept = () => {}
    await result(new Promise(() => {}), undefined, new Promise<void>((r) => (kept = r)))
    expect(last()).toMatchObject({ phase: 'sending', signing: true })
    kept()
    await settle()
    expect(last()).toMatchObject({ phase: 'sending', signing: false })
  })

  it('failing before the signed payment is saved: Failed with why, in few words, and Try again to a fresh review', async () => {
    await result(Promise.reject(new Error('Check the pending payment first.')), undefined, new Promise(() => {}))
    expect(last()).toMatchObject({ phase: 'failed', hash: null, why: 'Check the pending payment first.', changeRpc: false })
    expect(last().onAgain).toBe(onUnsent)
    expect(onUnsent).not.toHaveBeenCalled()
    expect(location.hash).toBe('')
    expect(F.recordRecipient).not.toHaveBeenCalled()
  })

  it('failing before it was saved, where the read after it fails too, or finds a payment pending: johba’s pending screen, not the review', async () => {
    F.readPendingFlat.mockRejectedValue(new Error('RPC down'))
    await result(Promise.reject(new Error('RPC down')), undefined, new Promise(() => {}))
    expect(location.hash).toBe(WAITING)
    location.hash = ''
    F.readPendingFlat.mockResolvedValue({ hash: HASH, included: undefined })
    await result(Promise.reject(new Error('Check the pending payment first.')), undefined, new Promise(() => {}))
    expect(location.hash).toBe(WAITING)
    expect(onUnsent).not.toHaveBeenCalled()
  })

  it('saved, and nothing of it left: Failed, in the failure’s words; a recorded outcome other than paid, in its own', async () => {
    await result(Promise.reject(new Error('The relayer refused it.')))
    expect(last()).toMatchObject({ phase: 'failed', hash: null, why: 'The relayer refused it.' })
    expect(location.hash).toBe('')
    expect(onUnsent).not.toHaveBeenCalled()
    F.lastFlatOutcome.mockResolvedValue({ status: 'superseded', hash: HASH, transaction: TX })
    await result(Promise.reject(new Error('Relayer refused')))
    expect(last()).toMatchObject({ phase: 'failed', hash: TX, why: 'A different transaction used this nonce. Check what executed before paying again.' })
  })

  it('flatPayment failing once the payment is saved: johba’s pending screen, never Failed, also where the read after it fails', async () => {
    F.readPendingFlat.mockResolvedValue({ hash: HASH, included: undefined })
    await result(Promise.reject(new Error('Relayer unreachable')))
    expect(location.hash).toBe(WAITING)
    location.hash = ''
    F.shown.length = 0
    // the read goes to the same failing RPC: the payment may still execute, so it can't be Failed
    F.readPendingFlat.mockRejectedValue(new Error('RPC down'))
    await result(Promise.reject(new Error('RPC down')))
    expect(location.hash).toBe(WAITING)
    expect(F.shown.map((p) => p.phase)).not.toContain('failed')
  })
})

describe('Transaction details', () => {
  const DETAILS = detailPage(CHAIN, SAFE, CHAIN, HASH)

  it('once Activity lists it: Paid, or Failed on chain; none while it is sent or in its block, refused, or another transaction used its nonce', async () => {
    await result(new Promise(() => {}))
    expect(last()).toMatchObject({ phase: 'sending', details: undefined })
    F.readPendingFlat.mockResolvedValue({ hash: HASH, included: { transaction: TX, block: 7n } })
    await result(Promise.resolve())
    expect(last()).toMatchObject({ phase: 'included', details: undefined })
    F.readPendingFlat.mockResolvedValue(undefined)
    F.lastFlatOutcome.mockResolvedValue({ status: 'paid', hash: HASH, transaction: TX })
    await result(Promise.resolve())
    expect(last()).toMatchObject({ phase: 'paid', hash: TX, details: DETAILS })
    F.lastFlatOutcome.mockResolvedValue({ status: 'failed', hash: HASH, transaction: TX })
    await result(Promise.resolve())
    expect(last()).toMatchObject({ phase: 'failed', hash: TX, details: DETAILS })
    F.lastFlatOutcome.mockResolvedValue({ status: 'superseded', hash: HASH, transaction: TX })
    await result(Promise.resolve())
    expect(last()).toMatchObject({ phase: 'failed', details: undefined })
    F.lastFlatOutcome.mockResolvedValue(undefined)
    await result(Promise.reject(new Error('Check the pending payment first.')))
    expect(last()).toMatchObject({ phase: 'failed', hash: null, details: undefined })
  })

  /** The wallet's screen at `path`, once read. */
  async function wallet(path: string) {
    const db = await openDb(new IDBFactory())
    const app = { env: { db, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} }
    const routes = walletRoutes({ account: { owner: OWNER, safe: SAFE } as never, chain: CHAIN, send: null as never })
    await act(() => render(h(AppContext.Provider, { value: app as never }, route(path, { owner: OWNER } as never, routes)), root as never))
    for (let i = 0; i < 20 && doc.querySelector('[data-testid="activity-detail-reading"]'); i++) await settle()
    return doc.querySelector('[data-testid="activity-detail"]')
  }

  it('opens that payment’s details in the wallet, as its Activity reads it; where Activity doesn’t list it, says so', async () => {
    const paid = { id: HASH, kind: 'sent', amount: { value: 10n ** 15n, decimals: 18, symbol: 'ETH', token: null }, party: TO, at: Date.UTC(2026, 11, 18, 12), hash: TX, explorer: null, ok: true }
    F.readFlatActivity.mockResolvedValue({ entries: [paid], complete: true, blocks: 10_000n })
    const shown = await wallet(DETAILS)
    expect(F.readFlatActivity.mock.calls[0].slice(1)).toEqual([LOCAL, SAFE])
    expect(shown?.getAttribute('data-kind')).toBe('sent')
    expect(shown?.querySelector('[data-testid="activity-detail-amount"]')?.getAttribute('data-value')).toBe(String(10n ** 15n))
    expect(shown?.querySelector('[data-testid="activity-detail-copy-hash"]')?.textContent).toContain(TX.slice(0, 6))
    expect(shown?.textContent).not.toContain('Final in a few minutes')
    await act(() => render(null, root as never))
    F.readFlatActivity.mockResolvedValue({ entries: [], complete: true, blocks: 10_000n })
    const missing = await wallet(DETAILS)
    expect(missing?.querySelector('[data-testid="activity-detail-missing"]')?.textContent).toContain(SHELL_TEXTS.missing)
  })

  it('in a block not final yet: Confirmed, final in a few minutes; opened again, it is read again, never as Activity kept it', async () => {
    const entry = { id: HASH, kind: 'sent', amount: { value: 10n ** 15n, decimals: 18, symbol: 'ETH', token: null }, party: TO, at: Date.UTC(2026, 11, 18, 12), hash: TX, explorer: null, ok: true }
    keepListed(CHAIN, SAFE, [{ ...entry, settling: true }] as never)
    F.readFlatActivity.mockResolvedValue({ entries: [{ ...entry, settling: true }], complete: true, blocks: 10_000n })
    const status = (d: MiniElement | null) => d?.querySelector('[data-testid="activity-detail-status"]')?.textContent
    expect(status(await wallet(DETAILS))).toBe('StatusConfirmedFinal in a few minutes.')
    await act(() => render(null, root as never))
    F.readFlatActivity.mockResolvedValue({ entries: [entry], complete: true, blocks: 10_000n })
    expect(status(await wallet(DETAILS))).toBe('StatusConfirmed')
  })

  it('a team Safe’s payment through the wallet: its details, as that Safe’s Activity reads it', async () => {
    const TEAM = getAddress('0x7ea0000000000000000000000000000000007ea0')
    const paid = { id: HASH, kind: 'sent', amount: { value: 10n ** 16n, decimals: 18, symbol: 'ETH', token: null }, party: TO, at: Date.UTC(2026, 11, 18, 12), hash: TX, explorer: null, ok: true }
    F.readFlatActivity.mockResolvedValue({ entries: [paid], complete: true, blocks: 10_000n })
    const shown = await wallet(detailPage(CHAIN, TEAM, CHAIN, HASH))
    expect(F.readFlatActivity.mock.calls[0].slice(1)).toEqual([LOCAL, TEAM])
    expect(shown?.getAttribute('data-kind')).toBe('sent')
    expect(shown?.querySelector('[data-testid="activity-detail-amount"]')?.getAttribute('data-value')).toBe(String(10n ** 16n))
  })
})

describe('the screen’s own check of a payment in its block', () => {
  it('every RECHECK_MS, read-only and quiet while the block isn’t final; once recorded Paid, it stops', async () => {
    // the screen's interval on a clock of the test's; its reads come back as they do
    vi.useFakeTimers({ toFake: ['setInterval', 'clearInterval'] })
    const tick = async (ms: number) => {
      await act(async () => {
        await vi.advanceTimersByTimeAsync(ms)
      })
      for (let i = 0; i < 5; i++) await settle()
    }
    F.readPendingFlat.mockResolvedValue({ hash: HASH, included: { transaction: TX, block: 7n } })
    await result(Promise.resolve())
    expect(last()).toMatchObject({ phase: 'included' })
    expect(F.resolveFlatPayment).not.toHaveBeenCalled()
    // not final yet: the check says nothing, and the screen stays in its block
    F.resolveFlatPayment.mockRejectedValueOnce(new Error('Waiting for the network to confirm it.'))
    await tick(RECHECK_MS - 1)
    expect(F.resolveFlatPayment).not.toHaveBeenCalled()
    await tick(1)
    expect(F.resolveFlatPayment).toHaveBeenCalledTimes(1)
    expect(F.resolveFlatPayment.mock.calls[0]).toEqual([env, LOCAL, HASH, undefined])
    expect(last()).toMatchObject({ phase: 'included' })
    expect(error()).toBeNull()
    // final: the wallet records it, and the screen shows it Paid
    F.resolveFlatPayment.mockResolvedValueOnce(undefined)
    F.readPendingFlat.mockResolvedValue(undefined)
    F.lastFlatOutcome.mockResolvedValue({ status: 'paid', hash: HASH, transaction: TX })
    await tick(RECHECK_MS)
    expect(F.resolveFlatPayment).toHaveBeenCalledTimes(2)
    expect(last()).toMatchObject({ phase: 'paid', hash: TX, onCheck: undefined })
    await tick(3 * RECHECK_MS)
    expect(F.resolveFlatPayment).toHaveBeenCalledTimes(2)
  })

  it('Check receipt: the same check, its steps shown, and none while one runs', async () => {
    F.readPendingFlat.mockResolvedValue({ hash: HASH, included: { transaction: TX, block: 7n } })
    await result(Promise.resolve())
    let done = () => {}
    F.resolveFlatPayment.mockReturnValueOnce(new Promise<void>((r) => (done = r)))
    await act(() => (last().onCheck as () => void)())
    await act(() => (last().onCheck as () => void)())
    expect(F.resolveFlatPayment).toHaveBeenCalledTimes(1)
    expect(F.resolveFlatPayment.mock.calls[0][3]).toBeTypeOf('function')
    done()
    await settle()
  })
})

describe('the flat wallet’s payment that waits, on the waiting screen', () => {
  /** The waiting screen of the wallet's Safe while `pending` waits: the text of its row. */
  async function row(pending: PendingTransfer) {
    const db = await openDb(new IDBFactory())
    const app = { env: { db, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} }
    const waiting = async () => [ownWaiting({ chain: CHAIN, account: { owner: OWNER, safe: SAFE } as never }, pending)]
    await act(() =>
      render(h(AppContext.Provider, { value: app as never }, h(OwnWaitingContext.Provider, { value: waiting }, h(SafeScreen, { chain: CHAIN, safe: SAFE, view: 'waiting' }))), root as never),
    )
    for (let i = 0; i < 20 && !doc.querySelector('[data-testid="own-waiting"]'); i++) await settle()
    const el = doc.querySelector('[data-testid="own-waiting"]')
    return { text: el?.textContent ?? '', summary: el?.querySelector('[data-testid="tx-summary"]') ?? null, name: el?.querySelector('[data-testid="tx-to-name"]')?.textContent ?? null }
  }
  const base = { safe: SAFE, cosigner: undefined, receiver: TO, nonce: 3n, hash: HASH, total: 1n, original: undefined, included: undefined }

  it('a payment as the queue’s transfers read: “Send 0.001 ETH to” its recipient', async () => {
    const { text, summary } = await row({ ...base, to: TO, value: 10n ** 15n, intent: { kind: 'eth', nonce: 3n, to: TO, value: 10n ** 15n } } as PendingTransfer)
    expect(summary).not.toBeNull()
    expect(text).toContain('Send 0.001 ETH to')
  })

  it('its recipient by name, as the queue’s entries name theirs (#318): from the address book', async () => {
    F.book = [{ address: TO, name: 'Bob' }]
    const { text, name } = await row({ ...base, to: TO, value: 10n ** 15n, intent: { kind: 'eth', nonce: 3n, to: TO, value: 10n ** 15n } } as PendingTransfer)
    expect(name).toBe('Bob')
    expect(text).toContain('Send 0.001 ETH to Bob')
  })

  it('a site’s call as the decoder reads it, and a cancellation as one: never “Send 0 ETH”', async () => {
    const call = await row({ ...base, to: TOKEN, value: 0n, intent: { kind: 'call', nonce: 3n, to: TOKEN, value: 0n, data: '0xdeadbeef' } } as PendingTransfer)
    expect(call.text).toContain('raw call')
    expect(call.text).toContain(`Calls ${TOKEN.slice(0, 8)}…${TOKEN.slice(-6)}`)
    expect(call.text).not.toContain('Send')
    await act(() => render(null, root as never))
    const cancel = await row({ ...base, to: SAFE, value: 0n, intent: { kind: 'cancel', nonce: 3n } } as PendingTransfer)
    expect(cancel.text).toContain('Cancel: an empty transaction that only uses up this nonce.')
    expect(cancel.text).not.toContain('Send')
  })
})
