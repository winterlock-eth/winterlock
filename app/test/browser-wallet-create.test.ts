// BrowserWallet's creation under the panel over Home (screens/browser-wallet.tsx, createUnder):
// rendered in a small DOM (test/mini-dom.ts) with the flat-owner calls, the manager worker, the
// relayer's terms and WalletShell as stand-ins, and a fresh IndexedDB vault:
//   - each welcome door (/setup/start/create, /setup/start/wallet/next, /setup/start/safe/next)
//     reaches confirmEnrollment and carries ReadyOver over the reviewed Safe to /, then ends on
//     its own ReadyAt once readFlat finishes;
//   - /setup/device/phone reads the phone's setup code first, and starts no manager session;
//   - a failed creation drops the panel back to the review with its error, ends the manager
//     session, and leaves Hold ready to run again and succeed;
//   - a browser that joins a wallet makes none of its own: it waits for the wallet, over a restart
//     too, and one whose key was removed says so and joins again.

import { type VNode, h, render } from 'preact'
import { act } from 'preact/test-utils'
import { getAddress, parseEther } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { setting, writeStrict } from '../src/lib/db'
import { type Enrollment, type FlatAccount } from '../src/lib/flat-owner'
import type { FlatOutcome } from '../src/lib/flat-receipt'
import { HOLD_MS } from '../src/ui'
import { freshDb } from './flat-helpers'
import { DomEvent, MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const F = vi.hoisted(() => ({
  connectFlat: vi.fn(),
  prepareEnrollment: vi.fn(),
  preparePhoneEnrollment: vi.fn(),
  confirmEnrollment: vi.fn(),
  stored: vi.fn(),
  readFlat: vi.fn(),
  readPendingFlat: vi.fn(),
  lastFlatOutcome: vi.fn(),
  selectFlatNetwork: vi.fn(),
  flatRelayerTerms: vi.fn(),
  managerEnd: vi.fn(),
  joinWallet: vi.fn(),
  checkJoin: vi.fn(),
  currentJoin: vi.fn(),
  inviteDevice: vi.fn(),
  readAnswer: vi.fn(),
  addDevice: vi.fn(),
  shells: [] as { path: string; wallet: { account: FlatAccount; chain: number; outcome?: VNode } | null }[],
}))

vi.stubEnv('DEV', true)
vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')

vi.mock('../src/core/flat-manager-client', () => ({
  flatManagerSession: () => ({ call: vi.fn(), end: F.managerEnd }),
}))
vi.mock('../src/lib/flat-relay', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-relay')>()),
  flatRelayerTerms: F.flatRelayerTerms,
}))
vi.mock('../src/lib/flat-owner', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-owner')>()),
  connectFlat: F.connectFlat,
  prepareEnrollment: F.prepareEnrollment,
  preparePhoneEnrollment: F.preparePhoneEnrollment,
  confirmEnrollment: F.confirmEnrollment,
  stored: F.stored,
  readFlat: F.readFlat,
  readPendingFlat: F.readPendingFlat,
  lastFlatOutcome: F.lastFlatOutcome,
  selectFlatNetwork: F.selectFlatNetwork,
}))
vi.mock('../src/lib/flat-device-join', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-device-join')>()),
  joinWallet: F.joinWallet,
  checkJoin: F.checkJoin,
  currentJoin: F.currentJoin,
  inviteDevice: F.inviteDevice,
  readAnswer: F.readAnswer,
  addDevice: F.addDevice,
}))
vi.mock('../src/screens/signer-exchange', () => ({
  SignerExchange: () => null,
  SetupCodeReader: ({ onRead }: { onRead: (manager: string) => void }) =>
    h('button', { type: 'button', 'data-testid': 'read-code', onClick: () => onRead('0x5678') }, 'Read'),
}))
vi.mock('../src/screens/wallet-shell', async (orig) => ({
  ...(await orig<typeof import('../src/screens/wallet-shell')>()),
  WalletShell: (p: { path: string; wallet: { account: FlatAccount; chain: number; outcome?: VNode } | null }) => {
    F.shells.push(p)
    return h(
      'main',
      { 'data-testid': 'wallet-shell', 'data-path': p.path, 'data-safe': p.wallet?.account.safe ?? '' },
      h('button', { type: 'button', 'data-testid': 'home-first' }, 'Account'),
      p.wallet?.outcome,
    )
  },
}))

const { WalletContext } = await import('../src/wallet-context')
const { default: BrowserWallet } = await import('../src/screens/browser-wallet')
const { submit, submitClock, submitSeen, submitStrip } = await import('../src/lib/submit-strip')
const { OldWalletError, PAYMENT_SAVED, RemovedKeyError } = await import('../src/lib/flat-owner')
const { JOIN_REFUSED, inviteText } = await import('../src/lib/flat-device-join')
const { JOIN_TEXTS } = await import('../src/screens/device-join')

const CHAIN = 84532
const OWNER = getAddress('0x0000000000000000000000000000000000000a11')
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const DEVICE = '0x1234' as const
const REVIEW: Enrollment = { chain: CHAIN, owner: OWNER, safe: SAFE, device: DEVICE }
const ACCOUNT: FlatAccount = { owner: OWNER, safe: SAFE, nonce: 1n, balance: parseEther('0.05'), registration: '0x01' }
const LOCAL = { chain: CHAIN, client: {} as never, send: {} as never }

function deferred<T>() {
  let resolve!: (v: T) => void
  let reject!: (e: unknown) => void
  const promise = new Promise<T>((res, rej) => {
    resolve = res
    reject = rej
  })
  return { promise, resolve, reject }
}

let doc: MiniDocument
let root: MiniElement
let location: { hash: string; protocol: string }
let db: IDBDatabase

const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
const settle = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))

async function until(ready: () => boolean, label: string) {
  // by the clock, not by turns: a busy host gives other work many turns first
  const end = Date.now() + 4_000
  do {
    if (ready()) return
    await settle()
  } while (Date.now() < end)
  throw new Error(`timed out waiting for ${label}`)
}

async function mount(path: string) {
  await act(() =>
    render(
      h(WalletContext.Provider, { value: { env: { db, core: {} as never } } }, h(BrowserWallet, { path })),
      root as never,
    ),
  )
  await settle()
}

async function holdConfirm(id = 'wallet-confirm') {
  const btn = q(id)
  expect(btn, 'Hold button').not.toBeNull()
  vi.useFakeTimers()
  try {
    await act(async () => {
      btn!.dispatchEvent(new DomEvent('pointerdown', { bubbles: true }))
      await vi.advanceTimersByTimeAsync(HOLD_MS)
    })
  } finally {
    vi.useRealTimers()
  }
}

/** Walks from a setup route through network choice to the review screen. */
async function reachReview(path: string) {
  await mount(path)
  await until(() => q('network-continue') !== null, `network choice on ${path}`)
  await act(() => {
    q('network-continue')!.click()
  })
  await until(() => q('wallet-confirm') !== null, `review on ${path}`)
  expect(q('wallet-safe')!.textContent).toContain(SAFE)
}

beforeEach(async () => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  location = { hash: '', protocol: 'https:' }
  vi.stubGlobal('document', doc)
  vi.stubGlobal('window', {})
  vi.stubGlobal('location', location)
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  root = doc.body.appendChild(doc.createElement('div'))
  F.shells.length = 0
  for (const fn of [F.connectFlat, F.prepareEnrollment, F.preparePhoneEnrollment, F.confirmEnrollment, F.stored, F.readFlat, F.readPendingFlat, F.lastFlatOutcome, F.selectFlatNetwork, F.flatRelayerTerms, F.managerEnd, F.joinWallet, F.checkJoin, F.currentJoin, F.inviteDevice, F.readAnswer, F.addDevice])
    fn.mockReset()
  F.connectFlat.mockResolvedValue(LOCAL)
  F.prepareEnrollment.mockResolvedValue(REVIEW)
  F.flatRelayerTerms.mockResolvedValue({ served: true, setups: { perDay: 10, leftToday: 10, resetsAt: '2026-12-20T00:00:00Z' } })
  F.readPendingFlat.mockResolvedValue(undefined)
  F.lastFlatOutcome.mockResolvedValue(undefined)
  ;({ db } = await freshDb())
})

afterEach(async () => {
  vi.useRealTimers()
  await act(() => render(null, root as never))
  db.close()
  vi.unstubAllGlobals()
})

describe('createUnder and the welcome doors', () => {
  it.each([
    ['/setup/start/create', 'create'],
    ['/setup/start/wallet/next', 'wallet'],
    ['/setup/start/safe/next', 'safe'],
  ] as const)('%s reaches confirmEnrollment and carries ReadyOver (%s) to /', async (path, wantEnd) => {
    const enroll = deferred<FlatAccount>()
    F.confirmEnrollment.mockImplementation(async (env, _manager, _local, review) => {
      const account = await enroll.promise
      await writeStrict(env.db, 'settings', [{ key: 'flat-owner.v1', value: { chain: review.chain } }])
      return account
    })
    F.stored.mockResolvedValue({ chain: CHAIN })
    const read = deferred<FlatAccount>()
    F.readFlat.mockReturnValue(read.promise)

    await reachReview(path)
    location.hash = `#${path}`
    const endsBefore = F.managerEnd.mock.calls.length
    await holdConfirm()

    // While confirmEnrollment runs on the setup route: ReadyOver shows 'creating' over the reviewed Safe's Home.
    await until(() => F.confirmEnrollment.mock.calls.length === 1, 'confirmEnrollment call')
    expect(q('ready-over')?.getAttribute('data-at')).toBe('creating')
    expect(q('wallet-shell')?.getAttribute('data-path')).toBe('/')
    expect(q('wallet-shell')?.getAttribute('data-safe')).toBe(SAFE)
    expect(F.confirmEnrollment.mock.calls[0][3]).toEqual(REVIEW)

    // Creation finishes: manager session closes and the route moves to /.
    enroll.resolve(ACCOUNT)
    await until(() => location.hash === '/', 'navigation to /')
    expect(F.managerEnd).toHaveBeenCalledTimes(endsBefore + 1)

    // Moving to / (keeping BrowserWallet mounted as wallet.tsx does) carries ReadyOver in 'creating' until readFlat settles.
    await mount('/')
    expect(q('ready-over')?.getAttribute('data-at')).toBe('creating')
    expect(q('wallet-shell')?.getAttribute('data-safe')).toBe(SAFE)

    read.resolve(ACCOUNT)
    await until(() => q('ready-over')?.getAttribute('data-at') === wantEnd, `ReadyOver end ${wantEnd}`)
    expect(F.shells.at(-1)?.wallet?.account).toEqual(ACCOUNT)

    // Closed, it stays closed when Home comes back after Security.
    await act(() => q(wantEnd === 'create' ? 'ready-over-done' : 'ready-over-go')!.click())
    expect(q('ready-over')).toBeNull()
    await mount('/security')
    expect(q('wallet-shell')).toBeNull()
    await mount('/')
    await until(() => q('wallet-shell') !== null, 'Home after Security')
    expect(q('ready-over')).toBeNull()
    F.readFlat.mockClear()

    // A fresh visit to / does not replay the carried panel.
    await act(() => render(null, root as never))
    await mount('/')
    await until(() => F.readFlat.mock.calls.length === 1, 'readFlat on /')
    expect(q('ready-over')).toBeNull()
  })

  it('the phone’s setup reads its code first and signs nothing here', async () => {
    const review: Enrollment = { chain: CHAIN, owner: OWNER, safe: SAFE, phone: '0x5678' }
    F.preparePhoneEnrollment.mockResolvedValue(review)
    // The record is written once the hold's faked clock is gone (holdConfirm): a write the database
    // schedules on the faked clock is lost when the real one returns, and the setup never ends.
    const held = deferred<void>()
    F.confirmEnrollment.mockImplementation(async (env, _manager, _local, { chain }) => {
      await held.promise
      await writeStrict(env.db, 'settings', [{ key: 'flat-owner.v1', value: { chain } }])
      return { ...ACCOUNT, holder: 'phone' }
    })
    F.stored.mockResolvedValue({ chain: CHAIN })
    F.readFlat.mockResolvedValue({ ...ACCOUNT, holder: 'phone' })
    await mount('/setup/device/phone')
    await until(() => q('network-continue') !== null, 'network choice')
    await act(() => q('network-continue')!.click())
    await until(() => q('read-code') !== null, 'the setup code’s reader')
    expect(F.prepareEnrollment).not.toHaveBeenCalled()
    await act(() => q('read-code')!.click())
    await until(() => q('wallet-confirm') !== null, 'review')
    expect(F.preparePhoneEnrollment.mock.calls[0][2]).toBe('0x5678')
    expect(root.textContent).toContain('This browser stores no signing key.')
    expect(root.textContent).not.toContain('This browser holds the manager key')
    location.hash = '#/setup/device/phone'
    await holdConfirm()
    held.resolve()
    await until(() => location.hash === '/', 'navigation to /')
    expect(F.confirmEnrollment.mock.calls[0][3]).toEqual(review)
    await mount('/')
    await until(() => q('ready-over')?.getAttribute('data-at') === 'phone', 'ReadyOver end phone')
    expect(F.managerEnd).not.toHaveBeenCalled()
  })

  it('returns to the review on a failed creation with Hold able to run again', async () => {
    const first = deferred<FlatAccount>()
    const second = deferred<FlatAccount>()
    F.confirmEnrollment
      .mockImplementationOnce(() => first.promise)
      .mockImplementationOnce(async (env, _manager, _local, review) => {
        const account = await second.promise
        await writeStrict(env.db, 'settings', [{ key: 'flat-owner.v1', value: { chain: review.chain } }])
        return account
      })
    F.stored.mockResolvedValue({ chain: CHAIN })
    F.readFlat.mockResolvedValue(ACCOUNT)

    await reachReview('/setup/start/create')
    location.hash = '#/setup/start/create'
    const endsBefore = F.managerEnd.mock.calls.length
    await holdConfirm()
    await until(() => F.confirmEnrollment.mock.calls.length === 1, 'first confirmEnrollment')
    expect(q('ready-over')?.getAttribute('data-at')).toBe('creating')

    first.reject(new Error('relayer unavailable'))
    await until(() => q('wallet-confirm') !== null && q('error') !== null, 'return to review after error')

    expect(F.managerEnd).toHaveBeenCalledTimes(endsBefore + 1)
    expect(q('ready-over')).toBeNull()
    expect(q('wallet-safe')!.textContent).toContain(SAFE)
    expect(q('error')?.textContent).toBe('relayer unavailable')
    expect(location.hash).toBe('#/setup/start/create')
    expect(q('wallet-confirm')?.hasAttribute('disabled')).toBe(false)

    // Hold runs again after the failure and completes the creation.
    await holdConfirm()
    await until(() => F.confirmEnrollment.mock.calls.length === 2, 'second confirmEnrollment')
    expect(q('ready-over')?.getAttribute('data-at')).toBe('creating')

    second.resolve(ACCOUNT)
    await until(() => location.hash === '/', 'navigation to / after retry')
    expect(F.managerEnd).toHaveBeenCalledTimes(endsBefore + 2)

    await mount('/')
    await until(() => q('ready-over')?.getAttribute('data-at') === 'create', 'ReadyOver end create')
  })
})

describe('a browser that joins a wallet', () => {
  const JOINING = { chain: CHAIN, safe: SAFE, answer: 'winterlock-key-1.abc', code: 'marble orbit velvet canyon ribbon stadium walnut zebra' }
  const CODE = (chain: number) => inviteText({
    chain, manager: `0x${'11'.repeat(32)}`, block: 1, type: 'leanSphincs160', head: { digest: `0x${'22'.repeat(32)}`, epoch: 1n, writes: 1n }, deadline: 9n })
  const paste = async (code: string) => {
    // while the screen looks for an answer given before, its field is disabled and there is no Next
    await until(() => q('join-next') !== null, 'the code’s field ready')
    await act(() => {
      const field = q('join-code-entry')!
      ;(field as unknown as { value: string }).value = code
      field.dispatchEvent(new DomEvent('input', { bubbles: true }))
    })
  }
  const next = async () => {
    await act(() => q('join-next')!.click())
    await settle()
  }

  it('answers its code on the code’s network, makes no wallet, and opens it once it is added', async () => {
    F.joinWallet.mockResolvedValue(JOINING)
    F.checkJoin.mockResolvedValue('waiting')
    // no network is chosen before the code names one
    F.connectFlat.mockImplementation(async () => {
      if (!F.selectFlatNetwork.mock.calls.length) throw new Error('Choose a network first.')
      return LOCAL
    })
    await mount('/setup/start/join')
    await until(() => q('join-next') !== null, 'the code’s field')
    expect(q('error')).toBeNull()
    // no code, one of a network this wallet doesn't have, then the wallet's
    await paste('hello')
    await next()
    expect(q('error')?.textContent).toBe(JOIN_REFUSED.code)
    await paste(CODE(1))
    await next()
    expect(q('error')?.textContent).toBe(JOIN_REFUSED.unlisted(1))
    expect(F.joinWallet).not.toHaveBeenCalled()
    await paste(CODE(CHAIN))
    await next()
    await until(() => q('join-answer') !== null, 'the answer')
    expect(F.selectFlatNetwork).toHaveBeenLastCalledWith(CHAIN)
    expect(F.joinWallet.mock.calls[0][2]).toBe(CODE(CHAIN))
    expect(root.textContent).toContain(JOINING.code)
    expect([F.prepareEnrollment.mock.calls.length, F.managerEnd.mock.calls.length]).toEqual([0, 0])
  })

  it('waits on after a restart, and then opens the wallet by itself', async () => {
    const record = { joined: true, enrolling: true, chain: CHAIN }
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: record }])
    F.stored.mockResolvedValue(record)
    F.currentJoin.mockResolvedValue(JOINING)
    F.checkJoin.mockImplementation(async () => {
      F.stored.mockResolvedValue({ joined: true, chain: CHAIN })
      return 'joined'
    })
    F.readFlat.mockResolvedValue({ ...ACCOUNT, joined: true, row: (1n << 64n) + (1n << 32n) })
    vi.useFakeTimers({ toFake: ['setTimeout', 'clearTimeout'], shouldAdvanceTime: true, advanceTimeDelta: 200 })
    await mount('/')
    await vi.waitFor(() => expect(q('join-answer')).not.toBeNull())
    expect(F.readFlat).not.toHaveBeenCalled()
    await act(async () => { await vi.advanceTimersByTimeAsync(5_000) })
    await vi.waitFor(() => expect(q('wallet-shell')?.getAttribute('data-safe')).toBe(SAFE))
  })

  it('says that a wallet is of an earlier version, and offers no new one in its place', async () => {
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: { chain: CHAIN } }])
    F.stored.mockRejectedValue(new OldWalletError())
    await mount('/')
    await until(() => q('old-wallet') !== null, 'the earlier wallet')
    expect(root.textContent).toContain('earlier test version of Winterlock')
    expect(root.textContent).toContain('deletes this wallet’s keys')
    expect([q('error'), q('network-choice')]).toEqual([null, null])
    expect(F.readFlat).not.toHaveBeenCalled()
  })

  it.each([[true, 'join-again'], [false, 'key-gone-devices']] as const)('says that its key was removed (joined: %s)', async (joined, way) => {
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: { chain: CHAIN } }])
    F.stored.mockResolvedValue({ chain: CHAIN, ...(joined ? { joined } : {}) })
    F.readFlat.mockRejectedValue(new RemovedKeyError(CHAIN, SAFE, joined))
    await mount('/')
    await until(() => q('key-gone') !== null, 'the removed key')
    expect(root.textContent).toContain(JOIN_TEXTS.goneLead('Base Sepolia'))
    expect(['join-again', 'key-gone-devices'].filter((id) => q(id))).toEqual([way])
    if (!joined) return
    await act(() => q('join-again')!.click())
    expect(location.hash).toBe('/setup/start/join')
    await mount('/setup/start/join')
    await until(() => q('join-code-entry') !== null, 'the code’s field')
  })
})

describe('adding a device', () => {
  it('grants the device whose words it shows, whatever is typed while its answer is read', async () => {
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: { chain: CHAIN } }])
    F.stored.mockResolvedValue({ chain: CHAIN })
    F.readFlat.mockResolvedValue(ACCOUNT)
    F.inviteDevice.mockResolvedValue('winterlock-join-1.abc')
    const read = deferred<object>()
    F.readAnswer.mockReturnValue(read.promise)
    await mount('/security/devices/add')
    await until(() => q('join-answer-entry') !== null, 'the answer’s field')
    const type = (text: string) => act(() => {
      const field = q('join-answer-entry')!
      ;(field as unknown as { value: string }).value = text
      field.dispatchEvent(new DomEvent('input', { bubbles: true }))
    })
    await type('answer of A')
    await act(() => q('device-add-next')!.click())
    await until(() => F.readAnswer.mock.calls.length === 1, 'the answer being read')
    expect(q('join-answer-entry')!.hasAttribute('disabled')).toBe(true)
    // a browser fires no input in a disabled field; the grant doesn't rest on that
    await type('answer of B')
    const device = { chain: CHAIN, safe: SAFE, type: 'leanSphincs160', material: `0x${'11'.repeat(32)}`, code: 'the words of A', answer: 'answer of A' }
    read.resolve(device)
    await until(() => q('device-review') !== null, 'the review')
    expect(q('new-device-code')!.textContent).toContain('the words of A')
    await holdConfirm('device-add-hold')
    await until(() => q('device-added') !== null, 'the device added')
    expect(F.addDevice.mock.calls[0].slice(3, 5)).toEqual(['winterlock-join-1.abc', device])
  })
})

describe('the submitting strip (#364)', () => {
  it('says a payment is still pending until it is in a block, not until that block is final', async () => {
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: { chain: CHAIN } }])
    F.stored.mockResolvedValue({ chain: CHAIN })
    F.readFlat.mockResolvedValue(ACCOUNT)
    const pending = { safe: SAFE, to: SAFE, receiver: SAFE, value: 1n, nonce: 0n, total: 1n, hash: `0x${'11'.repeat(32)}`, intent: { kind: 'eth', nonce: 0n, to: SAFE, value: 1n } }
    await submit('sending', CHAIN, SAFE, async (step) => step(PAYMENT_SAVED)).done
    F.readPendingFlat.mockResolvedValue(pending)
    await mount('/')
    await until(() => !!submitStrip()?.late, 'the strip late')
    await act(() => render(null, root as never))
    F.readPendingFlat.mockResolvedValue({ ...pending, included: { transaction: `0x${'22'.repeat(32)}`, block: 7n, status: 'paid' } })
    await mount('/')
    await until(() => submitStrip() === null, 'the strip gone')
  })
})

describe('the submitting strip on Settings and Security', () => {
  /** A delivery that ends while `path` shows, the wallet then holding `pending`. */
  async function deliveredOn(path: string, pending?: object) {
    F.stored.mockResolvedValue({ chain: CHAIN })
    await mount(path)
    let end!: () => void
    const out = submit('sending', CHAIN, SAFE, async (step) => {
      step(PAYMENT_SAVED)
      await new Promise<void>((r) => (end = r))
    })
    await out.saved
    F.readPendingFlat.mockResolvedValue(pending)
    await act(async () => {
      end()
      await out.done
    })
    await settle()
  }
  afterEach(() => submitSeen(false, submitClock()))

  for (const path of ['/settings', '/security'])
    it(`${path}: gone once its delivery is over and nothing is pending, the wallet itself not read`, async () => {
      await deliveredOn(path)
      expect(submitStrip()).toBeNull()
      expect(F.readFlat).not.toHaveBeenCalled()
    })

  it('says "Still pending" there while the payment still is', async () => {
    await deliveredOn('/settings', { hash: '0x1' })
    expect(submitStrip()).toMatchObject({ delivering: false, late: true })
  })
})

describe('Last transfer dismissal', () => {
  const OUTCOME_1: FlatOutcome = {
    status: 'paid',
    hash: `0x${'11'.repeat(32)}`,
    safe: SAFE,
    nonce: '0',
    transaction: `0x${'22'.repeat(32)}`,
  }
  const OUTCOME_2: FlatOutcome = {
    status: 'paid',
    hash: `0x${'33'.repeat(32)}`,
    safe: SAFE,
    nonce: '1',
    transaction: `0x${'44'.repeat(32)}`,
  }

  it('hides Last transfer immediately on Close, persists dismissal across reloads, and shows a newer transfer', async () => {
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: { chain: CHAIN } }])
    F.stored.mockResolvedValue({ chain: CHAIN })
    F.readFlat.mockResolvedValue(ACCOUNT)
    F.lastFlatOutcome.mockResolvedValue(OUTCOME_1)

    await mount('/')
    await until(() => q('send-result') !== null, 'initial Last transfer')
    expect(q('result-dismiss')).not.toBeNull()

    await act(() => {
      q('result-dismiss')!.click()
    })
    expect(q('send-result')).toBeNull()
    const key = `flat-outcome-dismissed.v1:${CHAIN}:${SAFE.toLowerCase()}`
    for (let i = 0; i < 60 && !(await setting<string>(db, key)); i++) await settle()
    expect(await setting<string>(db, key)).toBe(`${OUTCOME_1.hash}:paid:${OUTCOME_1.transaction}`)

    // Reloading Home keeps the dismissed transfer hidden.
    await act(() => render(null, root as never))
    await mount('/')
    await until(() => F.readFlat.mock.calls.length === 2, 'reloaded Home')
    expect(q('send-result')).toBeNull()

    // A future transfer with a new hash shows cleanly until dismissed.
    F.lastFlatOutcome.mockResolvedValue(OUTCOME_2)
    await act(() => render(null, root as never))
    await mount('/')
    await until(() => q('send-result') !== null, 'new Last transfer')
    expect(q('done')?.getAttribute('data-hash')).toBe(OUTCOME_2.transaction)
  })

  /** Home opened afresh with `outcome` as the last one, `saved` as what a Close saved before. */
  async function homeWith(outcome: FlatOutcome, saved?: string) {
    await writeStrict(db, 'settings', [
      { key: 'flat-owner.v1', value: { chain: CHAIN } },
      ...(saved ? [{ key: `flat-outcome-dismissed.v1:${CHAIN}:${SAFE.toLowerCase()}`, value: saved }] : []),
    ])
    F.stored.mockResolvedValue({ chain: CHAIN })
    F.readFlat.mockResolvedValue(ACCOUNT)
    F.lastFlatOutcome.mockResolvedValue(outcome)
    await mount('/')
    await until(() => q('send-result') !== null, 'Last transfer')
  }

  it('two payments saved: no Last transfer while the second waits; then the second’s, and Close names it, the first’s closed one untouched before (#364)', async () => {
    const second = { safe: SAFE, to: SAFE, receiver: SAFE, value: 1n, nonce: 1n, total: 1n, hash: OUTCOME_2.hash, intent: { kind: 'eth', nonce: 1n, to: SAFE, value: 1n }, included: { transaction: OUTCOME_2.transaction, block: 8n, status: 'paid' } }
    const key = `flat-outcome-dismissed.v1:${CHAIN}:${SAFE.toLowerCase()}`
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: { chain: CHAIN } }])
    F.stored.mockResolvedValue({ chain: CHAIN })
    F.readFlat.mockResolvedValue(ACCOUNT)
    // the first recorded, the second still waiting
    F.lastFlatOutcome.mockResolvedValue(OUTCOME_1)
    F.readPendingFlat.mockResolvedValue(second)
    await mount('/')
    await until(() => F.readPendingFlat.mock.calls.length > 0, 'the wallet read')
    await settle()
    expect(q('send-result')).toBeNull()
    await act(() => render(null, root as never))
    F.readPendingFlat.mockResolvedValue(undefined)
    await homeWith(OUTCOME_2, `${OUTCOME_1.hash}:paid:${OUTCOME_1.transaction}`)
    expect(q('done')?.getAttribute('data-hash')).toBe(OUTCOME_2.transaction)
    await act(() => {
      q('result-dismiss')!.click()
    })
    expect(q('send-result')).toBeNull()
    const closed = `${OUTCOME_2.hash}:paid:${OUTCOME_2.transaction}`
    for (let i = 0; i < 60 && (await setting<string>(db, key)) !== closed; i++) await settle()
    expect(await setting<string>(db, key)).toBe(closed)
  })

  /** The payment behind OUTCOME_1's, still waiting. */
  const SECOND = { safe: SAFE, to: SAFE, receiver: SAFE, value: 1n, nonce: 1n, total: 1n, hash: OUTCOME_2.hash, intent: { kind: 'eth', nonce: 1n, to: SAFE, value: 1n } }
  const noticesKey = `flat-notices.v1:${CHAIN}:${SAFE}`
  const shownResults = () => [...doc.querySelectorAll('[data-testid="done"]')].map((e) => e.getAttribute('data-status'))

  for (const [status, transaction] of [['failed', OUTCOME_1.transaction], ['superseded', OUTCOME_1.transaction], ['retired', undefined]] as const)
    it(`the first of two payments ${status}: its notice shows beside the second, and stays beside the second’s outcome, until it is closed (#384)`, async () => {
      const bad: FlatOutcome = { ...OUTCOME_1, status, transaction }
      await writeStrict(db, 'settings', [{ key: noticesKey, value: [bad] }])
      F.readPendingFlat.mockResolvedValue(SECOND)
      await homeWith(bad)
      expect(shownResults()).toEqual([status])
      expect(q('result-dismiss')).not.toBeNull()
      // the second one paid
      await act(() => render(null, root as never))
      F.readPendingFlat.mockResolvedValue(undefined)
      await homeWith(OUTCOME_2)
      expect(shownResults()).toEqual(['paid', status])
      expect(doc.querySelectorAll('h2').map((e) => e.textContent)).toEqual(['Last transfer', 'Earlier transfer'])
      const close = doc.querySelectorAll('[data-testid="result-dismiss"]')
      expect(close).toHaveLength(2)
      await act(() => {
        close[1].click()
      })
      expect(shownResults()).toEqual(['paid'])
      await vi.waitFor(async () => expect(await setting(db, noticesKey)).toEqual([]))
      // read again, it stays closed, and the last one stays
      await act(() => render(null, root as never))
      await homeWith(OUTCOME_2)
      expect(shownResults()).toEqual(['paid'])
    })

  it('closed beside the pending payment, the notice doesn’t come back with the next read', async () => {
    const failed: FlatOutcome = { ...OUTCOME_1, status: 'failed' }
    await writeStrict(db, 'settings', [{ key: noticesKey, value: [failed] }])
    F.readPendingFlat.mockResolvedValue(SECOND)
    await homeWith(failed)
    await act(() => {
      q('result-dismiss')!.click()
    })
    expect(shownResults()).toEqual([])
    await vi.waitFor(async () => expect(await setting(db, noticesKey)).toEqual([]))
    await act(() => render(null, root as never))
    const reads = F.readFlat.mock.calls.length
    await mount('/')
    await until(() => F.readFlat.mock.calls.length > reads, 'the wallet read again')
    await settle()
    expect(shownResults()).toEqual([])
    F.readPendingFlat.mockResolvedValue(undefined)
    await act(() => render(null, root as never))
    await homeWith(OUTCOME_2)
    expect(shownResults()).toEqual(['paid'])
  })

  it('shows the same payment’s later outcome, under the same hash, after an earlier one was closed; a bare hash saved before hides nothing', async () => {
    const failed: FlatOutcome = { ...OUTCOME_1, status: 'failed', transaction: `0x${'55'.repeat(32)}` }
    await homeWith(failed, `${OUTCOME_1.hash}:paid:${OUTCOME_1.transaction}`)
    expect(q('done')?.getAttribute('data-status')).toBe('failed')
    await act(() => render(null, root as never))
    await homeWith(failed, failed.hash)
    expect(q('done')?.getAttribute('data-status')).toBe('failed')
  })

  it('has no Close where Activity doesn’t list the outcome: superseded and retired keep their only notice', async () => {
    await homeWith({ ...OUTCOME_1, status: 'superseded' })
    expect(q('result-dismiss')).toBeNull()
    await act(() => render(null, root as never))
    await homeWith({ ...OUTCOME_1, status: 'retired', transaction: undefined })
    expect(q('done')?.getAttribute('data-status')).toBe('retired')
    expect(q('result-dismiss')).toBeNull()
    await act(() => render(null, root as never))
    await homeWith({ ...OUTCOME_1, status: 'failed' })
    expect(q('result-dismiss')).not.toBeNull()
  })
})
