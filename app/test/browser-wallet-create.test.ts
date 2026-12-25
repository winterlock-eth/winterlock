// BrowserWallet's creation under the panel over Home (screens/browser-wallet.tsx, createUnder):
// rendered in a small DOM (test/mini-dom.ts) with the flat-owner calls, the manager worker, the
// relayer's terms and WalletShell as stand-ins, and a fresh IndexedDB vault:
//   - each welcome door (/setup/start/create, /setup/start/wallet/next, /setup/start/safe/next,
//     /setup/device/board) reaches confirmEnrollment and carries ReadyOver
//     over the reviewed Safe to /, then ends on its own ReadyAt once readFlat finishes;
//   - /setup/device/phone reads the phone's setup code first, and starts no manager session;
//   - a failed creation drops the panel back to the review with its error, ends the manager
//     session, and leaves Start ready to run again and succeed.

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
  walletKeys: vi.fn(),
  recoveryWords: vi.fn(),
  chooseWords: vi.fn(),
  markWordsChecked: vi.fn(),
  readFlat: vi.fn(),
  readPendingFlat: vi.fn(),
  lastFlatOutcome: vi.fn(),
  selectFlatNetwork: vi.fn(),
  flatRelayerTerms: vi.fn(),
  managerEnd: vi.fn(),
  shells: [] as { path: string; wallet: { account: FlatAccount; chain: number; outcome?: VNode; ended?: number } | null }[],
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
  walletKeys: F.walletKeys,
  recoveryWords: F.recoveryWords,
  chooseWords: F.chooseWords,
  markWordsChecked: F.markWordsChecked,
  readFlat: F.readFlat,
  readPendingFlat: F.readPendingFlat,
  lastFlatOutcome: F.lastFlatOutcome,
  selectFlatNetwork: F.selectFlatNetwork,
}))
vi.mock('../src/screens/signer-exchange', () => ({
  SignerExchange: () => null,
  SetupCodeReader: ({ onRead }: { onRead: (manager: string) => void }) =>
    h('button', { type: 'button', 'data-testid': 'read-code', onClick: () => onRead('0x5678') }, 'Read'),
}))
vi.mock('../src/screens/wallet-shell', async (orig) => ({
  ...(await orig<typeof import('../src/screens/wallet-shell')>()),
  WalletShell: (p: { path: string; wallet: { account: FlatAccount; chain: number; outcome?: VNode; ended?: number } | null }) => {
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
const { PAYMENT_SAVED } = await import('../src/lib/flat-owner')

const CHAIN = 84532
const OWNER = getAddress('0x0000000000000000000000000000000000000a11')
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const DEVICE = '0x1234' as const
const REVIEW: Enrollment = { chain: CHAIN, owner: OWNER, safe: SAFE, device: DEVICE }
const ACCOUNT: FlatAccount = { owner: OWNER, safe: SAFE, nonce: 1n, balance: parseEther('0.05'), registration: '0x01' }
const LOCAL = { chain: CHAIN, client: {} as never, send: {} as never }

/** What the sealed keys say of the setup, and sample words, none in another's place. */
const KEYS = { words: 24 as 24 | 12, checked: false, unwritten: false }
const sample = (n: number) => Array.from({ length: n }, (_, i) => `w${n}x${i + 1}`)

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

async function start() {
  const btn = q('wallet-confirm')
  expect(btn?.textContent, 'Start').toBe('Start')
  await act(async () => btn!.click())
}

/** The hold that starts a phone's setup, by the clock: a faked one would also keep back what the
 * database schedules once the hold is done, and lose it when the real one returns. */
async function holdConfirm() {
  const btn = q('wallet-confirm')
  expect(btn, 'Hold button').not.toBeNull()
  await act(async () => {
    btn!.dispatchEvent(new DomEvent('pointerdown', { bubbles: true }))
    await new Promise((resolve) => setTimeout(resolve, HOLD_MS + 50))
  })
}

/** Answers the check: each asked word from its own choices. */
async function check(n: number) {
  for (let i = 0; i < 3; i++) {
    const at = q('word-check')!.getAttribute('data-position')
    const right = doc.querySelectorAll('[data-testid="check-choice"]').find((b) => b.textContent === `w${n}x${at}`)!
    await act(() => right.click())
  }
}

/** Walks from a setup route through network choice to the review screen. */
async function reachReview(path: string) {
  await mount(path)
  await until(() => q('network-continue') !== null, `network choice on ${path}`)
  await act(() => {
    q('network-continue')!.click()
  })
  await until(() => q('words-written') !== null, `words on ${path}`)
  await act(() => q('words-written')!.click())
  await check(24)
  await act(() => q('words-next')!.click())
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
  for (const fn of [F.connectFlat, F.prepareEnrollment, F.preparePhoneEnrollment, F.confirmEnrollment, F.stored, F.walletKeys, F.recoveryWords, F.chooseWords, F.markWordsChecked, F.readFlat, F.readPendingFlat, F.lastFlatOutcome, F.selectFlatNetwork, F.flatRelayerTerms, F.managerEnd])
    fn.mockReset()
  F.connectFlat.mockResolvedValue(LOCAL)
  KEYS.words = 24
  KEYS.checked = false
  KEYS.unwritten = false
  F.prepareEnrollment.mockResolvedValue(REVIEW)
  F.walletKeys.mockImplementation(async () => ({ chain: CHAIN, enrolling: true, restoring: false, ...KEYS }))
  F.recoveryWords.mockImplementation(async () => ({ words: sample(KEYS.words), checked: KEYS.checked, replaceable: KEYS.unwritten }))
  F.chooseWords.mockImplementation(async (_env, _manager, _local, n) => void (KEYS.words = n))
  F.markWordsChecked.mockImplementation(async () => {
    KEYS.checked = true
    KEYS.unwritten = false
  })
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
    ['/setup/device/board', 'more'],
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
    await start()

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

    // A fresh visit to / does not replay the carried panel.
    await act(() => render(null, root as never))
    await mount('/')
    await until(() => F.readFlat.mock.calls.length === 2, 'second readFlat on /')
    expect(q('ready-over')).toBeNull()
  })

  it('the phone’s setup reads its code first and signs nothing here', async () => {
    const review: Enrollment = { chain: CHAIN, owner: OWNER, safe: SAFE, phone: '0x5678' }
    F.preparePhoneEnrollment.mockResolvedValue(review)
    F.confirmEnrollment.mockImplementation(async (env, _manager, _local, { chain }) => {
      await writeStrict(env.db, 'settings', [{ key: 'flat-owner.v1', value: { chain } }])
      return { ...ACCOUNT, holder: 'phone' }
    })
    F.stored.mockResolvedValue({ chain: CHAIN })
    // the phone has the words: none here to show or check
    F.walletKeys.mockResolvedValue({ chain: CHAIN, words: null, checked: true, enrolling: false, restoring: false, unwritten: false })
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
    expect(root.textContent).not.toContain('Only your 24 words can restore this wallet.')
    expect(q('words-written')).toBeNull()
    location.hash = '#/setup/device/phone'
    await holdConfirm()
    await until(() => location.hash === '/', 'navigation to /')
    expect(F.confirmEnrollment.mock.calls[0][3]).toEqual(review)
    await mount('/')
    await until(() => q('ready-over')?.getAttribute('data-at') === 'phone', 'ReadyOver end phone')
    expect(F.managerEnd).not.toHaveBeenCalled()
  })

  it('returns to the review on a failed creation with Start able to run again', async () => {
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
    await start()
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
    await start()
    await until(() => F.confirmEnrollment.mock.calls.length === 2, 'second confirmEnrollment')
    expect(q('ready-over')?.getAttribute('data-at')).toBe('creating')

    second.resolve(ACCOUNT)
    await until(() => location.hash === '/', 'navigation to / after retry')
    expect(F.managerEnd).toHaveBeenCalledTimes(endsBefore + 2)

    await mount('/')
    await until(() => q('ready-over')?.getAttribute('data-at') === 'create', 'ReadyOver end create')
  })
})

describe('a setup and its words', () => {
  const saved = () => writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: { chain: CHAIN } }])
  const words = () => doc.querySelectorAll('.word-grid__word').map((w) => w.textContent)

  it('nothing is made before the words are checked: / is the welcome, and the setup goes on with the same words', async () => {
    await saved()
    KEYS.unwritten = true
    F.stored.mockResolvedValue({ chain: CHAIN, enrolling: true })
    await mount('/')
    await until(() => q('welcome') !== null, 'welcome')
    expect(F.recoveryWords).not.toHaveBeenCalled()
    await mount('/setup/start/create')
    await until(() => q('words-written') !== null, 'words')
    expect(q('network-choice')).toBeNull()
    expect(words()).toEqual(sample(24))
    expect(F.confirmEnrollment).not.toHaveBeenCalled()
    // words checked: the last screen, at / too
    KEYS.checked = true
    KEYS.unwritten = false
    await act(() => render(null, root as never))
    await mount('/')
    await until(() => q('wallet-confirm') !== null, 'the last screen')
  })

  it('an earlier version’s half-made wallet: its 12 words, no other count, no way past the check', async () => {
    await saved()
    F.stored.mockResolvedValue({ chain: CHAIN, enrolling: true })
    Object.assign(KEYS, { words: 12, checked: false, unwritten: false })
    await mount('/')
    await until(() => q('words-written') !== null, 'words')
    expect(words()).toEqual(sample(12))
    expect(q('word-swap')).toBeNull()
    expect(q('wallet-confirm')).toBeNull()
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

  it('on Home: a transaction or cancellation delivered has the wallet read again, and Home\'s own reads with it (#324)', async () => {
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: { chain: CHAIN } }])
    F.stored.mockResolvedValue({ chain: CHAIN })
    F.readFlat.mockResolvedValue(ACCOUNT)
    await deliveredOn('/')
    await until(() => F.readFlat.mock.calls.length === 2, 'the wallet read again')
    await settle()
    expect(F.shells.at(-1)!.wallet!.ended).toBe(1)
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

  it('has a Close whatever the outcome, as Activity lists each: superseded and retired too (#382)', async () => {
    for (const o of [{ status: 'superseded' }, { status: 'retired', transaction: undefined }, { status: 'failed' }] as const) {
      await homeWith({ ...OUTCOME_1, ...o })
      expect(q('done')?.getAttribute('data-status')).toBe(o.status)
      expect(q('result-dismiss')).not.toBeNull()
      await act(() => render(null, root as never))
    }
    // no transaction where there has to be one: Activity can't list it
    await homeWith({ ...OUTCOME_1, status: 'superseded', transaction: undefined })
    expect(q('done')?.getAttribute('data-status')).toBe('superseded')
    expect(q('result-dismiss')).toBeNull()
  })
})
