// BrowserWallet's creation under the panel over Home (screens/browser-wallet.tsx, createUnder):
// rendered in a small DOM (test/mini-dom.ts) with the flat-owner calls, the manager worker, the
// relayer's terms and WalletShell as stand-ins, and a fresh IndexedDB vault:
//   - each welcome door (/setup/start/create, /setup/start/wallet/next, /setup/start/safe/next,
//     /setup/device/phone, /setup/device/board) reaches confirmEnrollment and carries ReadyOver
//     over the reviewed Safe to /, then ends on its own ReadyAt once readFlat finishes;
//   - a failed creation drops the panel back to the review with its error, ends the manager
//     session, and leaves Hold ready to run again and succeed;
//   - before the review, the recovery words (#279): 24 made first, 12 on request, their check, and
//     the seed of the words written down given to prepareEnrollment; the manager worker's words
//     come from the core here.

import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { getAddress, parseEther } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { all, writeStrict } from '../src/lib/db'
import type { Enrollment, FlatAccount } from '../src/lib/flat-owner'
import { HOLD_MS } from '../src/ui'
import { flatManagerOps } from '../src/core/ops'
import { WORD_TEXTS } from '../src/screens/recovery-words'
import { freshDb, wasm } from './flat-helpers'
import { DomEvent, MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const F = vi.hoisted(() => ({
  connectFlat: vi.fn(),
  prepareEnrollment: vi.fn(),
  confirmEnrollment: vi.fn(),
  stored: vi.fn(),
  readFlat: vi.fn(),
  readPendingFlat: vi.fn(),
  lastFlatOutcome: vi.fn(),
  selectFlatNetwork: vi.fn(),
  flatRelayerTerms: vi.fn(),
  managerEnd: vi.fn(),
  managerCall: vi.fn(),
  shells: [] as { path: string; wallet: { account: FlatAccount; chain: number } | null }[],
}))

vi.stubEnv('DEV', true)
vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')

vi.mock('../src/core/flat-manager-client', () => ({
  flatManagerSession: () => ({ call: F.managerCall, end: F.managerEnd }),
}))
vi.mock('../src/lib/flat-relay', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-relay')>()),
  flatRelayerTerms: F.flatRelayerTerms,
}))
vi.mock('../src/lib/flat-owner', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-owner')>()),
  connectFlat: F.connectFlat,
  prepareEnrollment: F.prepareEnrollment,
  confirmEnrollment: F.confirmEnrollment,
  stored: F.stored,
  readFlat: F.readFlat,
  readPendingFlat: F.readPendingFlat,
  lastFlatOutcome: F.lastFlatOutcome,
  selectFlatNetwork: F.selectFlatNetwork,
}))
vi.mock('../src/screens/wallet-shell', async (orig) => ({
  ...(await orig<typeof import('../src/screens/wallet-shell')>()),
  WalletShell: (p: { path: string; wallet: { account: FlatAccount; chain: number } | null }) => {
    F.shells.push(p)
    return h(
      'main',
      { 'data-testid': 'wallet-shell', 'data-path': p.path, 'data-safe': p.wallet?.account.safe ?? '' },
      h('button', { type: 'button', 'data-testid': 'home-first' }, 'Account'),
    )
  },
}))

const { WalletContext } = await import('../src/wallet-context')
const { default: BrowserWallet } = await import('../src/screens/browser-wallet')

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
  for (let i = 0; i < 60; i++) {
    if (ready()) return
    await settle()
  }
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

async function holdConfirm() {
  const btn = q('wallet-confirm')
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

const shownWords = () => doc.querySelectorAll('.word-grid__word').map((w) => w.textContent)
const click = (el: MiniElement | null) => act(() => { el!.click() })
const count = () => q('words-screen')?.getAttribute('data-count')

/** Answers the check's three questions, `words` in mind. */
async function checkWords(words: string[]) {
  for (let i = 1; i <= 3; i++) {
    expect(q('word-check')!.textContent).toContain(`${i} of 3`)
    const at = Number(q('word-check')!.getAttribute('data-position'))
    await click(doc.querySelectorAll('[data-testid="check-choice"]').find((c) => c.textContent === words[at - 1])!)
  }
}

/** Walks from a setup route through network choice to the recovery words. */
async function reachWords(path: string) {
  await mount(path)
  await until(() => q('network-continue') !== null, `network choice on ${path}`)
  await click(q('network-continue'))
  await until(() => q('words-screen') !== null, `recovery words on ${path}`)
}

/** Walks from a setup route through network choice and the words to the review screen. */
async function reachReview(path: string) {
  await reachWords(path)
  const words = shownWords()
  await click(q('words-written'))
  await checkWords(words)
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
  for (const fn of [F.connectFlat, F.prepareEnrollment, F.confirmEnrollment, F.stored, F.readFlat, F.readPendingFlat, F.lastFlatOutcome, F.selectFlatNetwork, F.flatRelayerTerms, F.managerEnd, F.managerCall])
    fn.mockReset()
  F.managerCall.mockImplementation(async (op: string, args: never) => flatManagerOps(wasm)[op](args, () => {}))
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
    ['/setup/device/phone', 'more'],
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

    // A fresh visit to / does not replay the carried panel.
    await act(() => render(null, root as never))
    await mount('/')
    await until(() => F.readFlat.mock.calls.length === 2, 'second readFlat on /')
    expect(q('ready-over')).toBeNull()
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

describe('the recovery words before the review (#279)', () => {
  const CREATE = '/setup/start/create'
  const seedOf = (words: string[]) => (words.length === 24 ? wasm.phrase_to_seed : wasm.phrase_12_to_seed)(words.join(' '))
  /** the seed prepareEnrollment got, copied as it was at the call */
  let given: Uint8Array | undefined
  /** the vault's own record, there from the start (freshDb) */
  let vaultKey: string
  beforeEach(async () => {
    vaultKey = (await all<{ key: string }>(db, 'settings'))[0].key
    given = undefined
    F.prepareEnrollment.mockImplementation(async (...a: unknown[]) => {
      given = (a[4] as Uint8Array | undefined)?.slice()
      return REVIEW
    })
  })

  it('makes 24 words first, and only those; the seed written down reaches the enrollment and is then wiped', async () => {
    await reachWords(CREATE)
    expect(count()).toBe('24')
    expect(F.managerCall.mock.calls.map(([op, a]) => [op, a.seed.length])).toEqual([['flatManagerWords', 32]])
    expect(q('words-new')).toBeNull()
    expect(q('word-hint')).toBeNull()
    const words = shownWords()
    expect(words).toHaveLength(24)
    await click(q('words-written'))
    expect(F.prepareEnrollment).not.toHaveBeenCalled()
    await checkWords(words)
    await until(() => q('wallet-confirm') !== null, 'review')
    expect(given).toEqual(seedOf(words))
    expect(F.prepareEnrollment.mock.calls[0][4]).toEqual(new Uint8Array(32))
    expect(F.managerCall.mock.calls[0][1].seed).toEqual(new Uint8Array(32))
  })

  it('makes 12 on request, with the line on what they mean; back on 24 the same 24 show', async () => {
    await reachWords(CREATE)
    const long = shownWords()
    await click(q('word-swap'))
    await until(() => count() === '12', '12 words')
    const short = shownWords()
    expect(short).toHaveLength(12)
    expect(q('word-hint')!.textContent).toBe(WORD_TEXTS.hint)
    await click(q('word-swap'))
    await until(() => count() === '24', '24 words')
    expect(shownWords()).toEqual(long)
    await click(q('word-swap'))
    await until(() => count() === '12', '12 words again')
    expect(shownWords()).toEqual(short)
    expect(F.managerCall).toHaveBeenCalledTimes(2)
    await click(q('words-written'))
    await checkWords(short)
    await until(() => q('wallet-confirm') !== null, 'review')
    expect(given).toEqual(seedOf(short))
    expect(given).toHaveLength(16)
  })

  it('stops at a wrong pick until the words show again, the same ones; no keys are made meanwhile', async () => {
    await reachWords(CREATE)
    const words = shownWords()
    await click(q('words-written'))
    const at = Number(q('word-check')!.getAttribute('data-position'))
    await click(doc.querySelectorAll('[data-testid="check-choice"]').find((c) => c.textContent !== words[at - 1])!)
    expect(q('error')!.textContent).toBe(WORD_TEXTS.wrong(at))
    expect(q('word-check')!.hasAttribute('disabled')).toBe(true)
    await click(q('check-show-again'))
    expect(shownWords()).toEqual(words)
    expect(q('words-new')).toBeNull()
    expect(F.prepareEnrollment).not.toHaveBeenCalled()
  })

  it('words made after a reload say the ones before are no longer valid, and the browser keeps nothing of them (#118)', async () => {
    await reachWords(CREATE)
    const words = shownWords()
    await act(() => render(null, root as never))
    // the whole store but the vault's own record: a flag, and no word, seed or key
    const kept = async () => (await all<{ key: string }>(db, 'settings')).filter((r) => r.key !== vaultKey)
    expect(await kept()).toEqual([{ key: 'flat-words-shown', value: true }])
    await reachWords(CREATE)
    expect(shownWords()).not.toEqual(words)
    expect(q('words-new')!.textContent).toBe(WORD_TEXTS.replaced)
    // the keys made: the next setup starts without the note
    const now = shownWords()
    await click(q('words-written'))
    await checkWords(now)
    await until(() => q('wallet-confirm') !== null, 'review')
    expect(await kept()).toEqual([])
  })

  it('a failed enrollment tries again with the same words; words that can’t be made say so', async () => {
    F.prepareEnrollment.mockRejectedValueOnce(new Error('node unavailable'))
    await reachWords(CREATE)
    const words = shownWords()
    await click(q('words-written'))
    await checkWords(words)
    await until(() => q('error') !== null, 'the error')
    await click(doc.querySelectorAll('button').find((b) => b.textContent === 'Try again')!)
    await until(() => q('wallet-confirm') !== null, 'review')
    expect(given).toEqual(seedOf(words))

    await act(() => render(null, root as never))
    F.managerCall.mockRejectedValueOnce(new Error('No randomness here.'))
    await mount(CREATE)
    await until(() => q('network-continue') !== null, 'network choice')
    await click(q('network-continue'))
    await until(() => q('error') !== null, 'the failed make')
    expect(q('words-screen')).toBeNull()
    await click(doc.querySelectorAll('button').find((b) => b.textContent === 'Try again')!)
    await until(() => count() === '24', '24 words')
  })

  it('a wallet whose keys are saved but not confirmed goes straight to its review, as before', async () => {
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: {} }])
    vi.spyOn(await import('../src/lib/browser-profile'), 'assertWalletProfile').mockResolvedValue(undefined)
    F.stored.mockResolvedValue({ chain: CHAIN, enrolling: true })
    await mount(CREATE)
    await until(() => q('wallet-confirm') !== null, 'review')
    expect(F.managerCall).not.toHaveBeenCalled()
    expect(given).toBeUndefined()
  })
})
