// The flat wallet's pending screen (screens/wallet-send.tsx) once its transaction is on chain and
// waits for its block to be final: one sentence says what it did, and the screen checks the receipt
// again by itself, read-only, until the outcome is final; then it moves on as after Check receipt.
// It never resends, signs or cancels by itself. And the fees on the pending and done screens show a
// few digits, rounded up, exact in their title. Nothing here renders preact: the screen is called as
// a function, its effects kept and run by hand, its tree walked with the frame left out.

import { type Address, type Hex, getAddress, parseEther, zeroAddress } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'

// `seed`: a state's value in place of its first one, by the order of the screen's useState calls
// (`n` counts them), as after a click the test can't make; `sets`: what its states were set to, by
// the same order; `refs`: the refs in the order made, for
// an effect that needs its element
const hooks = vi.hoisted(() => ({ effects: [] as (() => void | (() => void))[], n: 0, seed: new Map<number, unknown>(), sets: [] as [number, unknown][], refs: [] as { current: unknown }[] }))
const { ENV, LOCAL } = vi.hoisted(() => ({ ENV: { db: {} as IDBDatabase, core: {} }, LOCAL: { chain: 84532 } }))
vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => {
    const i = hooks.n++
    return [hooks.seed.has(i) ? hooks.seed.get(i) : typeof v === 'function' ? (v as () => unknown)() : v, (x: unknown) => { hooks.sets.push([i, x]) }]
  },
  useEffect: (f: () => void | (() => void)) => { hooks.effects.push(f) },
  useLayoutEffect: () => {},
  useRef: (v: unknown) => {
    const ref = { current: v }
    hooks.refs.push(ref)
    return ref
  },
  useContext: () => undefined,
  useId: () => 'id',
}))
vi.mock('../src/wallet-context', () => ({ useWallet: () => ({ env: ENV }) }))
vi.mock('../src/lib/recipient-book', async (orig) => ({
  ...(await orig<typeof import('../src/lib/recipient-book')>()),
  recordRecipient: vi.fn(async () => {}),
}))
vi.mock('../src/lib/flat-owner', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-owner')>()),
  connectFlat: vi.fn(async () => LOCAL),
  resolveFlatPayment: vi.fn(),
  resumeFlatPayment: vi.fn(),
  cancelPendingFlat: vi.fn(),
  flatPayment: vi.fn(),
  readFlat: vi.fn(),
  readPendingFlat: vi.fn(),
}))
vi.mock('../src/lib/flat-relay', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-relay')>()),
  quoteFlat: vi.fn(),
}))

import { PAYMENT_SAVED, cancelPendingFlat, flatPayment, readFlat, readPendingFlat, resolveFlatPayment, resumeFlatPayment } from '../src/lib/flat-owner'
import { FlatWaitingError } from '../src/lib/flat-receipt'
import { quoteFlat } from '../src/lib/flat-relay'
import { recordRecipient } from '../src/lib/recipient-book'
import { sendWaiting } from '../src/lib/send-routes'
import { submit, submitClock, submitSeen, submitStrip } from '../src/lib/submit-strip'
import { type PendingTransfer, RECHECK_FAILURES, RECHECK_MS, TransferResult, WalletSend, checkWaiting, includedText, keepChecking, otherText, waitingPayments } from '../src/screens/wallet-send'
import { Screen } from '../src/ui'

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const TO = getAddress('0x000000000000000000000000000000000000dEaD')
const HASH = `0x${'ab'.repeat(32)}` as Hex
const FEE = 362617541722300n

const wallet = { safe: SAFE, owner: SAFE, nonce: 1n, balance: parseEther('0.0025') } as never
const pending = (included?: PendingTransfer['included']): PendingTransfer => ({
  safe: SAFE, receiver: TO, to: TO, value: parseEther('0.0001'), nonce: 0n, hash: HASH, total: FEE,
  intent: { kind: 'eth', to: TO, value: parseEther('0.0001'), nonce: 0n }, original: undefined, included,
} as never)

type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (n.type === Screen) return { type: 'main', props: { ...n.props, children: expand(n.props.children) } }
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const one = (tree: unknown, id: string) => find(tree, (n) => n.props['data-testid'] === id)[0]

/** The pending screen drawn once: its tree, and its own effects started (their cleanups kept). */
function open(p: PendingTransfer, reopen = vi.fn(), at = wallet, reload = vi.fn()) {
  vi.mocked(readPendingFlat).mockImplementation(async (_env, _local, expected) => waitingPayments(p).find((x) => x.hash === expected) ?? p)
  hooks.effects.length = 0
  hooks.n = 0
  const out = WalletSend({ wallet: at, chain: 84532, pending: p, reopen, reload })
  const effects = hooks.effects.splice(0)
  const tree = expand(out)
  const cleanups = effects.map((f) => f()).filter((c): c is () => void => typeof c === 'function')
  return { tree, reopen, close: () => cleanups.forEach((c) => c()) }
}

/** The pending screen with its nonce still open: what it shows, its effects left unstarted. */
const openWallet = { safe: SAFE, owner: SAFE, nonce: 0n, balance: parseEther('0.0025') } as never
function openAt(p: PendingTransfer) {
  hooks.effects.length = 0
  hooks.n = 0
  return expand(WalletSend({ wallet: openWallet, chain: 84532, pending: p, reopen: vi.fn(), reload: vi.fn() }))
}
/** The order of the cancellation under review among the screen's states: after useAction's five,
 * the screen's to, amount and review (wallet-send.tsx, WalletSend). */
const CANCEL_STATE = 8
const REVIEW = { wallet: openWallet, quote: { total: FEE, receiver: TO } }

beforeEach(() => {
  vi.useFakeTimers()
  vi.mocked(resolveFlatPayment).mockReset()
  vi.mocked(readPendingFlat).mockReset().mockResolvedValue({ hash: HASH } as never)
  hooks.seed.clear()
  hooks.sets.length = 0
})
afterEach(() => {
  vi.useRealTimers()
})

describe('the pending screen, its transaction on chain', () => {
  const included = { transaction: `0x${'cd'.repeat(32)}` as Hex, block: 72269714n, status: 'paid' as const }

  it('says in one sentence that it paid, final in a few minutes, and no more that it may still execute', () => {
    const { tree, close } = open(pending(included))
    close()
    expect(text(one(tree, 'pending-included'))).toBe('Paid in block 72269714. Final in a few minutes.')
    expect(text(tree)).not.toContain('Already signed')
    expect(one(tree, 'pending-kind')).toBeUndefined()
    expect(text(tree)).not.toContain('may still execute')
    // the button stays, for whoever wants to check now
    expect(one(tree, 'check-receipt')).toBeDefined()
  })

  it('names what ran by the outcome it will record', () => {
    const at = (status?: 'paid' | 'cancelled' | 'failed' | 'superseded', kind: 'eth' | 'call' = 'eth') =>
      includedText(kind, { transaction: included.transaction, block: 5n, status }).split('.')[0]
    expect([at('paid'), at('paid', 'call'), at('cancelled'), at('failed'), at('superseded'), at()]).toEqual([
      'Paid in block 5', 'Executed in block 5', 'Cancelled in block 5', 'Failed in block 5, and its nonce is used',
      'Another transaction used this nonce in block 5', 'A transaction used this nonce in block 5',
    ])
  })

  it('one that failed there, or was replaced, still waits: nothing says it is done', () => {
    for (const status of ['failed', 'superseded', undefined] as const) {
      const { tree, close } = open(pending({ ...included, status }))
      close()
      expect(text(one(tree, 'pending-included')), String(status)).toContain('Waiting for the network to confirm it')
      expect(text(tree)).not.toContain('Final in a few minutes')
    }
  })

  it('checks the receipt again by itself, read-only, and moves on once it is final', async () => {
    vi.mocked(resolveFlatPayment)
      .mockRejectedValueOnce(FlatWaitingError.at(72269714n))
      .mockResolvedValueOnce({ status: 'paid', hash: HASH, safe: SAFE, nonce: '0', transaction: included.transaction, refund: String(FEE) })
    const { reopen, close } = open(pending(included))
    try {
      await vi.advanceTimersByTimeAsync(RECHECK_MS - 1)
      expect(resolveFlatPayment).not.toHaveBeenCalled()
      // the first recheck, with no click: still waiting, and the screen stays
      await vi.advanceTimersByTimeAsync(1)
      expect(resolveFlatPayment).toHaveBeenCalledTimes(1)
      expect(vi.mocked(resolveFlatPayment).mock.calls[0].slice(0, 3)).toEqual([ENV, LOCAL, HASH])
      expect(reopen).not.toHaveBeenCalled()
      // the second: final, and paid: the screen moves on to the done state
      await vi.advanceTimersByTimeAsync(RECHECK_MS)
      expect(resolveFlatPayment).toHaveBeenCalledTimes(2)
      expect(reopen).toHaveBeenCalledOnce()
      // never the resend, a new signature or a cancellation
      expect(resumeFlatPayment).not.toHaveBeenCalled()
      expect(flatPayment).not.toHaveBeenCalled()
      expect(cancelPendingFlat).not.toHaveBeenCalled()
    } finally {
      close()
    }
    // closed, it checks no more
    await vi.advanceTimersByTimeAsync(10 * RECHECK_MS)
    expect(resolveFlatPayment).toHaveBeenCalledTimes(2)
  })

  it('checks by itself too once the Safe’s nonce has moved past the payment, its block not seen yet, on one timer', async () => {
    vi.mocked(resolveFlatPayment).mockResolvedValueOnce({ status: 'superseded', hash: HASH, safe: SAFE, nonce: '0', transaction: included.transaction })
    vi.mocked(recordRecipient).mockClear()
    const { reopen, close } = open(pending())
    await vi.advanceTimersByTimeAsync(RECHECK_MS)
    expect(resolveFlatPayment).toHaveBeenCalledOnce()
    // another transaction used the nonce: recorded, nobody paid, and the screen moves on
    expect(reopen).toHaveBeenCalledOnce()
    expect(recordRecipient).not.toHaveBeenCalled()
    await vi.advanceTimersByTimeAsync(10 * RECHECK_MS)
    close()
    expect(resolveFlatPayment).toHaveBeenCalledOnce()
    expect(resumeFlatPayment).not.toHaveBeenCalled()
    expect(flatPayment).not.toHaveBeenCalled()
    expect(cancelPendingFlat).not.toHaveBeenCalled()
  })

  it('doesn’t check by itself while the transaction isn’t on chain', async () => {
    const { tree, close } = open(pending(), vi.fn(), openWallet)
    await vi.advanceTimersByTimeAsync(10 * RECHECK_MS)
    close()
    expect(resolveFlatPayment).not.toHaveBeenCalled()
    expect(resumeFlatPayment).not.toHaveBeenCalled()
    expect(text(one(tree, 'pending-kind'))).toBe('This payment may still execute. Check its receipt before sending again.')
    expect(one(tree, 'pending-included')).toBeUndefined()
  })

  it('while the nonce is still open, the pinned foot holds Hold to resend, Check receipt and Cancel tx', () => {
    const tree = openAt(pending())
    const foot = one(tree, 'pending-foot')
    expect(String(foot.props.class).split(' ')).toContain('screen-foot')
    expect(find(foot, (n) => n.props.class === 'screen-foot--pending')).toHaveLength(1)
    expect(text(one(foot, 'retry-payment'))).toContain('Hold to resend')
    expect(text(one(foot, 'check-receipt'))).toBe('Check receipt')
    expect(text(one(foot, 'review-cancel'))).toBe('Cancel tx')
  })

  it('says what holding resend submits again, in the words the release uses for each kind: payment, transaction or cancellation', () => {
    const note = (p: PendingTransfer) => text(one(openAt(p), 'pending-resend-note'))
    const call = { kind: 'call' as const, to: TO, value: 0n, data: '0x12345678' as Hex, nonce: 0n }
    const token = { kind: 'erc20' as const, token: { address: TO, symbol: 'TST', decimals: 6 }, to: TO, amount: 1n, nonce: 0n }
    const cancellation = { ...pending(), intent: { kind: 'cancel', nonce: 0n }, to: SAFE, value: 0n, original: { hash: `0x${'ef'.repeat(32)}`, to: TO, value: parseEther('0.0001'), intent: pending().intent } } as never
    expect(note(pending())).toBe('Holding resend asks the relayer to send the same signed payment again without a new signature.')
    // with no relayer (Anvil), the wallet submits it itself
    expect(note({ ...pending(), receiver: zeroAddress })).toBe('Holding resend submits the same signed payment again without a new signature.')
    expect(note({ ...pending(), intent: token } as never)).toBe('Holding resend asks the relayer to send the same signed payment again without a new signature.')
    expect(note({ ...pending(), intent: call } as never)).toBe('Holding resend asks the relayer to send the same signed transaction again without a new signature.')
    expect(note(cancellation)).toBe('Holding resend asks the relayer to send the same signed cancellation again without a new signature.')
    // the nonce used: nothing to resend, and no note
    expect(one(open(pending()).tree, 'pending-resend-note')).toBeUndefined()
  })

  it('shows what a button did in the foot, above the buttons: the step while it runs, the error after', () => {
    // useAction's first two states: the step and the error
    hooks.seed.set(0, { label: 'Checking each signing registration' })
    const running = openAt(pending())
    expect(text(one(one(running, 'pending-foot'), 'progress'))).toBe('Checking each signing registration…')
    expect(one(one(running, 'pending-panel'), 'progress')).toBeUndefined()
    hooks.seed.clear()
    hooks.seed.set(1, 'The nonce is still open. The signed transaction may execute.')
    const failed = openAt(pending())
    const foot = one(failed, 'pending-foot')
    expect(text(one(foot, 'error'))).toBe('The nonce is still open. The signed transaction may execute.')
    expect(one(one(failed, 'pending-panel'), 'error')).toBeUndefined()
    // before the buttons, which stay where they are
    expect(kids(foot).flat().findIndex((n) => isNode(n) && n.props['data-testid'] === 'error')).toBeLessThan(kids(foot).flat().findIndex((n) => isNode(n) && n.props.class === 'screen-foot--pending'))
  })

  it('brings the cancellation to review into view with the focus, and the foot’s height into the page’s scroll padding', () => {
    hooks.seed.set(CANCEL_STATE, REVIEW)
    hooks.effects.length = hooks.refs.length = hooks.n = 0
    WalletSend({ wallet: openWallet, chain: 84532, pending: pending(), reopen: vi.fn(), reload: vi.fn() })
    const effects = hooks.effects.splice(0)
    const calls: unknown[] = []
    // the screen's own refs: the review, then the foot's buttons
    const [review, foot] = hooks.refs.slice(-2)
    review.current = { focus: (o: unknown) => calls.push(['focus', o]), scrollIntoView: (o: unknown) => calls.push(['scroll', o]) }
    foot.current = { parentElement: { offsetHeight: 145 } }
    const style = { scrollPaddingBottom: '' }
    vi.stubGlobal('document', { documentElement: { style } })
    vi.stubGlobal('ResizeObserver', class {
      constructor(private seen: () => void) {}
      observe() { this.seen() }
      disconnect() {}
    })
    try {
      const cleanups = effects.map((f) => f())
      // no smooth asked for by name: the page's own scrolling, which is at once with reduced motion
      expect(calls).toEqual([['focus', { preventScroll: true }], ['scroll', { block: 'start' }]])
      expect(style.scrollPaddingBottom).toBe('145px')
      cleanups.forEach((c) => c?.())
      expect(style.scrollPaddingBottom).toBe('')
    } finally {
      vi.unstubAllGlobals()
    }
  })

  it('while a cancellation is reviewed, its hold is the only one, in the foot: no resend in reach; Check receipt stays, Cancel tx steps aside', () => {
    hooks.seed.set(CANCEL_STATE, REVIEW)
    const tree = openAt(pending())
    const review = one(tree, 'cancel-review')
    expect(review).toBeDefined()
    // the cancellation fee's recipient, with the copy icon as the other addresses
    expect(find(review, (n) => String(n.props.class ?? '').split(' ').includes('addr__copy--icon'))).toHaveLength(1)
    const foot = one(tree, 'pending-foot')
    expect(foot).toBeDefined()
    expect(text(one(foot, 'check-receipt'))).toBe('Check receipt')
    expect(text(one(foot, 'hold-cancel'))).toContain('Hold to sign the cancellation')
    expect(one(tree, 'retry-payment')).toBeUndefined()
    expect(one(tree, 'pending-resend-note')).toBeUndefined()
    expect(one(tree, 'review-cancel')).toBeUndefined()
    // the way back to the payment, in the review
    expect(text(review)).toContain('Keep the transaction')
    // one payment saved: nothing is said of a later one
    expect(one(review, 'cancel-later')).toBeUndefined()
  })

  it('a cancellation’s review says that a later payment already signed isn’t cancelled with it', () => {
    hooks.seed.set(CANCEL_STATE, REVIEW)
    const later = { ...pending(), nonce: 1n, hash: `0x${'77'.repeat(32)}` }
    const tree = openAt({ ...pending(), other: later } as PendingTransfer)
    expect(text(one(one(tree, 'cancel-review'), 'cancel-later'))).toBe('It does not cancel your payment at Safe nonce 1: that one stays signed and can still execute after the cancellation.')
  })

  it('uses copy icons instead of text Copy buttons on Pending transfer and TransferResult, and supports dismissing Last transfer', () => {
    const hasClass = (cls: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(cls)
    const callPending: PendingTransfer = {
      ...pending(),
      intent: { kind: 'call', to: TO, value: 0n, data: '0x12345678', nonce: 0n },
      original: { hash: `0x${'ef'.repeat(32)}` as Hex, to: TO, value: 0n, intent: { kind: 'call', to: TO, value: 0n, data: '0x12345678', nonce: 0n } },
    } as never
    const { tree, close } = open(callPending)
    close()
    // Calls, From, Fee recipient, Safe transaction hash, Original Safe transaction hash
    expect(find(tree, hasClass('addr__copy'))).toHaveLength(0)
    expect(find(tree, hasClass('addr__copy--icon'))).toHaveLength(5)

    const result = {
      status: 'paid' as const,
      hash: HASH,
      safe: SAFE,
      nonce: '0',
      transaction: `0x${'cd'.repeat(32)}` as Hex,
      refund: '362617541707497',
      payment: { kind: 'eth' as const, to: TO as Address, value: String(parseEther('0.0001')) },
    }
    const withoutDismiss = expand(TransferResult({ result }))
    expect(find(withoutDismiss, hasClass('addr__copy'))).toHaveLength(0)
    // Paid to, Transaction hash, Safe transaction hash
    expect(find(withoutDismiss, hasClass('addr__copy--icon'))).toHaveLength(3)
    expect(one(withoutDismiss, 'result-dismiss')).toBeUndefined()

    const onDismiss = vi.fn()
    const withDismiss = expand(TransferResult({ result, onDismiss }))
    const closeBtn = one(withDismiss, 'result-dismiss')
    expect(closeBtn).toBeDefined()
    expect(text(closeBtn)).toBe('Close')
    expect(closeBtn.props.class).toBe('btn btn--secondary')
    ;(closeBtn.props.onClick as () => void)()
    expect(onDismiss).toHaveBeenCalledOnce()
  })
})

describe('fees', () => {
  // the amounts (ui.tsx, Amount): a span with data-value and a title; an address in blocks has no title
  const amount = (n: unknown) => find(n, (x) => x.type === 'span' && typeof x.props['data-value'] === 'string' && typeof x.props.title === 'string')
  it('show a few digits, rounded up, exact in their title, while the amount paid stays exact', () => {
    const { tree, close } = open(pending({ transaction: HASH, block: 5n, status: 'paid' }))
    close()
    // the total at most: the amount and the fee as shown, so that the figures add up
    expect(text(one(tree, 'relayer-cost'))).toBe('Maximum fee 0.000363 ETH. Total at most 0.000463 ETH.')
    const [max, total] = amount(one(tree, 'relayer-cost'))
    expect(max.props).toMatchObject({ 'data-value': String(FEE), title: '0.0003626175417223 ETH' })
    expect(total.props).toMatchObject({ 'data-value': String(parseEther('0.000463')), title: '0.000463 ETH' })

    const done = expand(TransferResult({ result: {
      status: 'paid', hash: HASH, safe: SAFE, nonce: '0', transaction: HASH, refund: '362617541707497',
      payment: { kind: 'eth', to: TO as Address, value: String(parseEther('0.0001')) },
    } }))
    expect(text(done)).toContain('Safe nonce 0 · Fee 0.000363 ETH')
    expect(amount(done).map((n) => n.props)).toMatchObject([{ 'data-value': '362617541707497', title: '0.000362617541707497 ETH' }])
    expect(text(done)).toContain('Paid 0.0001 ETH to')
  })
})

describe('the second signed payment, on the pending screen (#364)', () => {
  it('in a block: what it did, by its nonce, and the wait; behind one a reorganization dropped: still signed, and after it', () => {
    const at = { ...pending(), nonce: 4n }
    expect(otherText({ ...at, included: { transaction: HASH, block: 7n, status: 'paid' } })).toBe('Safe nonce 4: Paid in block 7. Final in a few minutes.')
    expect(otherText(at)).toBe('Your payment at Safe nonce 4 stays signed. It can execute only after this one.')
  })
})

describe('two signed payments saved, the pending screen’s own checks (#364)', () => {
  const FIRST = `0x${'c1'.repeat(32)}` as Hex
  const included = (block: bigint) => ({ transaction: `0x${'cd'.repeat(32)}` as Hex, block, status: 'paid' as const })
  const first = { ...pending(included(7n)), hash: FIRST, nonce: 0n }
  const second = { ...pending(included(8n)), nonce: 1n }
  const two = { ...second, other: first } as PendingTransfer
  const past = { safe: SAFE, owner: SAFE, nonce: 2n, balance: parseEther('0.0025') } as never
  /** The order of the error among the screen's states (useAction's second). */
  const ERROR = 1
  const errors = () => hooks.sets.filter(([i, v]) => i === ERROR && v).map(([, v]) => v)
  /** When each payment was checked, in seconds after the screen opened. */
  function checks(answer: (hash: Hex) => Promise<never>) {
    const at: Record<string, number[]> = { [FIRST]: [], [HASH]: [] }
    const start = Date.now()
    vi.mocked(resolveFlatPayment).mockImplementation(async (_env, _local, hash) => {
      at[hash].push((Date.now() - start) / 1000)
      return answer(hash)
    })
    return at
  }
  const nothingSent = () => {
    expect(resumeFlatPayment).not.toHaveBeenCalled()
    expect(flatPayment).not.toHaveBeenCalled()
    expect(cancelPendingFlat).not.toHaveBeenCalled()
  }
  const outcome = (hash: Hex, status: 'paid' | 'superseded') => ({ status, hash, safe: SAFE, nonce: '0', transaction: included(7n).transaction }) as never

  it('the first settles: the wallet is read again and the screen stays on the second, checked on its own timer', async () => {
    const at = checks(async (hash) => {
      if (hash === FIRST) return outcome(FIRST, 'paid')
      throw FlatWaitingError.at(8n)
    })
    const reload = vi.fn()
    const { tree, reopen, close } = open(two, vi.fn(), past, reload)
    expect(text(one(tree, 'pending-other'))).toBe('Safe nonce 0: Paid in block 7. Final in a few minutes.')
    await vi.advanceTimersByTimeAsync(3 * RECHECK_MS)
    close()
    expect(at).toEqual({ [FIRST]: [20], [HASH]: [20, 40, 60] })
    expect(reload).toHaveBeenCalledOnce()
    expect(reopen).not.toHaveBeenCalled()
    expect(errors()).toEqual([])
    nothingSent()
  })

  it('the first fails repeatedly: its waits double and it stops after six, named by its nonce, while the second is still checked every 20 s', async () => {
    const at = checks(async (hash) => {
      throw hash === FIRST ? new Error('No history.') : FlatWaitingError.at(8n)
    })
    const reload = vi.fn()
    const { reopen, close } = open(two, vi.fn(), past, reload)
    await vi.advanceTimersByTimeAsync(2 * 60 * 60_000)
    close()
    expect(at[FIRST]).toEqual([20, 60, 140, 300, 620, 1260])
    expect(at[HASH]).toEqual(Array.from({ length: 360 }, (_, i) => 20 * (i + 1)))
    expect(errors()).toEqual(['Safe nonce 0: No history.'])
    expect(reload).not.toHaveBeenCalled()
    expect(reopen).not.toHaveBeenCalled()
    nothingSent()
  })

  it('the second is superseded once the first is recorded: Home, nobody learnt as paid', async () => {
    vi.mocked(recordRecipient).mockClear()
    const at = checks(async () => outcome(HASH, 'superseded'))
    const { reopen, close } = open(second as PendingTransfer, vi.fn(), past)
    await vi.advanceTimersByTimeAsync(10 * RECHECK_MS)
    close()
    expect(at).toEqual({ [FIRST]: [], [HASH]: [20] })
    expect(reopen).toHaveBeenCalledOnce()
    expect(recordRecipient).not.toHaveBeenCalled()
    nothingSent()
  })

  it('checks only the one that may settle: the first in a block, the second not sent on; and neither while the first’s nonce is open again', async () => {
    const at = checks(async () => { throw FlatWaitingError.at(7n) })
    const next = { ...second, included: undefined, other: first } as PendingTransfer
    open(next, vi.fn(), wallet)
    await vi.advanceTimersByTimeAsync(RECHECK_MS)
    expect(at).toEqual({ [FIRST]: [20], [HASH]: [] })
    vi.clearAllTimers()
    const dropped = { ...first, included: undefined, other: { ...second, included: undefined } } as PendingTransfer
    open(dropped, vi.fn(), openWallet)
    await vi.advanceTimersByTimeAsync(10 * RECHECK_MS)
    expect(at).toEqual({ [FIRST]: [20], [HASH]: [] })
  })

  it('a hold belongs to its payment: shown another one, the screen has a new button, not the one being held', () => {
    const key = (p: PendingTransfer) => {
      hooks.n = 0
      const out = WalletSend({ wallet: openWallet, chain: 84532, pending: p, reopen: vi.fn(), reload: vi.fn() })
      return (find(out, (n) => n.props.testid === 'retry-payment')[0] as unknown as { key: string }).key
    }
    const [a, b] = [{ ...pending(), hash: FIRST } as PendingTransfer, pending()]
    expect(key(a)).toBe(key({ ...a }))
    expect(key(a)).not.toBe(key(b))
  })

  it('a cancellation reviewed at one nonce is never the review of the payment at another', () => {
    hooks.seed.set(CANCEL_STATE, { ...REVIEW, wallet: past })
    const tree = openAt({ ...first, included: undefined, other: { ...second, included: undefined } } as PendingTransfer)
    expect(one(tree, 'cancel-review')).toBeUndefined()
    expect(one(tree, 'hold-cancel')).toBeUndefined()
    expect(one(tree, 'retry-payment')).toBeDefined()
  })
})

describe('Home, while a payment waits for its block to be final (#324)', () => {
  const included = { transaction: `0x${'cd'.repeat(32)}` as Hex, block: 72269714n, status: 'paid' as const }
  const w = { chain: 84532, account: wallet }

  it('checks its receipt as Check receipt does: not done while the block isn’t final; a check that fails throws', async () => {
    vi.mocked(resolveFlatPayment).mockRejectedValueOnce(FlatWaitingError.at(72269714n)).mockRejectedValueOnce(new Error('The RPC answered inconsistently.'))
    vi.mocked(readPendingFlat).mockResolvedValue(pending(included))
    expect(await checkWaiting(ENV as never, w, pending(included))).toBe(false)
    await expect(checkWaiting(ENV as never, w, pending(included))).rejects.toThrow('The RPC answered inconsistently.')
    expect(vi.mocked(resolveFlatPayment).mock.calls.map((c) => c.slice(0, 3))).toEqual([[ENV, LOCAL, HASH], [ENV, LOCAL, HASH]])
    expect(resumeFlatPayment).not.toHaveBeenCalled()
  })

  it('the wallet is read again where the check found the payment in a block, or gone from it in a reorganization (#364)', async () => {
    vi.mocked(resolveFlatPayment).mockRejectedValueOnce(FlatWaitingError.at(72269714n)).mockRejectedValueOnce(new Error('The transaction left the chain in a reorganization.'))
    vi.mocked(readPendingFlat).mockResolvedValueOnce(pending(included)).mockResolvedValueOnce(pending())
    expect(await checkWaiting(ENV as never, w, pending())).toBe('changed')
    expect(await checkWaiting(ENV as never, w, pending(included))).toBe('changed')
  })

  it('done where the payment was recorded meanwhile, by another check or window', async () => {
    vi.mocked(resolveFlatPayment).mockRejectedValue(new Error('Review the pending transaction again.'))
    vi.mocked(readPendingFlat).mockResolvedValue(undefined)
    expect(await checkWaiting(ENV as never, w, pending(included))).toBe('recorded')
  })

  it('checks every 20 s while the block isn’t final; after a failure waits twice as long each time, and stops after six in a row with the last error', async () => {
    const at: number[] = []
    const start = Date.now()
    const answers: (boolean | Error)[] = [false, new Error('once'), false, false]
    const check = vi.fn(async () => {
      at.push((Date.now() - start) / 1000)
      const a = answers.shift() ?? new Error('No history.')
      if (a instanceof Error) throw a
      return a
    })
    const [done, stopped] = [vi.fn(), vi.fn()]
    const end = keepChecking(check, 0, done, stopped)
    await vi.advanceTimersByTimeAsync(24 * 60 * 60_000)
    end()
    // at once, 20 s on; one failure, 40 s; not final again, and the count starts over: 20 s, 20 s,
    // then six failures: 40, 80, 160, 320, 640 s apart
    expect(at).toEqual([0, 20, 60, 80, 100, 140, 220, 380, 700, 1340])
    expect(at.length - 4).toBe(RECHECK_FAILURES)
    expect(stopped.mock.calls).toEqual([[new Error('No history.')]])
    expect(done).not.toHaveBeenCalled()
  })

  it('done once recorded, a paid transfer’s recipient learnt as Send learns it; a site’s call’s isn’t', async () => {
    vi.mocked(recordRecipient).mockClear()
    vi.mocked(resolveFlatPayment).mockResolvedValue({ status: 'paid', hash: HASH, safe: SAFE, nonce: '0', transaction: included.transaction, refund: String(FEE) })
    expect(await checkWaiting(ENV as never, w, pending(included))).toBe('recorded')
    expect(vi.mocked(recordRecipient).mock.calls).toEqual([[ENV.db, 84532, SAFE, TO]])
    const call = { ...pending(included), intent: { kind: 'call', to: TO, value: 0n, data: '0x', nonce: 0n } } as never
    expect(await checkWaiting(ENV as never, w, call)).toBe('recorded')
    expect(recordRecipient).toHaveBeenCalledOnce()
  })
})

describe('a cancellation, once signed (the submitting strip, #364)', () => {
  /** Pending transfer with its cancellation under review, drawn once, its effects left unstarted;
   * its parts unexpanded, so a hold's own `onDone` is there. */
  function reviewing(reopen = vi.fn()) {
    hooks.seed.set(CANCEL_STATE, { wallet: openWallet, quote: { total: FEE, receiver: TO } })
    hooks.effects.length = 0
    hooks.n = 0
    const out = WalletSend({ wallet: openWallet, chain: 84532, pending: pending(), reopen, reload: vi.fn() })
    const part = (id: string) => find(out, (n) => n.props.testid === id || n.props['data-testid'] === id)[0]
    return { part, reopen }
  }
  function gate() {
    let open!: () => void
    const shut = new Promise<void>((r) => (open = r))
    return { shut, open }
  }
  afterEach(() => {
    vi.mocked(cancelPendingFlat).mockReset()
    submitSeen(false, submitClock())
  })

  it('closes its review back to Home once the signed cancellation is saved, not while it is signed; the strip says it goes out while its delivery goes on, and Pending transfer writes nothing meanwhile', async () => {
    const saving = gate()
    const delivered = gate()
    vi.mocked(cancelPendingFlat).mockImplementation(async (_env, _local, _hash, step = () => {}) => {
      step('Signing the payment')
      await saving.shut
      step(PAYMENT_SAVED)
      await delivered.shut
      return {} as never
    })
    const { part, reopen } = reviewing()
    ;(part('hold-cancel').props.onDone as () => void)()
    await vi.advanceTimersByTimeAsync(0)
    expect(cancelPendingFlat).toHaveBeenCalledOnce()
    expect(reopen).not.toHaveBeenCalled()
    expect(submitStrip()).toBeNull()
    saving.open()
    await vi.advanceTimersByTimeAsync(0)
    expect(reopen).toHaveBeenCalledOnce()
    expect(submitStrip()).toEqual({ kind: 'cancelling', late: false, delivering: true, href: sendWaiting(84532, SAFE) })
    // Pending transfer, opened from the strip while it goes out: its foot holds the resend, the
    // check and the cancellation, each waiting for the delivery, and no review
    hooks.seed.clear()
    const foot = () => one(openAt(pending()), 'pending-foot')
    const disabled = () => ['retry-payment', 'check-receipt', 'review-cancel'].map((id) => one(foot(), id).props.disabled)
    expect(disabled()).toEqual([true, true, true])
    expect(one(foot(), 'hold-cancel')).toBeUndefined()
    delivered.open()
    await vi.advanceTimersByTimeAsync(0)
    expect(submitStrip()).toMatchObject({ kind: 'cancelling', delivering: false })
    // its end reads the wallet again (browser-wallet.tsx), and moves no screen by itself
    expect(reopen).toHaveBeenCalledOnce()
    expect(disabled()).toEqual([false, false, false])
  })

  it('while the strip’s delivery runs, a cancellation under review can’t be signed, and Hold to resend isn’t on the screen', async () => {
    const delivered = gate()
    const out = submit('sending', 84532, SAFE, async (step) => {
      step(PAYMENT_SAVED)
      await delivered.shut
    })
    await out.saved
    hooks.seed.set(CANCEL_STATE, REVIEW)
    const during = openAt(pending())
    expect(one(during, 'cancel-review')).toBeDefined()
    expect(one(during, 'hold-cancel').props.disabled).toBe(true)
    expect(one(during, 'check-receipt').props.disabled).toBe(true)
    expect(one(during, 'retry-payment')).toBeUndefined()
    delivered.open()
    await out.done
    const after = openAt(pending())
    expect(one(after, 'hold-cancel').props.disabled).toBe(false)
    expect(one(after, 'retry-payment')).toBeUndefined()
  })

  /** The cancellation under review held, its signing failing; what its review was set to since. */
  async function failed() {
    vi.mocked(cancelPendingFlat).mockImplementation(async (_env, _local, _hash, step = () => {}) => {
      step('Signing the payment')
      throw new Error('The relayer or wallet changed. Review the payment again.')
    })
    vi.mocked(readFlat).mockResolvedValue(openWallet)
    const { part, reopen } = reviewing()
    ;(part('hold-cancel').props.onDone as () => void)()
    await vi.advanceTimersByTimeAsync(0)
    expect(cancelPendingFlat).toHaveBeenCalledOnce()
    expect(reopen).not.toHaveBeenCalled()
    expect(submitStrip()).toBeNull()
    expect(hooks.sets.filter(([i, v]) => i === 1 && v).map(([, v]) => v)).toEqual(['The relayer or wallet changed. Review the payment again.'])
    return hooks.sets.filter(([i]) => i === CANCEL_STATE).map(([, v]) => v)
  }

  it('a cancellation that fails before it is saved stays on its review, at the fee read again, with no strip: never Hold to resend where its hold was (#381)', async () => {
    vi.mocked(quoteFlat).mockResolvedValueOnce({ total: 2n * FEE, receiver: TO } as never)
    const reviews = await failed()
    expect(reviews).toEqual([{ wallet: openWallet, quote: { total: 2n * FEE, receiver: TO }, tree: undefined }])
    hooks.seed.set(CANCEL_STATE, reviews[0])
    hooks.seed.set(1, 'The relayer or wallet changed. Review the payment again.')
    const tree = openAt(pending())
    expect(text(one(tree, 'cancel-fee'))).toBe('Maximum fee 0.000726 ETH.')
    expect(text(one(one(tree, 'pending-foot'), 'error'))).toBe('The relayer or wallet changed. Review the payment again.')
    expect(one(tree, 'hold-cancel').props.disabled).toBe(false)
    expect(one(tree, 'retry-payment')).toBeUndefined()
  })

  it('where the fee can’t be read again either, the review stays as it was', async () => {
    vi.mocked(quoteFlat).mockRejectedValueOnce(new Error('The relayer didn’t answer.'))
    expect(await failed()).toEqual([])
  })
})
