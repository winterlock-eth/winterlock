// The submitting strip (lib/submit-strip.ts, screens/submit-strip.tsx; design/components.css, 60;
// #364): a site's transaction's sheet closes once its signed payment is saved in this browser, not
// before it is signed nor after it is delivered, and the page still hears its outcome when the
// delivery ends; the strip says "Sending transaction…" or "Cancelling transaction…", "Still pending ·
// Open" about 30 s on, "Waiting for its block…" on the relayer's word and what it did for about 3 s on
// the verified receipt alone, opens Pending transfer in every state, and leaves once a read of the wallet
// finds the payment pending no more. The wallet's reads, the review and the payment are stand-ins.
import { IDBFactory } from 'fake-indexeddb'
import { type VNode, h, render } from 'preact'
import { act } from 'preact/test-utils'
import { type Address, type Hex, getAddress, zeroHash } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { openDb } from '../src/lib/db'
import { type FlatAccount, type Local, PAYMENT_SAVED, PAYMENT_SENT } from '../src/lib/flat-owner'
import { STILL_PENDING } from '../src/lib/flat-relay'
import { sendWaiting } from '../src/lib/send-routes'
import { DONE_MS, STILL_MS, onSubmitSettled, submit, submitClock, submitSeen, submitStrip } from '../src/lib/submit-strip'
import { createVault, deleteEverything } from '../src/lib/vault'
import { MiniDocument, type MiniElement, MiniNode } from './mini-dom'

/** A promise and its resolve, to hold a stand-in at a step. */
function gate() {
  let open!: () => void
  const shut = new Promise<void>((r) => (open = r))
  return { shut, open }
}

const pay = vi.hoisted(() => ({
  /** the stand-in payment's run: its steps, held where a test holds them */
  run: undefined as undefined | ((step: (label: string) => void, intent: unknown) => Promise<unknown>),
  intent: undefined as unknown,
}))
vi.mock('../src/lib/sealed', async (real) => ({ ...(await real<object>()), assertUnlocked: () => {} }))
vi.mock('../src/lib/flat-owner', async (real) => ({
  ...(await real<object>()),
  requireNextPayment: async () => {},
  readFlat: async () => wallet,
  // what the wallet saved: the reviewed intent, once the payment was saved
  readPendingFlat: async () => (pay.intent ? { safe: wallet.safe, nonce: 0n, intent: pay.intent } : undefined),
  flatPayment: async (_env: unknown, _local: unknown, intent: unknown, step: (label: string) => void) => pay.run!(step, intent),
}))
vi.mock('../src/lib/flat-transfer', async (real) => {
  const { safeTx } = await import('../src/lib/safe')
  return {
    ...(await real<object>()),
    reviewCall: async (_db: unknown, _local: unknown, current: FlatAccount, call: { to: Address; value: bigint; data: Hex }) => ({
      wallet: current, intent: { kind: 'call', nonce: current.nonce, ...call }, tx: safeTx({ ...call, nonce: current.nonce }),
      tree: undefined, quote: undefined, known: true, similar: [],
    }),
  }
})

const { flatDapps } = await import('../src/lib/flat-dapps')
const { SubmitStrip } = await import('../src/screens/submit-strip')
const { walletRoutes } = await import('../src/screens/wallet-shell')

const ORIGIN = 'http://localhost:5197'
const CHAIN = 31337
const ROUTER = getAddress('0x3bfa4769fb09eefc5a80d6e87c3b9c650f7ae48e')
const wallet: FlatAccount = {
  owner: getAddress('0x0000000000000000000000000000000000004321'),
  safe: getAddress('0x0000000000000000000000000000000000001234'),
  registration: zeroHash, balance: 10n ** 17n, nonce: 0n,
}
const HASH = `0x${'ab'.repeat(32)}`
const PENDING = `#${sendWaiting(CHAIN, wallet.safe)}`

/** Lets promises run, and renders what they set. */
const flush = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))

let root: MiniElement
beforeEach(async () => {
  const doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  root = doc.body.appendChild(doc.createElement('div'))
  await act(() => render(h(SubmitStrip, {}), root as never))
  pay.intent = undefined
})
afterEach(async () => {
  // what a test left going out ends: pending again, where it says Paid, then nothing pending
  submitSeen(true, submitClock())
  submitSeen(false, submitClock())
  await act(() => render(null, root as never))
  vi.useRealTimers()
  vi.unstubAllGlobals()
})

const strip = () => root.querySelector('[data-testid="submit-strip"]')!
const row = () => root.querySelector('[data-testid="submit-strip-row"]')

describe('the strip', () => {
  it('is in place and empty while nothing goes out: a polite status, no row', () => {
    expect(strip().getAttribute('role')).toBe('status')
    expect(String(strip().getAttribute('class')).split(' ')).toEqual(['submit-strip', 'stratum--night', 'stratum--grain'])
    expect(row()).toBeNull()
  })

  it('shows once the signed payment is saved, not while it is signed, and says what goes out, a link to Pending transfer', async () => {
    const saving = gate()
    const delivered = gate()
    const out = submit('sending', CHAIN, wallet.safe, async (step) => {
      step('Signing the payment')
      await saving.shut
      step(PAYMENT_SAVED)
      await delivered.shut
      return HASH
    })
    await flush()
    expect(row()).toBeNull()
    saving.open()
    await flush()
    await out.saved
    expect(row()!.tagName.toLowerCase()).toBe('a')
    expect(row()!.getAttribute('href')).toBe(PENDING)
    expect(row()!.getAttribute('data-state')).toBe('sending')
    expect(row()!.querySelector('.submit-strip__mark')!.getAttribute('aria-hidden')).toBe('true')
    expect(row()!.querySelector('.submit-strip__mark canvas')!.getAttribute('data-phase')).toBe('sending')
    expect(row()!.querySelector('.submit-strip__check')).toBeNull()
    expect(row()!.querySelector('.submit-strip__words')!.textContent).toBe('Sending transaction…')
    delivered.open()
    expect(await out.done).toBe(HASH)
  })

  const words = () => row()?.querySelector('.submit-strip__words')!.textContent
  /** A site's transaction going out, its delivery held at each step. */
  async function going() {
    const sent = gate()
    const landed = gate()
    let end: () => unknown = () => ({ status: 'success', transactionHash: HASH })
    const out = submit('sending', CHAIN, wallet.safe, async (step) => {
      step(PAYMENT_SAVED)
      await sent.shut
      step(PAYMENT_SENT)
      step('Checking the receipt')
      await landed.shut
      return end()
    })
    await out.saved
    return { out, sent, landed, ends: (f: () => unknown) => (end = f) }
  }

  it('waits for its block once the relayer has put it on its way, never “Sent”; Done with the check once its receipt is verified, for about 3 s, whatever the wallet’s read finds meanwhile', async () => {
    vi.useFakeTimers()
    const { out, sent, landed } = await going()
    const reads: number[] = []
    const undo = onSubmitSettled(() => reads.push(submitClock()))
    await act(async () => { await vi.advanceTimersByTimeAsync(10) })
    expect(words()).toBe('Sending transaction…')
    sent.open()
    await act(async () => { await vi.advanceTimersByTimeAsync(5000) })
    expect([words(), row()!.getAttribute('data-state'), row()!.querySelector('canvas')!.getAttribute('data-phase')]).toEqual(['Waiting for its block…', 'sent', 'sent'])
    expect(submitStrip()?.done).toBeUndefined()
    landed.open()
    await act(async () => { await out.done })
    expect([words(), row()!.getAttribute('data-state'), row()!.querySelector('canvas')!.getAttribute('data-phase')]).toEqual(['Done', 'done', 'paid'])
    expect(row()!.querySelector('.submit-strip__check')).not.toBeNull()
    // the wallet is read again all the same, and finds nothing pending
    expect(reads).toHaveLength(1)
    await act(async () => submitSeen(false, reads[0]))
    await act(async () => { await vi.advanceTimersByTimeAsync(DONE_MS - 1) })
    expect(words()).toBe('Done')
    await act(async () => { await vi.advanceTimersByTimeAsync(1) })
    expect(row()).toBeNull()
    undo()
  })

  it('says what it did as the caller reads its receipt, and Done where that can’t be read; the picture takes the transaction’s hash', async () => {
    for (const [word, says] of [[async () => 'swapped' as const, 'Swapped'], [async () => 'staked' as const, 'Staked'], [async () => 'sent' as const, 'Sent'], [async () => Promise.reject(new Error('RPC down')), 'Done']] as const) {
      const out = submit('sending', CHAIN, wallet.safe, async (step) => {
        step(PAYMENT_SAVED)
        return { status: 'success', transactionHash: HASH }
      }, () => {}, { hash: zeroHash, word })
      await out.done
      await flush()
      expect([words(), submitStrip()?.hash]).toEqual([says, HASH])
    }
  })

  it('a payment sent whose delivery ends without a verified receipt is never Done', async () => {
    const a = await going()
    a.ends(() => { throw new Error(STILL_PENDING) })
    a.sent.open()
    a.landed.open()
    await expect(a.out.done).rejects.toThrow(STILL_PENDING)
    await flush()
    expect([submitStrip()?.done, words()]).toEqual([undefined, 'Waiting for its block…'])
    submitSeen(true, submitClock())
    await flush()
    expect(words()).toBe('Still pending · Open')
  })

  it('Done, then pending again as the wallet reads it: says it is still pending, and stays', async () => {
    vi.useFakeTimers()
    const { out, sent, landed } = await going()
    sent.open()
    landed.open()
    await act(async () => { await out.done })
    expect(words()).toBe('Done')
    await act(async () => submitSeen(true, submitClock()))
    await act(async () => { await vi.advanceTimersByTimeAsync(DONE_MS * 2) })
    expect([words(), row()!.querySelector('.submit-strip__check')]).toEqual(['Still pending · Open', null])
  })

  it('a cancellation that went through goes as before, never says what it did', async () => {
    const out = submit('cancelling', CHAIN, wallet.safe, async (step) => {
      step(PAYMENT_SAVED)
      step(PAYMENT_SENT)
      return { status: 'success' }
    })
    await out.done
    await flush()
    expect(words()).toBe('Cancelling transaction…')
    submitSeen(false, submitClock())
    await flush()
    expect(row()).toBeNull()
  })

  it('says a cancellation as one', async () => {
    const out = submit('cancelling', CHAIN, wallet.safe, async (step) => {
      step(PAYMENT_SAVED)
      await new Promise(() => {})
    })
    await out.saved
    await flush()
    expect(row()!.querySelector('.submit-strip__words')!.textContent).toBe('Cancelling transaction…')
    expect(row()!.getAttribute('href')).toBe(PENDING)
  })

  it('says “Still pending · Open” about 30 s on, while it is still delivered, Open with the row’s chevron and the dot unread', async () => {
    vi.useFakeTimers()
    const out = submit('sending', CHAIN, wallet.safe, async (step) => {
      step(PAYMENT_SAVED)
      await new Promise(() => {})
    })
    await out.saved
    await act(() => { vi.advanceTimersByTime(STILL_MS - 1) })
    expect(row()!.getAttribute('data-state')).toBe('sending')
    await act(() => { vi.advanceTimersByTime(1) })
    expect(row()!.getAttribute('data-state')).toBe('pending')
    expect(submitStrip()).toMatchObject({ late: true, delivering: true })
    const words = row()!.querySelector('.submit-strip__words')!
    expect(words.textContent).toBe('Still pending · Open')
    expect(words.querySelector('[aria-hidden="true"]')!.textContent).toBe(' · ')
    const open = words.querySelector('.submit-strip__open')!
    expect(open.textContent).toBe('Open')
    expect(open.querySelector('svg.list-row__chevron use')!.getAttribute('href')).toMatch(/#nav-next$/)
    expect(row()!.getAttribute('href')).toBe(PENDING)
  })

  it('opens Pending transfer in every state: its link is the route the wallet opens its pending screen on', () => {
    const send = h('main', { 'data-testid': 'send-pending' }) as VNode
    const routes = walletRoutes({ account: wallet, chain: CHAIN, send, pending: { hash: HASH } as never })
    const [, safeRoute, chain, safe, sendRoute, rest] = PENDING.slice(1).split('/')
    expect([safeRoute, sendRoute]).toEqual(['safe', 'send'])
    expect(routes.send(Number(chain), safe as Address, [rest])).toBe(send)
  })

  it('leaves once the delivery is over and a read of the wallet, begun after, finds the payment pending no more; one still pending makes it late', async () => {
    const reads: number[] = []
    const undo = onSubmitSettled(() => reads.push(submitClock()))
    const delivered = gate()
    const out = submit('sending', CHAIN, wallet.safe, async (step) => {
      step(PAYMENT_SAVED)
      await delivered.shut
    })
    await out.saved
    // a read during the delivery changes nothing, whatever it finds
    const during = submitClock()
    submitSeen(false, during)
    expect(submitStrip()).toMatchObject({ kind: 'sending', delivering: true, late: false })
    delivered.open()
    await out.done
    // the wallet is read again once it settles
    expect(reads).toHaveLength(1)
    // a read begun before it settled is too old to end it
    submitSeen(false, during)
    expect(submitStrip()).toMatchObject({ delivering: false, late: false })
    // still pending: late at once
    submitSeen(true, reads[0])
    await flush()
    expect(row()!.getAttribute('data-state')).toBe('pending')
    // paid, failed or cancelled: gone, the strip in place and empty
    submitSeen(false, submitClock())
    await flush()
    expect(row()).toBeNull()
    expect(strip()).not.toBeNull()
    undo()
  })

  it('goes with its wallet: deleted during the delivery, the next wallet shows no strip, then or once it ends (#387)', async () => {
    const delivered = gate()
    const out = submit('sending', CHAIN, wallet.safe, async (step) => {
      step(PAYMENT_SAVED)
      await delivered.shut
    })
    await out.saved
    const db = await openDb(new IDBFactory())
    await createVault(db, 'a test password', 1)
    await deleteEverything(db)
    expect(submitStrip()).toBeNull()
    delivered.open()
    await out.done
    expect(submitStrip()).toBeNull()
  })

  it('never shows where the work fails before its payment is saved', async () => {
    const out = submit('sending', CHAIN, wallet.safe, async (step) => {
      step('Signing the payment')
      throw new Error('The Safe nonce changed. Review the payment again.')
    })
    await expect(out.saved).rejects.toThrow('nonce changed')
    await expect(out.done).rejects.toThrow('nonce changed')
    expect(submitStrip()).toBeNull()
  })
})

describe('a site’s transaction', () => {
  /** The wallet's listener, a page connected, and its transaction under review. */
  async function reviewing() {
    const db = await openDb(new IDBFactory())
    const shown: unknown[] = []
    let settled = 0
    const site = flatDapps({ db, core: {} as never }, { chain: CHAIN } as Local, wallet, (a) => shown.push(a), () => settled++)
    const connect = site.answer(ORIGIN, 1, 'eth_requestAccounts', [])
    await (shown.at(-1) as { approve(): Promise<void> }).approve()
    expect(await connect).toEqual([wallet.safe])
    const answer = site.answer(ORIGIN, 1, 'eth_sendTransaction', [{ from: wallet.safe, to: ROUTER, value: '0x0', data: '0x04e45aaf' }])
    let heard: unknown
    answer.then((r) => (heard = { result: r }), (e) => (heard = site.error(e)))
    await vi.waitFor(() => expect((shown.at(-1) as { tx?: unknown })?.tx).toMatchObject({ review: expect.anything() }))
    const ask = shown.at(-1) as { approve(step?: (label: string) => void): Promise<void> }
    return { shown, ask, heard: () => heard, settled: () => settled }
  }

  it('closes its sheet once the signed payment is saved: open while it is signed, closed while it is delivered; the page hears the hash when it lands', async () => {
    const signing = gate()
    const delivered = gate()
    const steps: string[] = []
    pay.run = async (step, intent) => {
      step('Signing the payment')
      await signing.shut
      pay.intent = intent
      step(PAYMENT_SAVED)
      step('Checking delivery through the local relayer')
      await delivered.shut
      return { transactionHash: HASH, logs: [] }
    }
    const s = await reviewing()
    const asked = s.shown.at(-1)
    const approving = s.ask.approve((label) => steps.push(label))
    await flush()
    // signing: the sheet still shows the request, and no strip
    expect(s.shown.at(-1)).toBe(asked)
    expect(row()).toBeNull()
    signing.open()
    await flush()
    // saved: the sheet closed back to the screen, the strip says it goes out, the page waits
    expect(s.shown.at(-1)).toBeUndefined()
    expect(row()!.querySelector('.submit-strip__words')!.textContent).toBe('Sending transaction…')
    expect(s.heard()).toBeUndefined()
    // the review's own steps go on as before
    expect(steps).toEqual(['Signing the payment', PAYMENT_SAVED, 'Checking delivery through the local relayer'])
    delivered.open()
    await approving
    await flush()
    expect(s.heard()).toEqual({ result: HASH })
    expect(s.settled()).toBe(1)
    expect(submitStrip()).toMatchObject({ delivering: false })
  })

  it('a delivery still pending once it ends: the page hears it is pending, as before, after the sheet closed; the strip then says so', async () => {
    const delivered = gate()
    pay.run = async (step, intent) => {
      pay.intent = intent
      step(PAYMENT_SAVED)
      await delivered.shut
      throw new Error(STILL_PENDING)
    }
    const s = await reviewing()
    const approving = s.ask.approve()
    await flush()
    expect(s.shown.at(-1)).toBeUndefined()
    expect(s.heard()).toBeUndefined()
    delivered.open()
    await expect(approving).rejects.toThrow(STILL_PENDING)
    await flush()
    expect(s.heard()).toMatchObject({ code: -32000, message: expect.stringMatching(/pending/) })
    // the wallet read again finds it pending
    submitSeen(true, submitClock())
    await flush()
    expect(row()!.querySelector('.submit-strip__words')!.textContent).toBe('Still pending · Open')
  })

  it('any failure after the save, even with no payment to read (locked, or the wallet forgotten): the page hears it is pending', async () => {
    pay.run = async (step) => {
      step(PAYMENT_SAVED)
      throw new Error('No matching pending payment.')
    }
    const s = await reviewing()
    await expect(s.ask.approve()).rejects.toThrow('No matching')
    await flush()
    expect(s.heard()).toMatchObject({ code: -32000, message: expect.stringMatching(/outcome is pending/) })
  })

  it('a refusal before anything is saved: the sheet stays on the request until it ends, as before, and no strip', async () => {
    const failing = gate()
    pay.run = async (step) => {
      step('Signing the payment')
      await failing.shut
      throw new Error('The Safe nonce changed. Review the payment again.')
    }
    const s = await reviewing()
    const asked = s.shown.at(-1)
    const approving = s.ask.approve()
    await flush()
    expect(s.shown.at(-1)).toBe(asked)
    failing.open()
    await expect(approving).rejects.toThrow('nonce changed')
    await flush()
    expect(s.heard()).toMatchObject({ message: expect.stringMatching(/nonce changed/) })
    expect(submitStrip()).toBeNull()
    expect(row()).toBeNull()
  })
})
