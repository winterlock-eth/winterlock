// Our Send on the flat wallet's payment path, for the person's own account to send (screens/
// flat-send.tsx, lib/own-send.ts): in a build with a relayer the flat port offers it, after the
// relayer's refusal or as a choice; its review asks no relayer and has no fee; its hold signs
// (lib/flat-owner.ts, signOwnPayment) and leads to the pending screen, where the bytes are handed
// out. Nothing is sent from here, and a payment with the relayer's fee goes its way as before.

import { getAddress, parseEther } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import type { FlatAccount } from '../src/lib/flat-owner'
import type { TransferReview } from '../src/lib/flat-transfer'
import type { OwnAccounts } from '../src/lib/recipients'

const F = vi.hoisted(() => ({
  flatPayment: vi.fn(),
  signOwnPayment: vi.fn(),
  reviewTransfer: vi.fn(),
  requireNextPayment: vi.fn(),
  checkRecipient: vi.fn(),
  listHits: vi.fn(),
  go: vi.fn(),
  balance: 0n,
  local: { chain: 11155111 },
}))

vi.mock('../src/lib/flat-owner', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-owner')>()),
  connectFlat: async () => F.local,
  readFlat: async () => WALLET,
  requireNextPayment: F.requireNextPayment,
  flatPayment: F.flatPayment,
  signOwnPayment: F.signOwnPayment,
}))
vi.mock('../src/lib/flat-transfer', async (orig) => ({ ...(await orig<typeof import('../src/lib/flat-transfer')>()), reviewTransfer: F.reviewTransfer }))
vi.mock('../src/lib/recipients', async (orig) => ({ ...(await orig<typeof import('../src/lib/recipients')>()), checkRecipient: F.checkRecipient }))
vi.mock('../src/lib/warning-lists', async (orig) => ({ ...(await orig<typeof import('../src/lib/warning-lists')>()), listHits: F.listHits }))
vi.mock('../src/lib/account-networks', async (orig) => ({ ...(await orig<typeof import('../src/lib/account-networks')>()), readCtx: async () => ({}) }))
vi.mock('../src/ui', async (orig) => ({ ...(await orig<typeof import('../src/ui')>()), go: F.go }))

const { CHECKING_OWN, TEXTS, flatPort } = await import('../src/screens/flat-send')
const { LowEth, RelayError, RelaySlowError, flatRelayerTerms, quoteFlat, relayerFailed } = await import('../src/lib/flat-relay')
const { sendWaiting } = await import('../src/lib/send-routes')
const { PhoneCancelled } = await import('../src/lib/signer-exchange')
const { safeTx } = await import('../src/lib/safe')

const CHAIN = 11155111
const RELAY = 'http://127.0.0.1:8547'
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const TO = getAddress('0x0000000000000000000000000000000000000b0b')
const RECEIVER = getAddress('0x00000000000000000000000000000000000fee00')
const HASH = `0x${'ab'.repeat(32)}` as const
const WALLET: FlatAccount = { owner: getAddress('0x0000000000000000000000000000000000000a11'), safe: SAFE, nonce: 4n, balance: parseEther('0.01'), registration: '0x01' }
const own: OwnAccounts = { accounts: [], wallets: [] } as unknown as OwnAccounts
const env = { db: {} as IDBDatabase, core: {} as never }
const quote = (total: bigint) => ({ url: RELAY, chain: CHAIN, safe: SAFE, registration: '0x01', hash: HASH, receiver: RECEIVER, safeTxGas: 1n, baseGas: 1n, total })
const eth = (value: bigint) => ({ kind: 'eth' as const, nonce: 4n, to: TO, value })
/** johba's review: with the relayer's quote, or for the own account without one. */
const flatReview = (value: bigint, total?: bigint, wallet = WALLET) =>
  ({ wallet, intent: eth(value), tx: {} as never, tree: undefined, quote: total === undefined ? undefined : quote(total), known: true, similar: [] }) as unknown as TransferReview

function port(sent = vi.fn()) {
  const reviews = new Map<string, TransferReview>()
  return { p: flatPort(env as never, { wallet: WALLET, chain: CHAIN, own }, reviews, sent), reviews, sent }
}
const ask = { to: TO, amount: '0.0001', token: null, max: false, balance: parseEther('0.01') }

beforeEach(() => {
  for (const f of [F.flatPayment, F.signOwnPayment, F.reviewTransfer, F.requireNextPayment, F.checkRecipient, F.listHits, F.go]) f.mockReset()
  F.checkRecipient.mockResolvedValue({ known: undefined, code: false })
  F.listHits.mockResolvedValue([])
  vi.stubEnv('VITE_FLAT_RELAYER', RELAY)
})
afterEach(() => {
  vi.unstubAllEnvs()
  vi.unstubAllGlobals()
})

describe('whether the own account can send in the relayer’s place', () => {
  it('only in a build with a relayer', () => {
    expect(port().p.ownAfter!()).toBe(true)
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    expect(port().p.ownAfter!()).toBe(false)
    expect(port().p.ownAfter!(new RelayError(503, 'away'))).toBe(false)
  })

  it('after the relayer refused, was slow or has a fee the wallet’s ETH doesn’t cover; not after the wallet’s own refusals', () => {
    const { p } = port()
    expect(p.ownAfter!(new RelayError(429, 'The relayer is busy.', 'rate_limited'))).toBe(true)
    expect(p.ownAfter!(new RelaySlowError(false, new Error('timeout')))).toBe(true)
    expect(p.ownAfter!(new LowEth(1n, 1n, 2n))).toBe(true)
    expect(p.ownAfter!(new Error('Enter a positive amount within your Safe balance.'))).toBe(false)
    expect(p.ownAfter!(new TypeError('x is not a function'))).toBe(false)
  })

  it('after a request the relayer never answered, and where it doesn’t serve the network', async () => {
    const tx = safeTx({ to: TO, nonce: 4n, value: 1n })
    vi.stubGlobal('fetch', vi.fn(async () => {
      throw new TypeError('Failed to fetch')
    }))
    const unanswered = await quoteFlat(CHAIN, WALLET, tx).catch((e: unknown) => e)
    expect((unanswered as Error).message).toBe('The relayer can’t be reached right now. Check your connection, or try again in a minute.')
    expect(relayerFailed(unanswered)).toBe(true)
    expect(port().p.ownAfter!(unanswered)).toBe(true)
    expect(relayerFailed(await flatRelayerTerms(CHAIN).catch((e: unknown) => e))).toBe(true)
    // it answers, and doesn't serve this network
    vi.stubGlobal('fetch', vi.fn(async () => Response.json({ feeAccount: RECEIVER, chains: [] })))
    const notServed = await quoteFlat(CHAIN, WALLET, tx).catch((e: unknown) => e)
    expect((notServed as Error).message).toContain('does not serve this chain')
    expect(relayerFailed(notServed)).toBe(true)
    // an error of the same words from elsewhere is none of the relayer's
    expect(relayerFailed(new TypeError('Failed to fetch'))).toBe(false)
  })
})

describe('the flat port’s review for the own account', () => {
  it('asks no relayer: no fee, the hold only signs, and the step says so', async () => {
    F.reviewTransfer.mockResolvedValue(flatReview(10n ** 14n))
    const step = vi.fn()
    const { p, reviews } = port()
    const r = await p.review({ ...ask, own: true }, step)
    expect(F.reviewTransfer).toHaveBeenCalledWith(env.db, F.local, WALLET, TO, '0.0001', undefined, true)
    expect(r).toMatchObject({ to: TO, amount: 10n ** 14n, unit: 'ETH', nonce: 4, fee: null, less: false, own: true, sends: false, key: TEXTS.device })
    expect(step).toHaveBeenCalledWith(CHECKING_OWN)
    expect(reviews.size).toBe(1)
  })

  it('Max of ETH is all of it: no fee comes out', async () => {
    F.reviewTransfer.mockImplementation(async (_db, _l, _w, _to, amount: string) => flatReview(parseEther(amount)))
    const r = await port().p.review({ ...ask, amount: '0.01', max: true, own: true }, () => {})
    expect(F.reviewTransfer.mock.calls.at(-1)?.[4]).toBe('0.01')
    expect([r.amount, r.less, r.fee]).toEqual([parseEther('0.01'), false, null])
  })

  it('refuses a review that doesn’t match the route asked for, and any in a build without a relayer', async () => {
    const { p } = port()
    F.reviewTransfer.mockResolvedValue(flatReview(10n ** 14n, 50_000n))
    await expect(p.review({ ...ask, own: true }, () => {})).rejects.toThrow(TEXTS.noQuote)
    F.reviewTransfer.mockResolvedValue(flatReview(10n ** 14n))
    await expect(p.review(ask, () => {})).rejects.toThrow(TEXTS.noQuote)
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    F.reviewTransfer.mockClear()
    await expect(port().p.review({ ...ask, own: true }, () => {})).rejects.toThrow(TEXTS.again)
    expect(F.reviewTransfer).not.toHaveBeenCalled()
  })
})

describe('the flat port’s hold on a review for the own account', () => {
  async function reviewed(wallet = WALLET) {
    F.reviewTransfer.mockResolvedValue(flatReview(10n ** 14n, undefined, wallet))
    const made = port()
    const r = await made.p.review({ ...ask, own: true }, () => {})
    return { ...made, r }
  }

  it('signs it without a relayer and leads to the pending screen; nothing is sent', async () => {
    const { p, r, sent, reviews } = await reviewed()
    F.signOwnPayment.mockResolvedValue(HASH)
    const step = vi.fn()
    await p.sign!(r, step)
    expect(F.signOwnPayment).toHaveBeenCalledOnce()
    expect(F.signOwnPayment).toHaveBeenCalledWith(env, F.local, eth(10n ** 14n), step, undefined, WALLET)
    expect(F.flatPayment).not.toHaveBeenCalled()
    expect(sent).not.toHaveBeenCalled()
    expect(F.go).toHaveBeenCalledWith(sendWaiting(CHAIN, SAFE))
    // once: the same review can't sign again
    expect(reviews.size).toBe(0)
    await expect(p.sign!(r, step)).rejects.toThrow(TEXTS.again)
    expect(F.signOwnPayment).toHaveBeenCalledOnce()
  })

  it('a refusal at signing stays on the review, and goes nowhere', async () => {
    const { p, r } = await reviewed()
    F.signOwnPayment.mockRejectedValue(new Error('The Safe nonce changed. Review the payment again.'))
    await expect(p.sign!(r, () => {})).rejects.toThrow('nonce changed')
    expect(F.go).not.toHaveBeenCalled()
  })

  it('where the phone’s request was closed, the same review can ask again', async () => {
    const { p, r, reviews } = await reviewed({ ...WALLET, holder: 'phone' })
    F.signOwnPayment.mockRejectedValueOnce(new PhoneCancelled())
    await expect(p.sign!(r, () => {})).rejects.toBeInstanceOf(PhoneCancelled)
    expect(reviews.size).toBe(1)
    F.signOwnPayment.mockResolvedValueOnce(HASH)
    await p.sign!(r, () => {})
    expect(F.go).toHaveBeenCalledWith(sendWaiting(CHAIN, SAFE))
  })

  it('never signs a review with the relayer’s fee as one for the own account, or the other way round', async () => {
    F.reviewTransfer.mockResolvedValue(flatReview(10n ** 14n, 50_000n))
    const { p } = port()
    const r = await p.review(ask, () => {})
    await expect(p.sign!({ ...r, own: true }, () => {})).rejects.toThrow(TEXTS.again)
    const ownReview = await reviewed()
    await expect(ownReview.p.sign!({ ...ownReview.r, own: undefined }, () => {})).rejects.toThrow(TEXTS.again)
    expect(F.signOwnPayment).not.toHaveBeenCalled()
    expect(F.flatPayment).not.toHaveBeenCalled()
  })
})
