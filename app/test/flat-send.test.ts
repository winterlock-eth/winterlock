// Our Send on the flat wallet's payment path (screens/flat-send.tsx): the flat port's review is
// johba's (lib/flat-transfer.ts, reviewTransfer) for ETH and USDC, with our recipient checks and the
// warning lists; each refusal keeps its words; the hold signs once; a payment left pending opens
// johba's pending screen, whose resend sends the same signed bytes (test/flat-payment.test.ts).
// Then Home's block (screens/safe-home.tsx, reviewPage): one that waits, straight to it, where the
// host has its screen; more, the waiting screen. And the play page's payment sent when gas is low
// (play/catalog-send.tsx). FlatResult itself: test/flat-result.test.ts.

import { PHONE_STEP } from '../src/lib/flat-phone'
import { PHONE_CLOSED, PhoneCancelled } from '../src/lib/signer-exchange'
import { getAddress, parseEther } from 'viem'
import { beforeEach, describe, expect, it, vi } from 'vitest'
import type { FlatAccount } from '../src/lib/flat-owner'
import type { TransferReview } from '../src/lib/flat-transfer'
import type { OwnAccounts } from '../src/lib/recipients'
import type { TeamProposal } from '../src/lib/team-send'

const F = vi.hoisted(() => ({
  flatPayment: vi.fn(),
  reviewTransfer: vi.fn(),
  reviewTeamTransfer: vi.fn(),
  requireNextPayment: vi.fn(),
  readPendingFlat: vi.fn(),
  lastFlatOutcome: vi.fn(),
  checkRecipient: vi.fn(),
  listHits: vi.fn(),
  balance: 0n,
}))

vi.mock('../src/lib/flat-owner', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-owner')>()),
  connectFlat: async () => ({ chain: 11155111, client: { getBalance: async () => F.balance, getCode: async () => '0x6000', readContract: async () => 2_000_000n } }),
  readFlat: async () => WALLET,
  requireNextPayment: F.requireNextPayment,
  flatPayment: F.flatPayment,
  readPendingFlat: F.readPendingFlat,
  lastFlatOutcome: F.lastFlatOutcome,
}))
vi.mock('../src/lib/flat-transfer', async (orig) => ({ ...(await orig<typeof import('../src/lib/flat-transfer')>()), reviewTransfer: F.reviewTransfer }))
vi.mock('../src/lib/team-send', async (orig) => ({ ...(await orig<typeof import('../src/lib/team-send')>()), reviewTeamTransfer: F.reviewTeamTransfer }))
vi.mock('../src/lib/recipients', async (orig) => ({ ...(await orig<typeof import('../src/lib/recipients')>()), checkRecipient: F.checkRecipient }))
vi.mock('../src/lib/warning-lists', async (orig) => ({ ...(await orig<typeof import('../src/lib/warning-lists')>()), listHits: F.listHits }))
vi.mock('../src/lib/account-networks', async (orig) => ({ ...(await orig<typeof import('../src/lib/account-networks')>()), readCtx: async () => ({}) }))

const { TEXTS, flatPort, standing } = await import('../src/screens/flat-send')
const { teamPort } = await import('../src/screens/team-send')
const { LowEth } = await import('../src/lib/flat-relay')
const { TEXTS: MAX_TEXTS } = await import('../src/lib/send-max')
const { CHECKING, descriptions } = await import('../src/screens/wallet-send')
const { reviewPage } = await import('../src/screens/safe-home')
const { LOW_GAS_KEY, catalogPort, standInWaiting } = await import('../src/play/catalog-send')
const { putSetting } = await import('../src/lib/db')
const { freshDb } = await import('./flat-helpers')

const CHAIN = 11155111
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const TO = getAddress('0x0000000000000000000000000000000000000b0b')
const RECEIVER = getAddress('0x00000000000000000000000000000000000fee00')
const USDC = getAddress('0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238')
const HASH = `0x${'ab'.repeat(32)}` as const
const WALLET: FlatAccount = { owner: getAddress('0x0000000000000000000000000000000000000a11'), safe: SAFE, nonce: 4n, balance: parseEther('0.01'), registration: '0x01' }
const own: OwnAccounts = { accounts: [], wallets: [] } as unknown as OwnAccounts
const env = { db: {} as IDBDatabase, core: {} as never }
const CHECK = { known: undefined, code: false }
const quote = (total: bigint) => ({ url: 'http://relayer', chain: CHAIN, safe: SAFE, registration: '0x01', hash: HASH, receiver: RECEIVER, safeTxGas: 1n, baseGas: 1n, total })

/** johba's review of `intent`, as reviewTransfer gives it. */
const flatReview = (intent: TransferReview['intent'], total = 50_000n, tree?: FlatAccount['tree']) =>
  ({ wallet: WALLET, intent, tx: {} as never, tree, quote: quote(total), known: true, similar: [] }) as unknown as TransferReview

const teamProposal = (intent: TransferReview['intent'], total = 50_000n) =>
  ({ chain: CHAIN, safe: SAFE, owner: WALLET.owner, intent, tx: {} as never, hash: HASH, quote: quote(total), threshold: 2 }) as unknown as TeamProposal

function port(sent = vi.fn()) {
  const reviews = new Map<string, TransferReview>()
  return { p: flatPort(env as never, { wallet: WALLET, chain: CHAIN, own }, reviews, sent), reviews, sent }
}

function team(sent = vi.fn()) {
  const reviews = new Map<string, TeamProposal>()
  return { p: teamPort(env as never, { wallet: WALLET, chain: CHAIN, safe: SAFE, own }, reviews, sent), reviews, sent }
}

beforeEach(() => {
  for (const f of [F.flatPayment, F.reviewTransfer, F.reviewTeamTransfer, F.requireNextPayment, F.readPendingFlat, F.lastFlatOutcome, F.checkRecipient, F.listHits]) f.mockReset()
  F.checkRecipient.mockResolvedValue(CHECK)
  F.listHits.mockResolvedValue([])
  F.balance = parseEther('0.01')
})

it('the result names its recipient from the person’s own records: “Your signer” for their Winterlock signer, before the book (#394)', async () => {
  const { resultName } = await import('../src/screens/flat-send')
  const at = (n: number) => getAddress(`0x${String(n).repeat(40)}`)
  const own: OwnAccounts = { wallet: at(1), signer: at(2), accounts: [{ chain: 1, address: at(3), name: 'Treasury' }, { chain: 1, address: at(4) }] }
  const book = [{ address: at(2), name: 'Mine' }, { address: at(5), name: 'Bob' }]
  expect([2, 5, 3, 4, 6].map((n) => resultName(at(n), own, book))).toEqual(['Your signer', 'Bob', 'Treasury', null, null])
})

describe('the flat port', () => {
  it('reviews ETH as johba’s review does: the transfer, its nonce, the relayer’s fee in ETH, our checks, which key signs', async () => {
    F.reviewTransfer.mockResolvedValue(flatReview({ kind: 'eth', nonce: 4n, to: TO, value: 10n ** 14n }))
    const step = vi.fn()
    const r = await port().p.review({ to: TO, amount: '0.0001', token: null, max: false, balance: F.balance }, step)
    expect(F.reviewTransfer).toHaveBeenCalledWith(env.db, expect.anything(), WALLET, TO, '0.0001', undefined)
    expect(r).toEqual({ to: TO, amount: 10n ** 14n, decimals: 18, unit: 'ETH', nonce: 4, fee: { total: 50_000n, coin: 'ETH', receiver: RECEIVER }, less: false, key: TEXTS.device, check: CHECK, listed: [] })
    expect(F.checkRecipient.mock.calls[0][2]).toMatchObject({ chain: CHAIN, safe: SAFE, to: TO, token: undefined })
    // johba's words for his review's checks
    expect(step).toHaveBeenCalledWith(CHECKING)
  })

  it('reviews USDC as the listed token, its recipient and amount from johba’s token payment, the warning lists over both', async () => {
    const token = { address: USDC, symbol: 'USDC', decimals: 6 }
    F.reviewTransfer.mockResolvedValue(flatReview({ kind: 'erc20', nonce: 4n, token, to: TO, amount: 1_000_000n }, 60_000n, { start: 4 } as never))
    const hit = { address: TO, list: 'x' }
    F.listHits.mockResolvedValue([hit])
    const r = await port().p.review({ to: TO, amount: '1', token: USDC, max: false, balance: 2_000_000n }, () => {})
    expect(F.reviewTransfer.mock.calls[0][5]).toEqual(token)
    expect(r).toMatchObject({ to: TO, token: USDC, amount: 1_000_000n, decimals: 6, unit: 'USDC', fee: { total: 60_000n, coin: 'ETH' }, key: TEXTS.d6, listed: [hit] })
    expect(F.listHits).toHaveBeenCalledWith(env.db, { addresses: [TO, USDC] })
  })

  it('Max of ETH: the balance less the relayer’s fee, asked at 1 wei first', async () => {
    F.reviewTransfer.mockImplementation(async (_db, _l, _w, to, amount: string) => flatReview({ kind: 'eth', nonce: 4n, to, value: amount === '0.000000000000000001' ? 1n : parseEther(amount) }, 10n ** 15n))
    const r = await port().p.review({ to: TO, amount: '0.01', token: null, max: true, balance: F.balance }, () => {})
    expect(F.reviewTransfer.mock.calls.map((c) => c[4])).toEqual(['0.000000000000000001', '0.009'])
    expect([r.amount, r.less]).toEqual([parseEther('0.009'), true])
  })

  it('Max of ETH where the fee rises between the 1-wei quote and the rest: asks again on LowEth, gives up in Max’s words where it rises twice, and a shared Safe’s Max does the same', async () => {
    const ask = { to: TO, amount: '0.01', token: null, max: true, balance: F.balance }
    const eth = (value: bigint) => ({ kind: 'eth' as const, nonce: 4n, to: TO, value })
    // fee rises from 0.001 to 0.002 between the probe and the rest, then settles at 0.002
    F.reviewTransfer
      .mockResolvedValueOnce(flatReview(eth(1n), parseEther('0.001')))
      .mockRejectedValueOnce(new LowEth(F.balance, parseEther('0.009'), parseEther('0.002')))
      .mockResolvedValueOnce(flatReview(eth(1n), parseEther('0.002')))
      .mockResolvedValueOnce(flatReview(eth(parseEther('0.008')), parseEther('0.002')))
    const r = await port().p.review(ask, () => {})
    expect(F.reviewTransfer.mock.calls.map((c) => c[4])).toEqual(['0.000000000000000001', '0.009', '0.000000000000000001', '0.008'])
    expect([r.amount, r.less, r.fee?.total]).toEqual([parseEther('0.008'), true, parseEther('0.002')])

    // fee rises twice: bounded retries end in Max's own words
    F.reviewTransfer.mockReset()
    F.reviewTransfer
      .mockResolvedValueOnce(flatReview(eth(1n), parseEther('0.001')))
      .mockRejectedValueOnce(new LowEth(F.balance, parseEther('0.009'), parseEther('0.002')))
      .mockResolvedValueOnce(flatReview(eth(1n), parseEther('0.002')))
      .mockRejectedValueOnce(new LowEth(F.balance, parseEther('0.008')))
    await expect(port().p.review(ask, () => {})).rejects.toThrow(MAX_TEXTS.moved)
    expect(F.reviewTransfer.mock.calls.map((c) => c[4])).toEqual(['0.000000000000000001', '0.009', '0.000000000000000001', '0.008'])

    // fee rises past the entire balance before the retry
    F.reviewTransfer.mockReset()
    F.reviewTransfer
      .mockResolvedValueOnce(flatReview(eth(1n), parseEther('0.001')))
      .mockRejectedValueOnce(new LowEth(F.balance, parseEther('0.009'), parseEther('0.012')))
      .mockRejectedValueOnce(new LowEth(F.balance, 1n, parseEther('0.012')))
    await expect(port().p.review(ask, () => {})).rejects.toThrow(MAX_TEXTS.noRoom('ETH'))

    // a non-LowEth refusal on the second review is kept without retrying
    F.reviewTransfer.mockReset()
    F.reviewTransfer
      .mockResolvedValueOnce(flatReview(eth(1n), parseEther('0.001')))
      .mockRejectedValueOnce(new Error('The relayer is down.'))
    await expect(port().p.review(ask, () => {})).rejects.toThrow('The relayer is down.')
    expect(F.reviewTransfer).toHaveBeenCalledTimes(2)

    // shared Safe's Max: same retry and cap on LowEth
    F.reviewTeamTransfer
      .mockResolvedValueOnce(teamProposal(eth(1n), parseEther('0.001')))
      .mockRejectedValueOnce(new LowEth(F.balance, parseEther('0.009'), parseEther('0.002'), true))
      .mockResolvedValueOnce(teamProposal(eth(1n), parseEther('0.002')))
      .mockResolvedValueOnce(teamProposal(eth(parseEther('0.008')), parseEther('0.002')))
    const tr = await team().p.review(ask, () => {})
    expect(F.reviewTeamTransfer.mock.calls.map((c) => c[4])).toEqual(['0.000000000000000001', '0.009', '0.000000000000000001', '0.008'])
    expect([tr.amount, tr.less, tr.fee?.total]).toEqual([parseEther('0.008'), true, parseEther('0.002')])

    F.reviewTeamTransfer.mockReset()
    F.reviewTeamTransfer
      .mockResolvedValueOnce(teamProposal(eth(1n), parseEther('0.001')))
      .mockRejectedValueOnce(new LowEth(F.balance, parseEther('0.009'), parseEther('0.002'), true))
      .mockResolvedValueOnce(teamProposal(eth(1n), parseEther('0.002')))
      .mockRejectedValueOnce(new LowEth(F.balance, parseEther('0.008'), parseEther('0.003'), true))
    await expect(team().p.review(ask, () => {})).rejects.toThrow(MAX_TEXTS.moved)
  })

  it('each refusal keeps its words: johba’s review, a payment that waits, a token not listed', async () => {
    F.reviewTransfer.mockRejectedValue(new Error('Enter a positive amount within your Safe balance.'))
    await expect(port().p.review({ to: TO, amount: '5', token: null, max: false, balance: F.balance }, () => {})).rejects.toThrow('Enter a positive amount within your Safe balance.')
    F.requireNextPayment.mockRejectedValueOnce(new Error('Check the pending payment first.'))
    await expect(port().p.review({ to: TO, amount: '0.001', token: null, max: false, balance: F.balance }, () => {})).rejects.toThrow('Check the pending payment first.')
    await expect(port().p.review({ to: TO, amount: '1', token: getAddress('0x00000000000000000000000000000000000000d1'), max: false, balance: null }, () => {})).rejects.toThrow(TEXTS.unlisted)
  })

  it('where the ETH doesn’t cover the payment and the fee: the review says so in LOW_ETH’s words (Q323); Max where the fee alone is more: Max’s own line', async () => {
    // as quoteFlat refuses (lib/flat-relay.ts): where the relayer refused the quote, and where the quote showed it
    const ask = { to: TO, amount: '0.01', token: null, max: false, balance: F.balance }
    F.reviewTransfer.mockRejectedValueOnce(new LowEth(F.balance, parseEther('0.01')))
    await expect(port().p.review(ask, () => {})).rejects.toThrow(/^Your wallet needs more ETH to pay the fee for this transaction\. It holds 0\.01 ETH, and this transaction sends 0\.01 ETH\.$/)
    F.reviewTransfer.mockRejectedValueOnce(new LowEth(F.balance, parseEther('0.0099'), 712_345_678_901_234n))
    await expect(port().p.review({ ...ask, amount: '0.0099' }, () => {})).rejects.toThrow(/^Your wallet needs more ETH to pay the fee for this transaction\. It holds 0\.01 ETH, and this transaction sends 0\.0099 ETH; the fee is up to 0\.000713 ETH\.$/)
    // a token payment sends no ETH
    F.reviewTransfer.mockRejectedValueOnce(new LowEth(parseEther('0.0001'), 0n, parseEther('0.0003')))
    await expect(port().p.review({ to: TO, amount: '1', token: USDC, max: false, balance: 2_000_000n }, () => {})).rejects.toThrow(/^Your wallet needs more ETH to pay the fee for this transaction\. It holds 0\.0001 ETH; the fee is up to 0\.0003 ETH\.$/)
    // Max of ETH: the relayer refuses even the smallest amount, as where the fee leaves nothing
    F.reviewTransfer.mockRejectedValueOnce(new LowEth(F.balance, 1n))
    await expect(port().p.review({ ...ask, max: true }, () => {})).rejects.toThrow(MAX_TEXTS.noRoom('ETH'))
    F.reviewTransfer.mockResolvedValueOnce(flatReview({ kind: 'eth', nonce: 4n, to: TO, value: 1n }, F.balance))
    await expect(port().p.review({ ...ask, max: true }, () => {})).rejects.toThrow(MAX_TEXTS.noRoom('ETH'))
  })

  it('the list: ETH, then the listed tokens it holds', async () => {
    const rows = await port().p.rows()
    expect(rows).toEqual([
      { chain: CHAIN, token: null, symbol: 'ETH', decimals: 18, balance: F.balance },
      { chain: CHAIN, token: USDC, symbol: 'USDC', decimals: 6, balance: 2_000_000n },
    ])
    expect(port().p.canOther).toBe(false)
    expect(await port().p.token(USDC)).toEqual({ label: { symbol: 'USDC', decimals: 6 }, balance: 2_000_000n })
  })

  it('the hold signs once: johba’s payment of the reviewed intent, quote, key and wallet, and the result follows it', async () => {
    const fr = flatReview({ kind: 'eth', nonce: 4n, to: TO, value: 10n ** 14n })
    F.reviewTransfer.mockResolvedValue(fr)
    F.flatPayment.mockResolvedValue({})
    const { p, sent } = port()
    const r = await p.review({ to: TO, amount: '0.0001', token: null, max: false, balance: F.balance }, () => {})
    await p.sign!(r, () => {})
    await expect(p.sign!(r, () => {})).rejects.toThrow(TEXTS.again)
    await sent.mock.calls[0][0].run
    expect(F.flatPayment).toHaveBeenCalledOnce()
    expect(F.flatPayment.mock.calls[0].slice(2)).toEqual([fr.intent, expect.any(Function), fr.quote, fr.tree, fr.wallet])
    expect(sent).toHaveBeenCalledOnce()
    expect(sent.mock.calls[0][0]).toMatchObject({ review: r, flat: fr })
  })

  it('a phone signs over the review: closed, the same review asks again; signed, the result follows', async () => {
    const fr = flatReview({ kind: 'eth', nonce: 4n, to: TO, value: 10n ** 14n })
    fr.wallet = { ...fr.wallet, holder: 'phone' }
    F.reviewTransfer.mockResolvedValue(fr)
    const { p, sent } = port()
    const r = await p.review({ to: TO, amount: '0.0001', token: null, max: false, balance: F.balance }, () => {})
    F.flatPayment.mockImplementationOnce(async (...a: any[]) => { a[3](PHONE_STEP); throw new PhoneCancelled() })
    await expect(p.sign!(r, () => {})).rejects.toThrow(PHONE_CLOSED)
    expect(sent).not.toHaveBeenCalled()
    let paid!: () => void
    F.flatPayment.mockImplementationOnce(async (...a: any[]) => { a[3](PHONE_STEP); a[3]('Preparing the signed transaction'); await new Promise<void>(ok => { paid = ok }) })
    await p.sign!(r, () => {})
    expect(sent).toHaveBeenCalledOnce()
    expect(F.reviewTransfer).toHaveBeenCalledOnce()
    expect(F.flatPayment.mock.calls[1].slice(4)).toEqual(F.flatPayment.mock.calls[0].slice(4))
    paid()
  })

  it('signs only what it reviewed: a review it didn’t give is refused', async () => {
    F.reviewTransfer.mockResolvedValue(flatReview({ kind: 'eth', nonce: 4n, to: TO, value: 10n ** 14n }))
    const { p } = port()
    const r = await p.review({ to: TO, amount: '0.0001', token: null, max: false, balance: F.balance }, () => {})
    await expect(p.sign!({ ...r, amount: 10n ** 15n }, () => {})).rejects.toThrow(TEXTS.again)
    expect(F.flatPayment).not.toHaveBeenCalled()
  })
})

describe('where the payment stands after the hold', () => {
  const pending = { hash: HASH, included: undefined }
  it('in its block until the wallet records it; left pending without one: johba’s pending screen', async () => {
    F.readPendingFlat.mockResolvedValueOnce({ ...pending, included: { transaction: `0x${'cd'.repeat(32)}`, block: 7n } })
    expect(await standing(env as never, CHAIN, SAFE, HASH)).toEqual({ phase: 'included', hash: `0x${'cd'.repeat(32)}`, block: 7n, pending: HASH })
    // its own payment, never another one that waits beside it (#364)
    expect(F.readPendingFlat.mock.calls[0][2]).toBe(HASH)
    // a lost answer: the signed payment stays, and is sent again from johba's screen, never signed again
    F.readPendingFlat.mockResolvedValueOnce(pending)
    expect(await standing(env as never, CHAIN, SAFE, HASH)).toEqual({ phase: 'pending', hash: null, pending: HASH })
  })

  it('paid or failed as recorded, where the last outcome is its own, listed in Activity where it ran on chain; else nothing of it was kept', async () => {
    F.lastFlatOutcome.mockResolvedValueOnce({ status: 'paid', hash: HASH, transaction: `0x${'ee'.repeat(32)}` })
    expect(await standing(env as never, CHAIN, SAFE, HASH)).toEqual({ phase: 'paid', hash: `0x${'ee'.repeat(32)}`, listed: true })
    F.lastFlatOutcome.mockResolvedValueOnce({ status: 'failed', hash: HASH, transaction: `0x${'ee'.repeat(32)}` })
    expect(await standing(env as never, CHAIN, SAFE, HASH)).toEqual({ phase: 'failed', hash: `0x${'ee'.repeat(32)}`, why: descriptions.failed, listed: true })
    F.lastFlatOutcome.mockResolvedValueOnce({ status: 'superseded', hash: HASH })
    // in the words of johba's last transfer
    expect(await standing(env as never, CHAIN, SAFE, HASH)).toMatchObject({ phase: 'failed', why: descriptions.superseded, listed: false })
    F.lastFlatOutcome.mockResolvedValueOnce({ status: 'retired', hash: HASH })
    expect(await standing(env as never, CHAIN, SAFE, HASH)).toMatchObject({ phase: 'failed', why: 'The signing keys were retired. This payment can no longer execute.' })
    F.lastFlatOutcome.mockResolvedValueOnce({ status: 'paid', hash: `0x${'01'.repeat(32)}` })
    expect((await standing(env as never, CHAIN, SAFE, HASH)).phase).toBe('none')
  })
})

describe('Home’s block: Review', () => {
  const at = { chain: CHAIN, safe: SAFE, review: CHAIN, txPages: true }
  const mine = { chain: CHAIN, safe: SAFE, nonce: 4n, d: { kind: 'eth', to: TO, value: 1n }, href: `/safe/${CHAIN}/${SAFE}/send/waiting` } as const
  const item = (hash: string) => ({ hashOk: true, hash: hash as `0x${string}`, service: { safeTxHash: hash } }) as never
  it('one that waits, and only one: straight to it, its own screen or its transaction', () => {
    expect(reviewPage({ ...at, all: 1, own: [mine], queued: [] })).toBe(mine.href)
    expect(reviewPage({ ...at, all: 1, own: [], queued: [item(HASH)] })).toBe(`/safe/${CHAIN}/${SAFE}/tx/${HASH}`)
  })
  it('where the host has no transaction’s screen (the wallet, on another network), one in the queue: the waiting screen; its own, still its screen', () => {
    expect(reviewPage({ ...at, txPages: false, all: 1, own: [], queued: [item(HASH)] })).toBe(`/safe/${CHAIN}/${SAFE}/waiting`)
    expect(reviewPage({ ...at, txPages: false, all: 1, own: [mine], queued: [] })).toBe(mine.href)
  })
  it('more than one, or one on another network: the waiting screen', () => {
    expect(reviewPage({ ...at, all: 2, own: [mine], queued: [item(HASH)] })).toBe(`/safe/${CHAIN}/${SAFE}/waiting`)
    expect(reviewPage({ ...at, all: 2, own: [], queued: [item(HASH), item(HASH)] })).toBe(`/safe/${CHAIN}/${SAFE}/waiting`)
    expect(reviewPage({ ...at, review: 42161, all: 1, own: [], queued: [] })).toBe(`/safe/42161/${SAFE}/waiting/home/${CHAIN}`)
  })
})

describe('the play page: sent when gas is low', () => {
  it('the hold hands the fee choice on; the payment that waits is Home’s, its own screen its page', async () => {
    const sent = vi.fn()
    const p = catalogPort(env as never, { chain: CHAIN, safe: SAFE, homeChain: CHAIN, owner: null, own }, sent)
    vi.useFakeTimers()
    const signing = p.sign!({ to: TO } as never, () => {}, { speed: 'normal', tips: 0, lowGas: true })
    await vi.runAllTimersAsync()
    await signing
    vi.useRealTimers()
    expect(sent.mock.calls[0][1]).toEqual({ speed: 'normal', tips: 0, lowGas: true })
    const { db } = await freshDb()
    expect(await standInWaiting(db)).toEqual([])
    await putSetting(db, LOW_GAS_KEY, { chain: CHAIN, safe: SAFE, to: TO, value: '10000000000000000', decimals: 18, unit: 'ETH', nonce: 4 })
    expect(await standInWaiting(db)).toEqual([{ chain: CHAIN, safe: SAFE, nonce: 4n, d: { kind: 'eth', to: TO, value: 10n ** 16n }, href: `/safe/${CHAIN}/${SAFE}/send/waiting` }])
    await putSetting(db, LOW_GAS_KEY, { chain: CHAIN, safe: SAFE, to: TO, value: '2000000', decimals: 6, unit: 'USDC', token: USDC, nonce: 4 })
    expect(await standInWaiting(db)).toMatchObject([{ d: { kind: 'erc20', token: USDC, to: TO, amount: 2_000_000n }, tokens: { [USDC.toLowerCase()]: { symbol: 'USDC', decimals: 6 } } }])
  })
})

