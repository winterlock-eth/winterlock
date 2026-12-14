// The relayer's requests give up after 20 seconds (#204): a relayer that takes the connection and
// never answers fails as one that doesn't answer, so what waits on its terms (the screens' offer,
// the queues, the background's watch list) goes on without them, and a failed read isn't kept.

import { type Address, getAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { CHAINS } from '../src/lib/chains'
import { putSetting, writeStrict } from '../src/lib/db'
import { queuesAt } from '../src/lib/queues'
import {
  type RelayerTerms,
  askApply,
  askQuote,
  askSetup,
  cachedTerms,
  chainOffer,
  handIn,
  handInOps,
  putRelayerUrl,
  relayedStatus,
  relayerOps,
  relayerTerms,
  setupStatus,
} from '../src/lib/relayer'
import { watchList } from '../src/lib/waiting-badge'
import { freshDb } from './helpers'

const CHAIN = CHAINS[0].id
const USDC = getAddress('0x00000000000000000000000000000000000005dc')
const SAFE = getAddress('0x00000000000000000000000000000000000005a1')
const TERMS: RelayerTerms = {
  chains: [{ chainId: CHAIN, name: CHAINS[0].name, currencies: { USDC, ETH: null }, queue: `/queue/${CHAIN}/api` }],
  feeAccount: getAddress('0x00000000000000000000000000000000000000fe'),
  feeUsd: '0.1',
  usdDecimals: 6,
  queueLimits: { perNonce: 5 },
}

// the terms are kept by the relayer's URL: a new one for each test
let relayers = 0
const freshUrl = () => `https://relayer-${++relayers}.time-limit.test`
const noAnswer = (url: string) => `The relayer at ${url} doesn’t answer.`

/** The time limits the requests ask for, given up by hand (`fire`) where 20 seconds would pass. */
function limits() {
  const made: { ms: number; c: AbortController }[] = []
  vi.spyOn(AbortSignal, 'timeout').mockImplementation((ms) => {
    const c = new AbortController()
    made.push({ ms, c })
    return c.signal
  })
  return { made, fire: () => made.forEach((x) => x.c.abort(new DOMException('The operation timed out.', 'TimeoutError'))) }
}

/** A relayer that takes each request and answers nothing until the request gives up. */
function hanging() {
  const f = vi.fn((_u: string, init: RequestInit) => new Promise<Response>((_ok, no) => init.signal!.addEventListener('abort', () => no(init.signal!.reason))))
  vi.stubGlobal('fetch', f)
  return f
}

/** A relayer that answers its terms at once. */
function answering() {
  const f = vi.fn(async (_u: string, _init: RequestInit) => new Response(JSON.stringify(TERMS), { status: 200, headers: { 'content-type': 'application/json' } }))
  vi.stubGlobal('fetch', f)
  return f
}

const settled = (p: Promise<unknown>) => {
  const s = { done: false }
  p.then(
    () => (s.done = true),
    () => (s.done = true),
  )
  return s
}

afterEach(() => {
  vi.restoreAllMocks()
  vi.unstubAllGlobals()
})

describe('the relayer’s terms, with a time limit (#204)', () => {
  it('a relayer that never answers: the terms fail as unavailable after 20 seconds, and the failure isn’t kept', async () => {
    const url = freshUrl()
    const { made, fire } = limits()
    const f = hanging()
    const terms = cachedTerms(url)
    const s = settled(terms)
    expect(made.map((x) => x.ms)).toEqual([20_000])
    expect(f.mock.calls[0][1].signal).toBe(made[0].c.signal)
    await new Promise((r) => setTimeout(r, 20))
    expect(s.done).toBe(false)
    // a second reader waits on the same request
    const again = cachedTerms(url)
    expect(f).toHaveBeenCalledTimes(1)
    fire()
    await expect(terms).rejects.toThrow(noAnswer(url))
    await expect(again).rejects.toThrow(noAnswer(url))
    // the next read asks again, and keeps an answer
    const g = answering()
    expect(await cachedTerms(url)).toEqual(TERMS)
    expect(await cachedTerms(url)).toEqual(TERMS)
    expect(g).toHaveBeenCalledTimes(1)
  })

  it('what waits on them goes on: the offer is unavailable, the queues take the usual path, the watch list is made', async () => {
    const url = freshUrl()
    const { db } = await freshDb()
    await putRelayerUrl(db, url)
    await writeStrict(db, 'device', [{ id: 'this', kind: 'admin', owner: '0x00000000000000000000000000000000000000e1' }])
    await putSetting(db, 'adminSafes', [{ chain: CHAIN, safe: SAFE, at: 1, name: 'Treasury' }])
    const { made, fire } = limits()
    const f = hanging()
    const offer = chainOffer(db, CHAIN)
    const queues = queuesAt(url, CHAIN, false)
    const list = watchList(db)
    const s = [settled(offer), settled(queues), settled(list)]
    await vi.waitFor(() => expect(made.length).toBe(1))
    await new Promise((r) => setTimeout(r, 20))
    expect(s.map((x) => x.done)).toEqual([false, false, false])
    expect(f).toHaveBeenCalledTimes(1)
    fire()
    // the screens' useChainOffer takes this failure as "none" (safe-shared.tsx)
    await expect(offer).rejects.toThrow(noAnswer(url))
    const q = await queues
    expect(q.relayer!.read.base).toBe(`${url}/queue/${CHAIN}/api`)
    expect(q.limits).toBeNull()
    expect((await list).safes.map((x) => x.queues[0])).toEqual([`${url}/queue/${CHAIN}/api`])
  })

  it('an answer that stops coming partway is no answer, never empty terms kept for ten minutes', async () => {
    const url = freshUrl()
    const { made, fire } = limits()
    const f = vi.fn(async (_u: string, init: RequestInit) => {
      const body = new ReadableStream<Uint8Array>({
        start(c) {
          c.enqueue(new TextEncoder().encode('{"chains":'))
          init.signal!.addEventListener('abort', () => c.error(init.signal!.reason))
        },
      })
      return new Response(body, { status: 200, headers: { 'content-type': 'application/json' } })
    })
    vi.stubGlobal('fetch', f)
    const terms = cachedTerms(url)
    await vi.waitFor(() => expect(f).toHaveBeenCalledTimes(1))
    fire()
    await expect(terms).rejects.toThrow(noAnswer(url))
    expect(made).toHaveLength(1)
    answering()
    expect(await cachedTerms(url)).toEqual(TERMS)
  })

  it('an answer in time works as before', async () => {
    const url = freshUrl()
    const { db } = await freshDb()
    await putRelayerUrl(db, url)
    const f = answering()
    expect(await chainOffer(db, CHAIN)).toEqual({ usdc: USDC, freeSetups: false, grantUsdc: null, onlyQueue: false })
    const q = await queuesAt(url, CHAIN, false)
    expect(q.limits).toEqual({ perNonce: 5 })
    expect(f).toHaveBeenCalledTimes(1)
    expect(f.mock.calls[0][1].signal).toBeInstanceOf(AbortSignal)
  })

  it('every request to the relayer has the same time limit, and one past it doesn’t answer', async () => {
    const url = freshUrl()
    const { made, fire } = limits()
    const f = hanging()
    const h = '0x0000000000000000000000000000000000000000000000000000000000000001' as const
    const a = SAFE as Address
    const asked = [
      relayerTerms(url),
      relayerOps(url, a),
      setupStatus(url, h),
      relayedStatus(url, h),
      askSetup(url, { chainId: CHAIN, safe: a, firstAdmin: { verifier: a, key: '0x' }, ownerCode: a, operations: [], enroll: '0x' }),
      handInOps(url, { chainId: CHAIN, firstAdmin: { verifier: a, key: '0x' }, ownerCode: a, operations: [] }),
      askApply(url, { chainId: CHAIN, owner: a }),
      askQuote(url, { chainId: CHAIN, safe: a, to: a, value: '0', data: '0x', operation: 0 }),
      handIn(url, { chainId: CHAIN, safe: a, safeTx: { to: a, value: '0', data: '0x', operation: 0, safeTxGas: '0', baseGas: '0', gasPrice: '0', gasToken: a, refundReceiver: a, nonce: '0' }, signatures: '0x' }),
    ]
    expect(made.map((x) => x.ms)).toEqual(Array(asked.length).fill(20_000))
    expect(f.mock.calls.map(([, init]) => init.signal)).toEqual(made.map((x) => x.c.signal))
    fire()
    await Promise.all(asked.map((p) => expect(p).rejects.toThrow(noAnswer(url))))
  })
})
