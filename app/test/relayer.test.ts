// The relayer's requests give up after 20 seconds (#204): a relayer that takes the connection and
// never answers fails as one that doesn't answer, so what waits on its terms (the screens' offer,
// the queues, the background's watch list) goes on without them, and a failed read isn't kept.

import { type Address, getAddress } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { CHAINS } from '../src/lib/chains'
import { putSetting } from '../src/lib/db'
import { queuesAt } from '../src/lib/queues'
import {
  RelayerError,
  type RelayerTerms,
  askQuote,
  cachedTerms,
  chainOffer,
  handIn,
  putRelayerUrl,
  relayedStatus,
  relayerTerms,
} from '../src/lib/relayer'
import { relayed, toJson } from '../src/lib/safe-quote'
import { safeTx, toService } from '../src/lib/safe'
import { ServiceError } from '../src/lib/service'
import { RelayerStandingError, TEAM_TEXTS, teamStanding } from '../src/lib/team-send'
import { watchList } from '../src/lib/waiting-badge'
import { ChainStandIn, safeTxHashOf, stubNetwork } from './chain-stand-in'
import { freshDb } from './helpers'
import { QueueStandIn, RelayerStandIn } from './queue-stand-in'
import { directCore } from './flat-helpers'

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
    await putSetting(db, 'safeAccount', { owner: '0x00000000000000000000000000000000000000e1' })
    await putSetting(db, 'joinedSafes', [{ chain: CHAIN, safe: SAFE, at: 1, name: 'Treasury' }])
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
      relayedStatus(url, h),
      askQuote(url, { chainId: CHAIN, safe: a, to: a, value: '0', data: '0x', operation: 0 }),
      handIn(url, { chainId: CHAIN, safe: a, safeTx: { to: a, value: '0', data: '0x', operation: 0, safeTxGas: '0', baseGas: '0', gasPrice: '0', gasToken: a, refundReceiver: a, nonce: '0' }, signatures: '0x' }),
    ]
    expect(made.map((x) => x.ms)).toEqual(Array(asked.length).fill(20_000))
    expect(f.mock.calls.map(([, init]) => init.signal)).toEqual(made.map((x) => x.c.signal))
    fire()
    await Promise.all(asked.map((p) => expect(p).rejects.toThrow(noAnswer(url))))
  })
})

describe('relayed() distinguishes 404 from outages so callers never treat an unreachable relayer as not handed in', () => {
  const HASH = '0x0000000000000000000000000000000000000000000000000000000000000001' as const

  it('returns null only on 404, returns the view on 200, and throws on network failure or 5xx', async () => {
    const url = freshUrl()
    const { db } = await freshDb()
    await putRelayerUrl(db, url)
    const env = { db, core: {} as never }
    const view = {
      id: HASH,
      chainId: CHAIN,
      safe: SAFE,
      nonce: '0',
      status: 'waiting' as const,
      currency: 'ETH' as const,
      safeTx: { to: SAFE, value: '0', data: '0x' as const, operation: 0, safeTxGas: '0', baseGas: '0', gasPrice: '0', gasToken: SAFE, refundReceiver: SAFE, nonce: '0' },
    }
    vi.stubGlobal('fetch', async () => new Response(JSON.stringify(view), { status: 200, headers: { 'content-type': 'application/json' } }))
    expect(await relayed(env, HASH)).toEqual(view)
    vi.stubGlobal('fetch', async () => new Response(JSON.stringify({ error: 'no such transaction here' }), { status: 404, headers: { 'content-type': 'application/json' } }))
    expect(await relayed(env, HASH)).toBeNull()
    vi.stubGlobal('fetch', async () => new Response(JSON.stringify({ error: 'busy' }), { status: 503, headers: { 'content-type': 'application/json' } }))
    await expect(relayed(env, HASH)).rejects.toThrow(RelayerError)
    vi.stubGlobal('fetch', async () => {
      throw new TypeError('fetch failed')
    })
    await expect(relayed(env, HASH)).rejects.toThrow(noAnswer(url))
  })

  it('teamStanding rejects during a relayer outage while the nonce is open, instead of falling through to ready (duplicate hand-in)', async () => {
    const k1 = privateKeyToAccount(generatePrivateKey())
    const k2 = privateKeyToAccount(generatePrivateKey())
    const chain = new ChainStandIn({ chainId: CHAIN })
    chain.addSafe({ address: SAFE, owners: [k1.address, k2.address], threshold: 2, nonce: 0 })
    const relayer = new RelayerStandIn({ chain })
    const service = new QueueStandIn({ kind: 'service', base: CHAINS[0].service!, chain })
    const tx = safeTx({ to: k1.address, value: 1n, nonce: 0n })
    const hash = safeTxHashOf(CHAIN, SAFE, tx)
    const s1 = await k1.sign({ hash })
    const s2 = await k2.sign({ hash })
    await service.propose(SAFE, { ...toService(tx), contractTransactionHash: hash, sender: k1.address, signature: s1 })
    await service.confirm(hash, { signature: s2 })
    // handed in to the relayer, then the relayer suffers an outage while Safe's service still lists both signatures
    relayer.handIns.push({ chainId: CHAIN, safe: SAFE, safeTx: toJson(tx), signatures: '0x' })
    const { db } = await freshDb()
    await putRelayerUrl(db, relayer.url)
    await putSetting(db, `rpc:${CHAIN}`, chain.rpcUrl)
    const env = { db, core: directCore() }
    const local = { chain: CHAIN, client: chain.ctx().client } as never
    stubNetwork(chain, relayer, service)
    expect(await teamStanding(env, local, SAFE, tx, hash)).toEqual({ phase: 'sending' })
    // the relayer has put it on its way: its word alone, no more than that
    const view = vi.spyOn(relayer as unknown as { view(h: unknown): object }, 'view').mockReturnValue({ id: hash, chainId: CHAIN, safe: SAFE, nonce: '0', status: 'sent', currency: 'ETH', safeTx: toJson(tx) })
    expect(await teamStanding(env, local, SAFE, tx, hash)).toEqual({ phase: 'sending', sent: true })
    view.mockRestore()
    relayer.down = true
    const relayerErr = await teamStanding(env, local, SAFE, tx, hash).catch((e: unknown) => e)
    expect(relayerErr).toBeInstanceOf(RelayerStandingError)
    expect((relayerErr as RelayerStandingError).message).toBe(noAnswer(relayer.url))
    expect((relayerErr as RelayerStandingError).cause).toBeInstanceOf(Error)

    // when the nonce advanced while the relayer is down and the RPC lacks historical state, throw a
    // plain (non-RelayerStandingError) chain/history error rather than RelayerStandingError
    chain.addSafe({ address: SAFE, owners: [k1.address, k2.address], threshold: 2, nonce: 1 })
    const prunedClient = Object.create(chain.ctx().client, {
      getBlockNumber: { value: async () => 10n },
      readContract: {
        value: async (args: { functionName: string; blockNumber?: bigint }) => {
          if (args.blockNumber !== undefined) throw new Error('missing trie node')
          return chain.ctx().client.readContract(args as never)
        },
      },
    })
    const prunedErr = await teamStanding(env, { chain: CHAIN, client: prunedClient } as never, SAFE, tx, hash).catch((e: unknown) => e)
    expect(prunedErr).toBeInstanceOf(Error)
    expect(prunedErr).not.toBeInstanceOf(RelayerStandingError)
    expect((prunedErr as Error).message).toContain('history')

    // when the relayer is back up, the nonce is still open, and a lost proposal never reached any
    // queue (404), report 0 signatures so a resend can proceed instead of failing on 404
    relayer.down = false
    chain.addSafe({ address: SAFE, owners: [k1.address, k2.address], threshold: 2, nonce: 0 })
    const unqueued = safeTx({ to: k2.address, value: 2n, nonce: 0n })
    const unqueuedHash = safeTxHashOf(CHAIN, SAFE, unqueued)
    expect(await teamStanding(env, local, SAFE, unqueued, unqueuedHash)).toEqual({ phase: 'signatures', have: 0, of: 2 })
  })

  it('teamStanding treats a failed Safe service lookup like not held while the relayer says 404 and the nonce is open, without bypassing moved-nonce or relayer-queue errors', async () => {
    const k1 = privateKeyToAccount(generatePrivateKey())
    const k2 = privateKeyToAccount(generatePrivateKey())
    const chain = new ChainStandIn({ chainId: CHAIN })
    chain.addSafe({ address: SAFE, owners: [k1.address, k2.address], threshold: 2, nonce: 0 })
    const relayer = new RelayerStandIn({ chain })
    const service = new QueueStandIn({ kind: 'service', base: CHAINS[0].service!, chain })
    const tx = safeTx({ to: k2.address, value: 2n, nonce: 0n })
    const hash = safeTxHashOf(CHAIN, SAFE, tx)
    const { db } = await freshDb()
    await putRelayerUrl(db, relayer.url)
    await putSetting(db, `rpc:${CHAIN}`, chain.rpcUrl)
    const env = { db, core: directCore() }
    const local = { chain: CHAIN, client: chain.ctx().client } as never
    stubNetwork(chain, relayer, service)

    // Safe's service fails with 500 while the relayer's queue answers 404 and the nonce is open
    service.failReads = 500
    expect(await teamStanding(env, local, SAFE, tx, hash)).toEqual({ phase: 'signatures', have: 0, of: 2 })

    // Same when Safe's service fails at the network layer (unreachable)
    service.failReads = undefined
    service.down = true
    expect(await teamStanding(env, local, SAFE, tx, hash)).toEqual({ phase: 'signatures', have: 0, of: 2 })

    // If the relayer's own queue fails (not just Safe's service), still throw instead of reporting 0 signatures
    relayer.queue.failReads = 503
    await expect(teamStanding(env, local, SAFE, tx, hash)).rejects.toThrow(ServiceError)
    service.down = false
    await expect(teamStanding(env, local, SAFE, tx, hash)).rejects.toThrow(ServiceError)

    // Once another transaction consumes the nonce on chain, a service outage never bypasses the moved-nonce check
    relayer.queue.failReads = undefined
    service.failReads = 500
    const replacement = safeTx({ to: k1.address, value: 3n, nonce: 0n })
    const execHash = chain.execute(SAFE, replacement, '0x')
    chain.intercept(async (method, params) => {
      if (method !== 'eth_getTransactionReceipt' || params[0]?.toLowerCase() !== execHash.toLowerCase()) return undefined
      const t = (await chain.request({ method: 'eth_getTransactionByHash', params: [execHash] })) as Record<string, unknown>
      const logs = await chain.request({ method: 'eth_getLogs', params: [{ address: SAFE, fromBlock: t.blockNumber, toBlock: t.blockNumber }] })
      return {
        transactionHash: t.hash,
        blockHash: t.blockHash,
        blockNumber: t.blockNumber,
        transactionIndex: '0x0',
        from: t.from,
        to: t.to,
        status: '0x1',
        gasUsed: '0x5208',
        cumulativeGasUsed: '0x5208',
        effectiveGasPrice: '0x1',
        logsBloom: `0x${'00'.repeat(256)}`,
        logs,
      }
    })
    expect(await teamStanding(env, local, SAFE, tx, hash)).toEqual({ phase: 'failed', why: TEAM_TEXTS.replaced })
  })
})
