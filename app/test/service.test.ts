// The queue reads give up after 20 seconds (#204): the relayer's queue and Safe's Transaction
// Service, read through lib/service.ts. A queue that takes the connection and never answers, or
// whose answer stops partway, fails as one that doesn't answer: Home's queue list and a
// transaction's screen go on with the queue that answered and say which didn't (QueuesAway), or
// show the error where neither did. Writes (proposals, confirmations) have no time limit. The chain
// and the queues are stand-ins (chain-stand-in.ts, queue-stand-in.ts). No network.

import { type Address, getAddress } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { CHAINS } from '../src/lib/chains'
import { putSetting } from '../src/lib/db'
import { listingHash, queue, safeTxHash } from '../src/lib/flows'
import { postProposal, queuesFor, transaction } from '../src/lib/queues'
import { type SafeTx, safeTx, toService } from '../src/lib/safe'
import { ServiceError, type ServiceTx } from '../src/lib/service'
import { ChainStandIn, type Endpoint, stubNetwork } from './chain-stand-in'
import { directCore, freshDb } from './helpers'
import { QueueStandIn, RelayerStandIn } from './queue-stand-in'

const core = directCore()
const CHAIN = CHAINS[0].id
const SAFE = getAddress('0x00000000000000000000000000000000000005af')
const TO = getAddress('0x00000000000000000000000000000000000000b0')
const alice = privateKeyToAccount(generatePrivateKey())
const bob = privateKeyToAccount(generatePrivateKey())
const TX = safeTx({ to: TO, value: 10n ** 16n, nonce: 4n })
const hashOf = listingHash(core, CHAIN, SAFE)
const hash = (t: SafeTx) => safeTxHash(core, CHAIN, SAFE, t)
const row = async (t: SafeTx): Promise<ServiceTx> => ({ safe: SAFE, ...toService(t), safeTxHash: await hash(t), isExecuted: false, confirmations: [] }) as unknown as ServiceTx

const RELAYER_LATE = 'The relayer’s queue didn’t answer within 20 seconds'
const SERVICE_LATE = 'Safe’s Transaction Service didn’t answer within 20 seconds'

/** The time limits the requests ask for, given up by hand (`fire`) where 20 seconds would pass. */
function limits() {
  const made: { ms: number; c: AbortController }[] = []
  vi.spyOn(AbortSignal, 'timeout').mockImplementation((ms) => {
    const c = new AbortController()
    made.push({ ms, c })
    return c.signal
  })
  const fire = (signals: AbortSignal[]) => made.filter((x) => signals.includes(x.c.signal)).forEach((x) => x.c.abort(new DOMException('The operation timed out.', 'TimeoutError')))
  return { made, fire }
}

type Stuck = 'hangs' | 'partway'

/** A queue at `base` that takes each request and answers nothing until it gives up ('hangs'), or
 * answers 200 and the start of a list, then nothing more ('partway'). */
function stuckAt(base: string, how: Stuck): Endpoint & { signals: AbortSignal[] } {
  const signals: AbortSignal[] = []
  return {
    signals,
    handles: (url) => url.startsWith(`${base}/`),
    handle: async (_url, init) => {
      const signal = init!.signal!
      signals.push(signal)
      if (how === 'hangs') return new Promise<Response>((_ok, no) => signal.addEventListener('abort', () => no(signal.reason)))
      const body = new ReadableStream<Uint8Array>({
        start(c) {
          c.enqueue(new TextEncoder().encode('{"count":1,"next":null,"results":['))
          signal.addEventListener('abort', () => c.error(signal.reason))
        },
      })
      return new Response(body, { status: 200, headers: { 'content-type': 'application/json' } })
    },
  }
}

const settled = (p: Promise<unknown>) => {
  const s = { done: false }
  p.then(
    () => (s.done = true),
    () => (s.done = true),
  )
  return s
}

/** A 2-of-2 Safe of alice and bob at nonce 4, TX proposed in both queues; `relayer` or `service`
 * stuck as asked. Every request is seen, with what it was sent. */
async function world(o: { relayer?: Stuck; service?: Stuck } = {}) {
  const chain = new ChainStandIn({ chainId: CHAIN })
  chain.addSafe({ address: SAFE, owners: [alice.address, bob.address], threshold: 2, nonce: 4 })
  const r = new RelayerStandIn({ chain, feeAccount: alice.address, currencies: {}, limits: null })
  const s = new QueueStandIn({ kind: 'service', base: CHAINS[0].service!, chain })
  r.queue.put(await row(TX))
  s.put(await row(TX))
  const stuck = { relayer: o.relayer && stuckAt(r.queue.base, o.relayer), service: o.service && stuckAt(s.base, o.service) }
  stubNetwork(...[stuck.relayer, stuck.service].filter((e): e is Endpoint & { signals: AbortSignal[] } => !!e), chain, r, s)
  const seen: { url: string; init?: RequestInit }[] = []
  const inner = globalThis.fetch
  vi.stubGlobal('fetch', (url: string, init?: RequestInit) => {
    seen.push({ url: String(url), init })
    return inner(url, init)
  })
  const { db } = await freshDb()
  await putSetting(db, `rpc:${CHAIN}`, chain.rpcUrl)
  await putSetting(db, 'relayer', r.url)
  return { env: { db, core }, r, s, stuck, seen }
}

afterEach(() => {
  vi.restoreAllMocks()
  vi.unstubAllGlobals()
})

describe('Home’s queue list, with a queue that never answers (#204)', () => {
  it('Safe’s service never answers: after 20 seconds the list is the relayer’s queue’s, and says Safe’s service didn’t answer', async () => {
    const { made, fire } = limits()
    const { env, stuck } = await world({ service: 'hangs' })
    const p = queue(env, { owner: bob.address }, CHAIN, SAFE, 4)
    const s = settled(p)
    await vi.waitFor(() => expect(stuck.service!.signals).toHaveLength(1))
    await new Promise((ok) => setTimeout(ok, 20))
    // the relayer's queue has answered; the list waits for the other one
    expect(s.done).toBe(false)
    expect(made.find((x) => x.c.signal === stuck.service!.signals[0])!.ms).toBe(20_000)
    fire(stuck.service!.signals)
    const got = await p
    expect(got.items.map((i) => i.hash)).toEqual([await hash(TX)])
    expect(got.items[0].held).toEqual(['relayer'])
    expect(got.away).toEqual([{ source: 'service', error: SERVICE_LATE }])
  })

  it('the relayer’s queue stops answering partway: after 20 seconds the list is Safe’s service’s, and says the relayer’s queue didn’t answer', async () => {
    const { fire } = limits()
    const { env, stuck } = await world({ relayer: 'partway' })
    const p = queue(env, { owner: bob.address }, CHAIN, SAFE, 4)
    const s = settled(p)
    await vi.waitFor(() => expect(stuck.relayer!.signals).toHaveLength(1))
    await new Promise((ok) => setTimeout(ok, 20))
    expect(s.done).toBe(false)
    fire(stuck.relayer!.signals)
    const got = await p
    expect(got.items.map((i) => i.held)).toEqual([['service']])
    // QueuesAway (safe-shared.tsx) shows it, never an empty list from the relayer's queue
    expect(got.away).toEqual([{ source: 'relayer', error: RELAYER_LATE }])
  })

  it('both answer: the list as before, each read with a time limit of 20 seconds', async () => {
    const { made } = limits()
    const { env, r, s, seen } = await world()
    const got = await queue(env, { owner: bob.address }, CHAIN, SAFE, 4)
    expect(got.items.map((i) => i.held)).toEqual([['relayer', 'service']])
    expect(got.away).toEqual([])
    const reads = seen.filter((x) => x.url.startsWith(`${r.queue.base}/`) || x.url.startsWith(`${s.base}/`))
    expect(reads).toHaveLength(2)
    for (const x of reads) expect(made.find((m) => m.c.signal === x.init?.signal)?.ms).toBe(20_000)
  })
})

describe('a transaction’s screen, with a queue that never answers (#204)', () => {
  it('one queue never answers: the transaction from the other, with the one that didn’t answer named', async () => {
    const { fire } = limits()
    const { env, stuck } = await world({ relayer: 'hangs' })
    const p = transaction(await queuesFor(env.db, CHAIN), await hash(TX), hashOf)
    await vi.waitFor(() => expect(stuck.relayer!.signals).toHaveLength(1))
    fire(stuck.relayer!.signals)
    const got = await p
    expect(got.value.held).toEqual(['service'])
    expect(got.away).toEqual([{ source: 'relayer', error: RELAYER_LATE }])
  })

  it('neither answers: the read fails, and the screen says so (its loadError), where it stayed on loading', async () => {
    const { fire } = limits()
    const { env, stuck } = await world({ relayer: 'hangs', service: 'partway' })
    const p = transaction(await queuesFor(env.db, CHAIN), await hash(TX), hashOf)
    await vi.waitFor(() => expect([...stuck.relayer!.signals, ...stuck.service!.signals]).toHaveLength(2))
    fire([...stuck.relayer!.signals, ...stuck.service!.signals])
    const e = await p.catch((x) => x)
    expect(e).toBeInstanceOf(ServiceError)
    // each error a sentence of its own, so the two read apart
    expect(e.message).toBe(`${RELAYER_LATE}. ${SERVICE_LATE}.`)
  })
})

describe('writes have no time limit', () => {
  it('a proposal goes to both queues without one; only the reads around it have one', async () => {
    const { made } = limits()
    const { env, r, s, seen } = await world()
    const t = { ...TX, nonce: 5n }
    const h = await hash(t)
    const posted = await postProposal(await queuesFor(env.db, CHAIN), SAFE, t, h, alice.address as Address, await alice.sign({ hash: h }), () => {})
    expect(posted.mirror).toBeUndefined()
    const posts = seen.filter((x) => x.init?.method === 'POST')
    expect(posts.map((x) => x.url)).toEqual([`${r.queue.base}/v2/safes/${SAFE}/multisig-transactions/`, `${s.base}/v2/safes/${SAFE}/multisig-transactions/`])
    for (const x of posts) expect(x.init!.signal).toBeUndefined()
    // the relayer's terms, read for the queues' paths, are the only request with a limit here
    expect(made).toHaveLength(seen.filter((x) => (x.init?.method ?? 'GET') === 'GET').length)
  })
})
