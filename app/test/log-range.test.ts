// The flat wallet's history reads within public RPC limits (lib/log-range.ts) and its finality rule
// (lib/flat-receipt.ts, finalBlock and confirmation), against fake RPCs: a viem client over a custom
// transport that answers as public nodes do.

import { type Hex, createPublicClient, custom, numberToHex, parseAbiItem, toHex } from 'viem'
import { afterEach, describe, expect, it } from 'vitest'
import { FLAT_CHAIN_PARAMS, historyFloor, logBlocks } from '../src/lib/flat-chain-params'
import { confirmation, consumedNonce, finalBlock } from '../src/lib/flat-receipt'
import {
  HistoryUnavailableError, LongReadError, MAX_HALVINGS, isHistoryUnavailable, isPrunedHistory, isRangeError, readChainLogs, readLogRange,
} from '../src/lib/log-range'

const TRANSFER = parseAbiItem('event Transfer(address indexed from, address indexed to, uint256 value)')
const TOKEN = '0x00000000000000000000000000000000000000aa'
const word = (n: bigint | number) => toHex(BigInt(n), { size: 32 })

type Rpc = { method: string; params?: any }
class RpcFail extends Error {
  constructor(readonly code: number, message: string) { super(message) }
}

/** A node with Transfer logs in the given blocks, two per block, that refuses wider eth_getLogs
 * ranges than `cap` blocks as Base Sepolia's RPC does. `requests` records each range asked. */
function fakeNode(cap: bigint, blocks: bigint[], extra: (rpc: Rpc) => unknown = () => undefined) {
  const requests: [bigint, bigint][] = []
  const logs = blocks.flatMap((b) => [0, 1].map((i) => ({
    address: TOKEN, blockNumber: numberToHex(b), blockHash: word(b), logIndex: numberToHex(i), transactionIndex: '0x0',
    transactionHash: word(b * 10n + BigInt(i)), removed: false, data: word(b * 10n + BigInt(i)),
    topics: [word(BigInt('0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef')), word(1), word(2)],
  })))
  const client = createPublicClient({
    transport: custom({
      async request(rpc: Rpc) {
        const answer = extra(rpc)
        if (answer !== undefined) return answer
        if (rpc.method !== 'eth_getLogs') throw new Error('unexpected ' + rpc.method)
        const [{ fromBlock, toBlock }] = rpc.params
        const from = BigInt(fromBlock)
        const to = BigInt(toBlock)
        requests.push([from, to])
        if (to - from + 1n > cap) throw new RpcFail(-32614, `eth_getLogs is limited to a ${cap - 1n} range`)
        return logs.filter((l) => BigInt(l.blockNumber) >= from && BigInt(l.blockNumber) <= to)
      },
    }, { retryCount: 0 }),
  })
  const read = (range: { fromBlock: bigint; toBlock: bigint }) => client.getLogs({ address: TOKEN, event: TRANSFER, strict: true, ...range })
  return { client, requests, read }
}

const order = (logs: { blockNumber: bigint; logIndex: number }[]) => logs.map((l) => `${l.blockNumber}:${l.logIndex}`)

describe('readLogRange', () => {
  it('reads within a 201-block cap, in chain order, every log once', async () => {
    const blocks = [1000n, 1200n, 1201n, 1401n, 1650n, 2000n]
    const { read, requests } = fakeNode(201n, blocks)
    const logs = await readLogRange(read, { fromBlock: 1000n, toBlock: 2000n, floor: 0n, maxBlocks: 201n })
    expect(requests).toEqual([[1000n, 1200n], [1201n, 1401n], [1402n, 1602n], [1603n, 1803n], [1804n, 2000n]])
    expect(order(logs)).toEqual(blocks.flatMap((b) => [`${b}:0`, `${b}:1`]))
  })

  it('halves a request the RPC refuses as too wide, keeps the smaller size, and loses no log', async () => {
    const blocks = [0n, 199n, 200n, 201n, 777n, 999n]
    const { read, requests } = fakeNode(201n, blocks)
    const logs = await readLogRange(read, { fromBlock: 0n, toBlock: 999n, floor: 0n, maxBlocks: 1_000n })
    // 1,000 → 500 → 250 → 125 blocks, then 125 at a time
    expect(requests.slice(0, 4)).toEqual([[0n, 999n], [0n, 499n], [0n, 249n], [0n, 124n]])
    expect(requests.slice(4).every(([from, to]) => to - from + 1n <= 125n)).toBe(true)
    expect(requests.at(-1)?.[1]).toBe(999n)
    expect(order(logs)).toEqual(blocks.flatMap((b) => [`${b}:0`, `${b}:1`]))
  })

  it('stops halving after a bounded number of tries', async () => {
    const { read, requests } = fakeNode(1n, [5n])
    await expect(readLogRange(read, { fromBlock: 0n, toBlock: 999n, floor: 0n, maxBlocks: 1_000n })).rejects.toThrow('limited to a')
    expect(requests).toHaveLength(MAX_HALVINGS + 1)
    const once = fakeNode(1n, [5n])
    await expect(readLogRange(once.read, { fromBlock: 0n, toBlock: 999n, floor: 0n, maxBlocks: 1_000n, halvings: 2 })).rejects.toThrow()
    expect(once.requests).toEqual([[0n, 999n], [0n, 499n], [0n, 249n]])
  })

  it('never reads below the floor', async () => {
    const { read, requests } = fakeNode(201n, [10n, 499n, 500n, 600n])
    const logs = await readLogRange(read, { fromBlock: 0n, toBlock: 700n, floor: 500n, maxBlocks: 201n })
    expect(requests).toEqual([[500n, 700n]])
    expect(order(logs)).toEqual(['500:0', '500:1', '600:0', '600:1'])
    // a range wholly under the floor asks nothing
    const none = fakeNode(201n, [10n])
    expect(await readLogRange(none.read, { fromBlock: 0n, toBlock: 499n, floor: 500n, maxBlocks: 201n })).toEqual([])
    expect(none.requests).toEqual([])
  })

  it('refuses a read longer than its request budget before asking', async () => {
    const { read, requests } = fakeNode(201n, [])
    await expect(readLogRange(read, { fromBlock: 0n, toBlock: 201n * 10n, floor: 0n, maxBlocks: 201n, maxRequests: 10 }))
      .rejects.toBeInstanceOf(LongReadError)
    expect(requests).toEqual([])
    expect(await readLogRange(read, { fromBlock: 0n, toBlock: 201n * 10n - 1n, floor: 0n, maxBlocks: 201n, maxRequests: 10 })).toEqual([])
    expect(requests).toHaveLength(10)
  })

  it('tells pruned history from a range error, and doesn\'t halve on a rate limit', async () => {
    const pruned = fakeNode(201n, [], (rpc) => { if (rpc.method === 'eth_getLogs') throw new RpcFail(4444, 'pruned history unavailable') })
    await expect(readLogRange(pruned.read, { fromBlock: 0n, toBlock: 10n, floor: 0n, maxBlocks: 201n })).rejects.toBeInstanceOf(HistoryUnavailableError)
    let asked = 0
    const limited = fakeNode(201n, [], (rpc) => {
      if (rpc.method === 'eth_getLogs' && ++asked) throw new RpcFail(429, 'Too many requests, exceeded the rate limit')
    })
    await expect(readLogRange(limited.read, { fromBlock: 0n, toBlock: 1_000n, floor: 0n, maxBlocks: 1_000n })).rejects.toThrow('rate limit')
    expect(asked).toBe(1)
  })

  it('uses the chain\'s cap', async () => {
    expect(logBlocks(84532)).toBe(201n)
    expect(logBlocks(11155111)).toBe(1_000n)
    expect(logBlocks(1)).toBe(1_000n)
    const { read, requests } = fakeNode(201n, [])
    await readChainLogs(84532, read, { fromBlock: 0n, toBlock: 401n, floor: 0n })
    expect(requests).toEqual([[0n, 200n], [201n, 401n]])
  })
})

describe('error kinds', () => {
  it('knows the range errors of common RPCs', () => {
    for (const message of [
      'eth_getLogs is limited to a 200 range',
      'eth_getLogs is limited to a 10,000 range',
      'query returned more than 10000 results',
      'Log response size exceeded. You can make eth_getLogs requests with up to a 2K block range',
      'exceed maximum block range: 50000',
      'query exceeds max block range 100000',
      'block range is too wide',
      'Block range limit exceeded.',
      'ranges over 10000 blocks are not supported on freetier',
    ]) expect(isRangeError(new Error(message)), message).toBe(true)
    for (const message of ['429 Too Many Requests', 'rate limit exceeded', 'execution reverted', 'pruned history unavailable'])
      expect(isRangeError(new Error(message)), message).toBe(false)
  })

  it('knows the errors of RPCs without old state or logs', () => {
    for (const message of [
      'pruned history unavailable: requested 12300000, earliest available 12335392',
      'historical state 0b51b401e4dc0c194a31176b2af90a06cef4d424f09a00aee4cc3ce748d3446e is not available',
      'missing trie node c767b9d18d9a11364e7a7096f6a9b7168fe4f09ecd0fa6a408a282d1aaef7be2 (path ) state 0xc767 is not available, not found',
    ]) {
      expect(isHistoryUnavailable(new Error(message)), message).toBe(true)
      expect(isPrunedHistory(new Error(message)), message).toBe(true)
    }
    expect(isHistoryUnavailable(new RpcFail(4444, 'header not found'))).toBe(true)
    expect(isPrunedHistory(new RpcFail(4444, 'header not found'))).toBe(true)
    expect(isHistoryUnavailable(new Error('header not found'))).toBe(true)
    expect(isPrunedHistory(new Error('header not found'))).toBe(false)
    expect(isHistoryUnavailable(new Error('execution reverted'))).toBe(false)
    expect(isPrunedHistory(new Error('execution reverted'))).toBe(false)
  })
})

describe('finality', () => {
  const saved = structuredClone(FLAT_CHAIN_PARAMS)
  afterEach(() => { Object.assign(FLAT_CHAIN_PARAMS, structuredClone(saved)) })

  /** A node at `head` whose `safe` tag answers `safe`, or refuses it when undefined. */
  function node(head: bigint, safe?: bigint, hashes: Record<string, Hex> = {}) {
    const block = (n: bigint) => ({
      number: numberToHex(n), hash: hashes[String(n)] ?? word(n), parentHash: word(n - 1n), timestamp: '0x1', transactions: [],
      logsBloom: null, nonce: null, difficulty: '0x0', gasLimit: '0x0', gasUsed: '0x0', miner: TOKEN, extraData: '0x',
      size: '0x0', stateRoot: word(0), receiptsRoot: word(0), transactionsRoot: word(0), sha3Uncles: word(0), uncles: [],
    })
    return createPublicClient({
      cacheTime: 0,
      transport: custom({
        async request({ method, params }: Rpc) {
          if (method === 'eth_blockNumber') return numberToHex(head)
          if (method !== 'eth_getBlockByNumber') throw new Error('unexpected ' + method)
          const [tag] = params
          if (tag === 'safe' || tag === 'finalized') {
            if (safe === undefined) throw new RpcFail(-32602, 'unknown block tag')
            return block(safe)
          }
          return BigInt(tag) > head ? null : block(BigInt(tag))
        },
      }, { retryCount: 0 }),
    })
  }

  it('takes the chain\'s tag where the RPC answers it, else its depth', async () => {
    expect(await finalBlock(node(100_000n, 99_400n), 84532)).toBe(99_400n)
    expect(await finalBlock(node(100_000n), 84532)).toBe(97_000n)
    expect(await finalBlock(node(1_000n, 900n), 11155111)).toBe(900n)
    expect(await finalBlock(node(1_000n), 11155111)).toBe(936n)
    // a local chain: final when mined, unless a test asks for depth
    expect(await finalBlock(node(50n, 0n), 31337)).toBe(50n)
    FLAT_CHAIN_PARAMS[31337].confirmations = 3n
    expect(await finalBlock(node(50n, 0n), 31337)).toBe(47n)
    expect(await finalBlock(node(2n, 0n), 31337)).toBe(0n)
  })

  it('confirms a block only on the chain and under the final block', async () => {
    FLAT_CHAIN_PARAMS[31337].confirmations = 3n
    expect(await confirmation(node(10n), 31337, 7n, word(7n))).toMatchObject({ final: true, reorged: false })
    expect(await confirmation(node(9n), 31337, 7n, word(7n))).toMatchObject({ final: false, reorged: false })
    expect(await confirmation(node(10n, undefined, { 7: word(77n) }), 31337, 7n, word(7n))).toMatchObject({ final: false, reorged: true })
    expect(await confirmation(node(6n), 31337, 7n, word(7n))).toMatchObject({ final: false, reorged: true })
  })

  it('bounds history by the deployment block or the wallet\'s own record', () => {
    expect(historyFloor(31337)).toBe(0n)
    expect(historyFloor(31337, 42n)).toBe(42n)
    // A chain without a deployment block: only the wallet's own record bounds it.
    expect(() => historyFloor(8453)).toThrow('No deployment block')
    expect(historyFloor(8453, 7n)).toBe(7n)
    const recorded = FLAT_CHAIN_PARAMS[84532].deployBlock
    try {
      FLAT_CHAIN_PARAMS[84532].deployBlock = 100n
      expect(historyFloor(84532)).toBe(100n)
      expect(historyFloor(84532, 7n)).toBe(100n)
    } finally { FLAT_CHAIN_PARAMS[84532].deployBlock = recorded }
  })
})

describe('consumedNonce error messages', () => {
  const SAFE = '0x0000000000000000000000000000000000005afe' as const
  const localWith = (overrides: Record<string, unknown>) =>
    ({
      chain: 11155111,
      client: {
        readContract: async () => 0n,
        getBlock: async ({ blockNumber }: { blockNumber: bigint }) => ({ number: blockNumber, hash: word(blockNumber) }),
        getLogs: async () => [],
        ...overrides,
      },
    }) as never

  it('never claims an approval is still pending across its four failure paths', async () => {
    // 1) Pruned/missing history -> HistoryUnavailableError naming archive node
    const gone = localWith({
      readContract: async () => {
        throw new Error('missing trie node 0x1234 is not available')
      },
    })
    const err1 = await consumedNonce(gone, SAFE, 3n, 10n, 20n).catch((e: unknown) => e)
    expect(err1).toBeInstanceOf(HistoryUnavailableError)
    expect((err1 as Error).message).toContain('archive node')
    expect((err1 as Error).message).not.toMatch(/approval is still pending/i)

    // 2) Invalid range / original nonce mismatch
    const badRange = localWith({ readContract: async () => 4n })
    const err2 = await consumedNonce(badRange, SAFE, 3n, 10n, 20n).catch((e: unknown) => e)
    expect((err2 as Error).message).toContain('nonce 3')
    expect((err2 as Error).message).not.toMatch(/approval is still pending/i)

    // 3) Inconsistent Safe history between binary search and final verification of low
    let calls = 0
    const inconsistent = localWith({
      readContract: async ({ blockNumber }: { blockNumber: bigint }) => {
        calls++
        if (blockNumber === 10n) return calls === 1 ? 3n : 4n
        return 4n
      },
    })
    const err3 = await consumedNonce(inconsistent, SAFE, 3n, 10n, 11n).catch((e: unknown) => e)
    expect((err3 as Error).message).toContain('Inconsistent Safe history')
    expect((err3 as Error).message).not.toMatch(/approval is still pending/i)

    // 4) No unique direct execution in the block where the nonce changed
    const noDirect = localWith({
      readContract: async ({ blockNumber }: { blockNumber: bigint }) => (blockNumber <= 10n ? 3n : 4n),
      getLogs: async () => [],
    })
    const err4 = await consumedNonce(noDirect, SAFE, 3n, 10n, 11n).catch((e: unknown) => e)
    expect((err4 as Error).message).toContain('unique direct')
    expect((err4 as Error).message).not.toMatch(/approval is still pending/i)
  })
})
