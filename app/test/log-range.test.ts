// The flat wallet's history reads within public RPC limits (lib/log-range.ts) and its finality rule
// (lib/flat-receipt.ts, finalBlock and confirmation), against fake RPCs: a viem client over a custom
// transport that answers as public nodes do.

import { type Hex, createPublicClient, custom, numberToHex, parseAbiItem, toHex, encodeAbiParameters, encodeEventTopics } from 'viem'
import { afterEach, beforeEach, describe, expect, it } from 'vitest'
import { FLAT_CHAIN_PARAMS, historyFloor, logBlocks } from '../src/lib/flat-chain-params'
import { SAFE_ABI } from '../src/lib/safe'
import {
  EVENTS_NOT_READ, EVENT_WINDOWS, SearchGoesOnError, confirmation, consumedNonce, executionInLogs, executionOf, executionsIn, finalBlock, forgetSearches, searchEvents, usedNonce,
} from '../src/lib/flat-receipt'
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

    // 4) No unique execution in the block where the nonce changed
    const noDirect = localWith({
      readContract: async ({ blockNumber }: { blockNumber: bigint }) => (blockNumber <= 10n ? 3n : 4n),
      getLogs: async () => [],
    })
    const err4 = await consumedNonce(noDirect, SAFE, 3n, 10n, 11n).catch((e: unknown) => e)
    expect((err4 as Error).message).toContain('No unique execution')
    expect((err4 as Error).message).not.toMatch(/approval is still pending/i)
  })
})

describe('executionInLogs: the search by the Safe’s own event', () => {
  const SAFE = '0x0000000000000000000000000000000000005afe' as const
  const HASH = word(7n)
  const asked: [bigint, bigint][] = []
  type Range = { fromBlock: bigint; toBlock: bigint }
  const localWith = (chain: number, getLogs: (range: Range) => Promise<unknown[]>, more: Record<string, unknown> = {}) =>
    ({ chain, client: { getLogs: async (args: Range) => { asked.push([args.fromBlock, args.toBlock]); return getLogs(args) }, ...more } }) as never
  beforeEach(() => {
    asked.length = 0
    forgetSearches()
  })
  /** the Safe's event for `hash` in the chain transaction `transaction`, as a log and in its receipt */
  const event = (hash: Hex, transaction: Hex, logIndex = 0) => ({
    address: SAFE, transactionHash: transaction, logIndex, eventName: 'ExecutionSuccess', args: { txHash: hash, payment: 0n },
    topics: ['0x442e715f626346e8c54381002da614f62bee8d27386535b2521ec8540898556e', hash], data: `0x${'00'.repeat(32)}`,
  })
  const receiptOf = (transaction: Hex, logs: unknown[]) => ({ status: 'success', transactionHash: transaction, blockNumber: 5n, blockHash: word(55n), logs })

  it('reads the newest blocks first, in windows of the chain’s cap, and never at or under the block named', async () => {
    // Arbitrum Sepolia: 10,000 blocks a request (flat-chain-params.ts)
    expect(await executionInLogs(localWith(421614, async () => []), SAFE, [HASH], 100_000n, 125_000n)).toBeUndefined()
    expect(asked).toEqual([[115_001n, 125_000n], [105_001n, 115_000n], [100_001n, 105_000n]])
    asked.length = 0
    expect(await executionInLogs(localWith(421614, async () => []), SAFE, [HASH], 20n, 20n)).toBeUndefined()
    expect(asked).toEqual([])
    // a short stretch is read whole again each time: a node may have answered without its logs
    asked.length = 0
    expect(await executionInLogs(localWith(421614, async () => []), SAFE, [HASH], 100_000n, 125_010n)).toBeUndefined()
    expect(asked).toEqual([[115_011n, 125_010n], [105_011n, 115_010n], [100_001n, 105_010n]])
  })

  it('reads half its windows from the top and half from the block after the one named, and the next search goes on upwards from there', async () => {
    const local = localWith(421614, async () => [])
    expect(await executionInLogs(local, SAFE, [HASH], 0n, 10_000_000n)).toBeUndefined()
    expect(asked).toHaveLength(EVENT_WINDOWS)
    expect([asked[0], asked[11]]).toEqual([[9_990_001n, 10_000_000n], [9_880_001n, 9_890_000n]])
    expect([asked[12], asked[23]]).toEqual([[1n, 10_000n], [110_001n, 120_000n]])
    // The next one, 500 blocks later: the newest blocks again, then on from block 120,001.
    asked.length = 0
    expect(await executionInLogs(local, SAFE, [HASH], 0n, 10_000_500n)).toBeUndefined()
    expect(asked).toHaveLength(EVENT_WINDOWS)
    expect([asked[0], asked[11]]).toEqual([[9_990_501n, 10_000_500n], [9_880_501n, 9_890_500n]])
    expect([asked[12], asked[23]]).toEqual([[120_001n, 130_000n], [230_001n, 240_000n]])
    // another transaction, or another block named: its own search from the start
    asked.length = 0
    expect(await executionInLogs(local, SAFE, [word(8n)], 0n, 10_000_500n)).toBeUndefined()
    expect(asked[12]).toEqual([1n, 10_000n])
    asked.length = 0
    expect(await executionInLogs(local, SAFE, [HASH], 5n, 10_000_500n)).toBeUndefined()
    expect(asked[12]).toEqual([6n, 10_005n])
  })

  it('reaches the whole stretch with repeated searches, and keeps only final blocks as read', async () => {
    const local = localWith(421614, async () => [])
    // 300,000 blocks: the top half takes 120,000 and the bottom 120,000, then the 60,000 between
    expect(await executionInLogs(local, SAFE, [HASH], 0n, 300_000n)).toBeUndefined()
    expect(asked).toHaveLength(EVENT_WINDOWS)
    asked.length = 0
    expect(await executionInLogs(local, SAFE, [HASH], 0n, 300_000n)).toBeUndefined()
    expect(asked.slice(12)).toEqual([[120_001n, 130_000n], [130_001n, 140_000n], [140_001n, 150_000n], [150_001n, 160_000n], [160_001n, 170_000n], [170_001n, 180_000n]])
    // all of it is read: only the newest half again
    asked.length = 0
    expect(await executionInLogs(local, SAFE, [HASH], 0n, 300_000n)).toBeUndefined()
    expect(asked).toHaveLength(EVENT_WINDOWS / 2)
    // Blocks that can still change are not kept as read. Base Sepolia: 201 blocks a request, final
    // 3,000 blocks deep. A stretch of 2,814: the newest half reads 2,412, the rest the 402 under them.
    const base = localWith(84532, async () => [])
    for (let n = 0; n < 2; n++) {
      asked.length = 0
      expect(await executionInLogs(base, SAFE, [word(12n)], 0n, 2_814n)).toBeUndefined()
      expect(asked.slice(12)).toEqual([[1n, 201n], [202n, 402n]])
    }
    // 588 blocks later the first 402 are final: read once more, and then no more
    asked.length = 0
    expect(await executionInLogs(base, SAFE, [word(12n)], 0n, 3_402n)).toBeUndefined()
    expect(asked.slice(12)).toEqual([[1n, 201n], [202n, 402n], [403n, 603n], [604n, 804n], [805n, 990n]])
    asked.length = 0
    expect(await executionInLogs(base, SAFE, [word(12n)], 0n, 3_402n)).toBeUndefined()
    expect(asked.slice(12)).toEqual([[403n, 603n], [604n, 804n], [805n, 990n]])
  })

  it('finds the transaction in a block right after the one named, however far back that is', async () => {
    const transaction = word(9n)
    const logs = [event(HASH, transaction)]
    const local = localWith(421614, async ({ fromBlock, toBlock }) => (fromBlock <= 5n && toBlock >= 5n ? logs : []), {
      getTransactionReceipt: async () => receiptOf(transaction, logs),
    })
    const run = await executionInLogs(local, SAFE, [HASH], 0n, 10_000_000n)
    expect(run).toMatchObject({ safeHash: HASH, success: true })
    // the newest half, then the first window after the block named
    expect(asked).toHaveLength(13)
    expect(asked.at(-1)).toEqual([1n, 10_000n])
    // found: nothing is kept of the search
    asked.length = 0
    await executionInLogs(local, SAFE, [HASH], 0n, 10_000_000n)
    expect(asked.at(-1)).toEqual([1n, 10_000n])
  })

  it('takes neither of two transactions that both ran one of the hashes', async () => {
    const [one, two, other] = [word(9n), word(10n), word(8n)]
    const receipts: Record<string, unknown> = { [one]: receiptOf(one, [event(HASH, one)]), [two]: receiptOf(two, [event(other, two)]) }
    const local = localWith(421614, async () => [event(HASH, one), event(other, two)], {
      getTransactionReceipt: async ({ hash }: { hash: Hex }) => receipts[hash],
    })
    expect(await executionInLogs(local, SAFE, [HASH, other], 0n, 5_000n)).toBeUndefined()
    expect(asked).toEqual([[1n, 5_000n]])
    // one of them alone is taken
    expect(await executionInLogs(local, SAFE, [HASH], 0n, 5_000n)).toMatchObject({ safeHash: HASH })
  })

  it('reads a window in smaller requests where the RPC takes fewer blocks, and stops where it gives no logs', async () => {
    // a cap of a quarter of the table's: halved twice inside the window, then the window's four parts
    const capped = localWith(421614, async ({ fromBlock, toBlock }) => {
      if (toBlock - fromBlock + 1n > 2_500n) throw new Error('block range is too large')
      return []
    })
    expect(await executionInLogs(capped, SAFE, [HASH], 0n, 10_000n)).toBeUndefined()
    expect(asked).toEqual([[1n, 10_000n], [1n, 5_000n], [1n, 2_500n], [2_501n, 5_000n], [5_001n, 7_500n], [7_501n, 10_000n]])
    // no logs at all: one request, and nothing counts as read
    const none = localWith(421614, async () => { throw new Error('history is unavailable') })
    for (let n = 0; n < 2; n++) {
      asked.length = 0
      expect(await executionInLogs(none, SAFE, [word(11n)], 0n, 50_000n)).toBeUndefined()
      expect(asked).toEqual([[40_001n, 50_000n]])
    }
    // nor where a node answers without its logs: once they are there, every block is read
    asked.length = 0
    expect(await executionInLogs(localWith(421614, async () => []), SAFE, [word(11n)], 0n, 50_000n)).toBeUndefined()
    expect(asked).toEqual([[40_001n, 50_000n], [30_001n, 40_000n], [20_001n, 30_000n], [10_001n, 20_000n], [1n, 10_000n]])
  })

  it('says how far the searches have read, for each RPC on its own', async () => {
    const local = localWith(421614, async () => [])
    // 300,000 blocks: the newest 120,000 and the oldest 120,000, then the 60,000 between
    expect(await searchEvents(local, SAFE, [HASH], 0n, 300_000n)).toEqual({ read: 240_000n, all: 300_000n })
    expect(await searchEvents(local, SAFE, [HASH], 0n, 300_000n)).toEqual({ read: 300_000n, all: 300_000n })
    // what one RPC answered doesn't count as read for another
    const other = localWith(421614, async () => [], { transport: { url: 'https://other.example' } })
    expect(await searchEvents(other, SAFE, [HASH], 0n, 300_000n)).toEqual({ read: 240_000n, all: 300_000n })
    // an RPC that gives no logs: why, and nothing read
    const failure = new Error('rate limit exceeded')
    expect(await searchEvents(localWith(421614, async () => { throw failure }), SAFE, [word(13n)], 0n, 300_000n)).toEqual({ read: 0n, all: 300_000n, failed: failure })
    // nothing to read
    expect(await searchEvents(local, SAFE, [HASH], 20n, 20n)).toEqual({ read: 0n, all: 0n })
  })

  it('usedNonce: where the RPC keeps no past state, the search goes on with the next check, and an RPC that gave no answer says so', async () => {
    const noState = { readContract: async () => { throw new Error('missing trie node') } }
    const local = localWith(421614, async () => [], noState)
    // not every block is read yet: not the history's sentence, which would send the person to another RPC
    const first = await usedNonce(local, SAFE, 3n, [HASH], 0n, 300_000n).catch((e: unknown) => e)
    expect(first).toBeInstanceOf(SearchGoesOnError)
    expect((first as Error).message).toBe('The wallet is still looking for the transaction that used nonce 3: it has read 240,000 of the 300,000 blocks since this was signed. Each check reads further.')
    // all of it is read and none of them ran: only the Safe's past state says which transaction it was
    const second = await usedNonce(local, SAFE, 3n, [HASH], 0n, 300_000n).catch((e: unknown) => e)
    expect(second).toBeInstanceOf(HistoryUnavailableError)
    expect((second as Error).message).toContain('an archive node')
    // the RPC limits its requests: said as that
    const limited = localWith(421614, async () => { throw new Error('rate limit exceeded') }, noState)
    const third = await usedNonce(limited, SAFE, 3n, [word(14n)], 0n, 300_000n).catch((e: unknown) => e)
    expect((third as Error).message).toBe(EVENTS_NOT_READ(3n))
    expect((third as Error).message).toBe('The network’s RPC didn’t answer the search for the transaction that used nonce 3. Check again in a minute.')
    expect(third).not.toBeInstanceOf(HistoryUnavailableError)
    // an RPC that keeps neither logs nor state that old: the history's sentence
    const pruned = localWith(421614, async () => { throw new Error('history is unavailable') }, noState)
    expect(await usedNonce(pruned, SAFE, 3n, [word(15n)], 0n, 300_000n).catch((e: unknown) => e)).toBeInstanceOf(HistoryUnavailableError)
    // any other failure of the state's read stays as it is
    const broken = localWith(421614, async () => [], { readContract: async () => { throw new Error('execution reverted') } })
    expect(((await usedNonce(broken, SAFE, 3n, [word(16n)], 0n, 300_000n).catch((e: unknown) => e)) as Error).message).toBe('execution reverted')
  })

  it('takes no event of another Safe transaction for this one', async () => {
    const other = [{ transactionHash: word(9n), args: { txHash: word(8n), payment: 0n } }]
    // an event for another hash never has its transaction read (the stand-in has no getTransactionReceipt)
    expect(await executionInLogs(localWith(421614, async () => other), SAFE, [HASH], 0n, 5_000n)).toBeUndefined()
    expect(asked).toEqual([[1n, 5_000n]])
  })
})

describe('consumedNonce: the Safe’s events in the block where the nonce was used', () => {
  const SAFE = '0x0000000000000000000000000000000000005afe' as const
  const OTHER = '0x0000000000000000000000000000000000000bad' as const
  const ran = (address: string, name: 'ExecutionSuccess' | 'ExecutionFailure', safeHash: bigint, payment: bigint, logIndex: number, transaction: bigint) => ({
    address, blockHash: word(11n), blockNumber: 11n, logIndex, transactionIndex: Number(transaction), transactionHash: word(transaction), removed: false,
    topics: encodeEventTopics({ abi: SAFE_ABI, eventName: name, args: { txHash: word(safeHash) } }),
    data: encodeAbiParameters([{ type: 'uint256' }], [payment]),
  })
  /** Block 11 began with nonce 3 and ended with 3 + `used`; `logs` are the block's. */
  const localWith = (used: bigint, logs: ReturnType<typeof ran>[]) => ({
    chain: 11155111,
    client: {
      readContract: async ({ blockNumber }: { blockNumber: bigint }) => (blockNumber <= 10n ? 3n : 3n + used),
      getBlock: async ({ blockNumber }: { blockNumber: bigint }) => ({ number: blockNumber, hash: word(blockNumber) }),
      getLogs: async () => logs,
      getTransactionReceipt: async ({ hash }: { hash: string }) => ({
        status: 'success', transactionHash: hash, blockHash: word(11n), blockNumber: 11n, logs: logs.filter(l => l.transactionHash === hash),
      }),
    },
  }) as never

  it('takes the event at the nonce’s place, whoever called the Safe: two Safe transactions in one block, and other contracts’ logs between', async () => {
    const logs = [
      ran(OTHER, 'ExecutionSuccess', 90n, 0n, 0, 100n),
      ran(SAFE, 'ExecutionFailure', 70n, 5n, 1, 100n),
      ran(SAFE, 'ExecutionSuccess', 71n, 6n, 4, 101n),
    ]
    expect(await consumedNonce(localWith(2n, logs), SAFE, 3n, 10n, 11n)).toMatchObject({ safeHash: word(70n), success: false, refund: 5n, logIndex: 1, receipt: { transactionHash: word(100n) } })
    expect(await consumedNonce(localWith(2n, logs), SAFE, 4n, 10n, 11n)).toMatchObject({ safeHash: word(71n), success: true, refund: 6n, logIndex: 4, receipt: { transactionHash: word(101n) } })
  })

  it('tells two Safe transactions that ran in one chain transaction apart, by their place', async () => {
    // one batch ran both: a payment that failed inside the Safe at nonce 3, then one that paid at nonce 4
    const logs = [ran(SAFE, 'ExecutionFailure', 70n, 5n, 1, 100n), ran(OTHER, 'ExecutionSuccess', 90n, 0n, 2, 100n), ran(SAFE, 'ExecutionSuccess', 71n, 6n, 3, 100n)]
    const local = localWith(2n, logs)
    expect(await consumedNonce(local, SAFE, 3n, 10n, 11n)).toMatchObject({ safeHash: word(70n), success: false, refund: 5n, logIndex: 1, receipt: { transactionHash: word(100n) } })
    expect(await consumedNonce(local, SAFE, 4n, 10n, 11n)).toMatchObject({ safeHash: word(71n), success: true, refund: 6n, logIndex: 3, receipt: { transactionHash: word(100n) } })
    // and by their hash, in that transaction: each its own event, and none for another hash
    expect(await executionsIn(local, SAFE, word(100n))).toMatchObject([{ safeHash: word(70n), success: false }, { safeHash: word(71n), success: true }])
    expect(await executionOf(local, SAFE, word(71n), word(100n))).toMatchObject({ success: true, refund: 6n, logIndex: 3 })
    expect(await executionOf(local, SAFE, word(70n), word(100n))).toMatchObject({ success: false, refund: 5n, logIndex: 1 })
    expect(await executionOf(local, SAFE, word(90n), word(100n))).toBeUndefined()
  })

  it('names none where the events don’t count up with the nonce', async () => {
    const logs = [ran(SAFE, 'ExecutionSuccess', 70n, 0n, 1, 100n), ran(SAFE, 'ExecutionSuccess', 71n, 0n, 2, 100n)]
    // two events, one nonce used: which one is this nonce’s isn’t said
    await expect(consumedNonce(localWith(1n, logs), SAFE, 3n, 10n, 11n)).rejects.toThrow('No unique execution at Safe nonce 3')
    // one event, two nonces used
    await expect(consumedNonce(localWith(2n, logs.slice(0, 1)), SAFE, 4n, 10n, 11n)).rejects.toThrow('No unique execution at Safe nonce 4')
  })
})
