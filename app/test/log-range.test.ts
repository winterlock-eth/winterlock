// The flat wallet's history reads within public RPC limits (lib/log-range.ts), against fake RPCs: a
// viem client over a custom transport that answers as public nodes do.

import { createPublicClient, custom, numberToHex, parseAbiItem, toHex } from 'viem'
import { describe, expect, it } from 'vitest'
import { logBlocks } from '../src/lib/flat-chain-params'
import {
  HistoryUnavailableError, LongReadError, MAX_HALVINGS, isHistoryUnavailable, isRangeError, readChainLogs, readLogRange,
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
      'header not found',
    ]) expect(isHistoryUnavailable(new Error(message)), message).toBe(true)
    expect(isHistoryUnavailable(new Error('execution reverted'))).toBe(false)
  })
})
