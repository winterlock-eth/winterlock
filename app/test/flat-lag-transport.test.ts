import { afterEach, describe, expect, it, vi } from 'vitest'
import { InvalidInputRpcError, createPublicClient, createWalletClient, parseAbi, publicActions } from 'viem'
import { type Local, SHOWN_TRIES, SHOWN_WAIT_MS, lagging, patientHttp, whenShown } from '../src/lib/flat-owner'

// A stand-in endpoint: answers `error` for the first `behind` reads, then `result`.
function endpoint(behind: number, error = { code: -32001, message: 'Requested resource not found' }, result: unknown = '0x6001') {
  let calls = 0
  const fetch = vi.fn(async (_url: string, init?: RequestInit) => {
    const body = JSON.parse(String(init?.body))
    calls++
    const answer = calls <= behind
      ? { jsonrpc: '2.0', id: body.id, error }
      : { jsonrpc: '2.0', id: body.id, result }
    return new Response(JSON.stringify(answer), { status: 200, headers: { 'content-type': 'application/json' } })
  })
  vi.stubGlobal('fetch', fetch)
  return { fetch, calls: () => calls }
}

afterEach(() => {
  vi.unstubAllGlobals()
  vi.useRealTimers()
})

describe('reads that meet a lagging node are asked again', () => {
  it('asks again on -32001 until the node has the block', async () => {
    const e = endpoint(2)
    const client = createPublicClient({ transport: patientHttp('http://rpc.test', 0, 5, 1) })
    expect(await client.getCode({ address: '0x0000000000000000000000000000000000000001', blockNumber: 16n })).toBe('0x6001')
    expect(e.calls()).toBe(3)
  })

  it('asks again on -32000 naming a lagging block (Arbitrum Sepolia)', async () => {
    const e = endpoint(1, { code: -32000, message: 'unsupported block number' })
    const client = createPublicClient({ transport: patientHttp('http://rpc.test', 0, 5, 1) })
    expect(await client.getCode({ address: '0x0000000000000000000000000000000000000001', blockNumber: 16n })).toBe('0x6001')
    expect(e.calls()).toBe(2)
  })

  it('asks again on -32000 "header not found" (drpc, 1rpc, publicnode Arbitrum Sepolia)', async () => {
    const e = endpoint(2, { code: -32000, message: 'header not found' })
    const client = createPublicClient({ transport: patientHttp('http://rpc.test', 0, 5, 1) })
    expect(await client.getCode({ address: '0x0000000000000000000000000000000000000001', blockNumber: 16n })).toBe('0x6001')
    expect(e.calls()).toBe(3)
  })

  it('gives up after its tries, and never asks a write or non-read method again', async () => {
    const reads = endpoint(99)
    const client = createPublicClient({ transport: patientHttp('http://rpc.test', 0, 3, 1) })
    await expect(client.getCode({ address: '0x0000000000000000000000000000000000000001', blockNumber: 16n })).rejects.toThrow(/not found/i)
    expect(reads.calls()).toBe(3)

    const sends = endpoint(99)
    await expect(client.request({ method: 'eth_sendRawTransaction', params: ['0x00'] })).rejects.toThrow()
    expect(sends.calls()).toBe(1)

    const nonRead = endpoint(99)
    await expect(client.request({ method: 'eth_estimateGas', params: [{}] })).rejects.toThrow()
    expect(nonRead.calls()).toBe(1)
  })

  it('knows a lagging answer from another error', () => {
    expect(lagging({ code: -32001 })).toBe(true)
    expect(lagging({ code: -32001, details: 'header not found' })).toBe(true)
    expect(lagging({ code: -32000, details: 'header not found' })).toBe(true)
    expect(lagging({ code: -32000, details: 'unsupported block number' })).toBe(true)
    expect(lagging({ code: -32000, details: 'block not found' })).toBe(true)
    expect(lagging({ code: -32000, details: 'unknown block' })).toBe(true)
    expect(lagging({ code: -32000, details: 'future block' })).toBe(true)
    expect(lagging({ code: -32000, details: 'block is out of range' })).toBe(true)
    expect(lagging(new Error('outer', { cause: new InvalidInputRpcError(new Error('unsupported block number')) }))).toBe(true)
    expect(lagging(new Error('outer', { cause: new InvalidInputRpcError(new Error('header not found')) }))).toBe(true)

    expect(lagging({ code: -32000, details: 'missing trie node c767b9d1 (path ) state 0xc767 is not available, not found' })).toBe(false)
    expect(lagging({ code: -32001, details: 'missing trie node c767b9d1 (path )' })).toBe(false)
    expect(lagging({ code: -32000, details: 'historical state 0b51b401 is not available' })).toBe(false)
    expect(lagging({ code: -32001, details: 'historical state 0b51b401 is not available' })).toBe(false)
    expect(lagging({ code: 4444, details: 'pruned history unavailable' })).toBe(false)
    expect(lagging({ code: 4444, details: 'header not found' })).toBe(false)
    expect(lagging({ code: -32000, details: 'block range too large' })).toBe(false)
    expect(lagging({ code: -32000, details: 'exceeds block gas limit' })).toBe(false)
    expect(lagging({ code: -32000, details: 'execution reverted' })).toBe(false)
    expect(lagging(new Error('boom'))).toBe(false)
  })

  it('does not delay non-lag errors through patientHttp', async () => {
    const client = createPublicClient({ transport: patientHttp('http://rpc.test', 0, 5, 1) })
    const addr = '0x0000000000000000000000000000000000000001' as const

    const range = endpoint(99, { code: -32000, message: 'block range too large' })
    await expect(client.getLogs({ address: addr, fromBlock: 0n, toBlock: 1000n })).rejects.toThrow(/block range too large/i)
    expect(range.calls()).toBe(1)

    const trie = endpoint(99, { code: -32000, message: 'missing trie node c767b9d1 (path ) state 0xc767 is not available, not found' })
    await expect(client.getCode({ address: addr, blockNumber: 16n })).rejects.toThrow(/missing trie node/i)
    expect(trie.calls()).toBe(1)

    const hist = endpoint(99, { code: -32000, message: 'historical state 0b51b401 is not available' })
    await expect(client.getCode({ address: addr, blockNumber: 16n })).rejects.toThrow(/historical state/i)
    expect(hist.calls()).toBe(1)

    const pruned = endpoint(99, { code: 4444, message: 'pruned history unavailable' })
    await expect(client.getCode({ address: addr, blockNumber: 16n })).rejects.toThrow(/pruned history/i)
    expect(pruned.calls()).toBe(1)

    const gas = endpoint(99, { code: -32000, message: 'exceeds block gas limit' })
    await expect(client.call({ to: addr, blockNumber: 16n })).rejects.toThrow(/exceeds block gas limit/i)
    expect(gas.calls()).toBe(1)
  })

  it('does not nest transport retries inside whenShown', async () => {
    vi.useFakeTimers()
    const addr = '0x0000000000000000000000000000000000000001' as const
    const client = createWalletClient({ transport: patientHttp('http://rpc.test', 0), cacheTime: 0 }).extend(publicActions)

    const sep = endpoint(999, { code: -32001, message: 'Requested resource not found' })
    const sepLocal = { chain: 11155111, testnet: true, client } as unknown as Local
    const sepDone = expect(whenShown(sepLocal, () => client.getCode({ address: addr, blockNumber: 16n })))
      .rejects.toThrow('Sepolia’s endpoint doesn’t show the wallet’s contract yet. Try again in a moment.')
    await vi.advanceTimersByTimeAsync((SHOWN_TRIES - 1) * SHOWN_WAIT_MS)
    await sepDone
    expect(sep.calls()).toBe(SHOWN_TRIES)

    const arb = endpoint(999, { code: -32000, message: 'unsupported block number' })
    const arbLocal = { chain: 421614, testnet: true, client } as unknown as Local
    const arbDone = expect(whenShown(arbLocal, () => client.readContract({
      address: addr, abi: parseAbi(['function nonce() view returns (uint256)']), functionName: 'nonce', blockNumber: 16n,
    }))).rejects.toThrow('Arbitrum Sepolia’s endpoint doesn’t show the wallet’s contract yet. Try again in a moment.')
    await vi.advanceTimersByTimeAsync((SHOWN_TRIES - 1) * SHOWN_WAIT_MS)
    await arbDone
    expect(arb.calls()).toBe(SHOWN_TRIES)

    // After whenShown returns, standalone transport retries work as usual.
    const after = endpoint(2, { code: -32001, message: 'Requested resource not found' })
    const ok = client.getCode({ address: addr, blockNumber: 16n })
    await vi.advanceTimersByTimeAsync(2 * SHOWN_WAIT_MS)
    expect(await ok).toBe('0x6001')
    expect(after.calls()).toBe(3)
  })
})
