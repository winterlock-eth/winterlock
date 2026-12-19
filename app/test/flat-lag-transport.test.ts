import { describe, expect, it, vi } from 'vitest'
import { createPublicClient } from 'viem'
import { lagging, patientHttp } from '../src/lib/flat-owner'

// A stand-in endpoint: answers -32001 for the first `behind` reads at a block, then the code.
function endpoint(behind: number, error = { code: -32001, message: 'Requested resource not found' }) {
  let calls = 0
  const fetch = vi.fn(async (_url: string, init?: RequestInit) => {
    const body = JSON.parse(String(init?.body))
    calls++
    const answer = body.method === 'eth_sendRawTransaction' || calls <= behind
      ? { jsonrpc: '2.0', id: body.id, error }
      : { jsonrpc: '2.0', id: body.id, result: '0x6001' }
    return new Response(JSON.stringify(answer), { status: 200, headers: { 'content-type': 'application/json' } })
  })
  vi.stubGlobal('fetch', fetch)
  return { fetch, calls: () => calls }
}

describe('reads that meet a lagging node are asked again', () => {
  it('asks again on -32001 until the node has the block', async () => {
    const e = endpoint(2)
    const client = createPublicClient({ transport: patientHttp('http://rpc.test', 0, 5, 1) })
    expect(await client.getCode({ address: '0x0000000000000000000000000000000000000001', blockNumber: 16n })).toBe('0x6001')
    expect(e.calls()).toBe(3)
    vi.unstubAllGlobals()
  })

  it('asks again on -32000 naming the block (Arbitrum Sepolia)', async () => {
    const e = endpoint(1, { code: -32000, message: 'unsupported block number' })
    const client = createPublicClient({ transport: patientHttp('http://rpc.test', 0, 5, 1) })
    expect(await client.getCode({ address: '0x0000000000000000000000000000000000000001', blockNumber: 16n })).toBe('0x6001')
    expect(e.calls()).toBe(2)
    vi.unstubAllGlobals()
  })

  it('gives up after its tries, and never asks a send again', async () => {
    endpoint(99)
    const client = createPublicClient({ transport: patientHttp('http://rpc.test', 0, 3, 1) })
    await expect(client.getCode({ address: '0x0000000000000000000000000000000000000001', blockNumber: 16n })).rejects.toThrow(/not found/i)
    const sends = endpoint(0)
    await expect(client.request({ method: 'eth_sendRawTransaction', params: ['0x00'] })).rejects.toThrow()
    expect(sends.calls()).toBe(1)
    vi.unstubAllGlobals()
  })

  it('knows a lagging answer from another error', () => {
    expect(lagging({ code: -32001 })).toBe(true)
    expect(lagging({ code: -32000, details: 'header not found' })).toBe(true)
    expect(lagging({ code: -32000, details: 'execution reverted' })).toBe(false)
    expect(lagging(new Error('boom'))).toBe(false)
  })
})
