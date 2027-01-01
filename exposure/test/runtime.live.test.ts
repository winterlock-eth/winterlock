// Run only the read-only, on-chain deployment checks. No Safe service or wallet.
import { concat, createPublicClient, encodeAbiParameters, http, keccak256, parseAbi } from 'viem'
import { describe, expect, it } from 'vitest'
import { chainById } from '../src/lib/chains'
import { DEPLOYMENTS } from '../src/lib/deployments'
import { SAFE_4337 } from '../src/lib/safe4337'
import { PROXY_CODE_HASHES } from '../src/lib/known'

describe.skipIf(process.env.EXPOSURE_LIVE !== '1')('pilot deployment pins', () => {
  for (const id of [1, 100]) {
    it(`reproduces the recorded runtime checks on chain ${id}`, async () => {
      const rpc = process.env[`EXPOSURE_RPC_${id}`] || chainById(id)!.rpc
      const client = createPublicClient({ ccipRead: false, transport: http(rpc, { retryCount: 1 }) })
      expect(await client.getChainId()).toBe(id)
      const archived = process.env.EXPOSURE_REPLAY === '1'
      const block = await client.getBlock(archived ? { blockNumber: id === 1 ? 26665163n : 49871379n } : { blockTag: 'finalized' })
      const blockNumber = block.number
      const recorded = id === 1
        ? '0xccde33f8e0b775d518c9aa6b00ac588fad51fbe010905aad31a548c14f9603b7'
        : '0x54547ceed49957c17b54b76db54815106b3eca32f97ba3875b36c9f5078c8bc1'
      if (archived) expect(block.hash).toBe(recorded)
      console.log('Checking chain', id, 'at block', blockNumber, block.hash)
      for (const version of ['1.4.1', '1.5.0']) {
        const pins = DEPLOYMENTS.filter(d => d.chains.includes(id) && d.version === version)
        expect(pins.length).toBe(version === '1.4.1' ? 4 : 6)
        for (const pin of pins) {
          const code = await client.getCode({ address: pin.address, blockNumber })
          expect(code && keccak256(code), pin.asset).toBe(pin.hash)
          if (pin.role !== 'factory') continue
          const creation = await client.readContract({
            address: pin.address, blockNumber,
            abi: parseAbi(['function proxyCreationCode() view returns (bytes)']),
            functionName: 'proxyCreationCode',
          })
          const singleton = pins.find(d => d.name === 'Safe')!.address
          const data = concat([creation, encodeAbiParameters([{ type: 'address' }], [singleton])])
          const runtime = await client.call({ data, blockNumber })
          expect(runtime.data && PROXY_CODE_HASHES[keccak256(runtime.data)]).toBe(version)
        }
      }
      for (const pin of SAFE_4337) {
        const code = await client.getCode({ address: pin.address, blockNumber })
        expect(code && keccak256(code)).toBe(pin.hash)
        const entry = await client.readContract({
          address: pin.address, blockNumber, functionName: 'SUPPORTED_ENTRYPOINT',
          abi: parseAbi(['function SUPPORTED_ENTRYPOINT() view returns (address)']),
        })
        expect(entry).toBe(pin.entryPoint)
        const epCode = await client.getCode({ address: entry, blockNumber })
        expect(epCode && keccak256(epCode)).toBe(pin.entryHash)
      }
      expect((await client.getBlock({ blockNumber })).hash).toBe(block.hash)
    })
  }
})
