import { keccak256, type Address, type Hex, type PublicClient } from 'viem'
import { DEPLOYMENTS, DEPLOYMENT_REVISION, type Deployment } from './deployments'
import { SAFE_4337, MODULE_REVISION } from './safe4337'
import { PROXY_CODE_HASHES } from './known'

type Observation = Hex | 'unread' | 'no-code'

/** One cache per scan, with block and chain fixed by the caller. Never retain provider errors. */
export function runtimeReader(client: PublicClient, blockNumber: bigint) {
  const cache = new Map<string, Promise<Observation>>()
  async function observe(address: Address): Promise<Observation> {
    try {
      const code = await client.getCode({ address, blockNumber })
      if (!code || code === '0x') return 'no-code'
      if (!/^0x([0-9a-f]{2})+$/i.test(code)) return 'unread'
      return keccak256(code)
    } catch {
      return 'unread'
    }
  }
  return (address: Address) => {
    const key = address.toLowerCase()
    const result = cache.get(key) ?? observe(address)
    cache.set(key, result)
    return result
  }
}

function evidence(address: Address, observed: Observation, pin: Deployment | undefined) {
  const missing = observed === 'unread' || observed === 'no-code'
  const status = missing ? observed : !pin ? 'unlisted' : observed === pin.hash ? 'matched' : 'mismatch'
  return {
    address, status,
    observedHash: missing ? null : observed,
    expectedHash: pin?.hash ?? null,
    name: status === 'matched' ? pin?.name : undefined,
    version: status === 'matched' ? pin?.version : undefined,
    source: pin ? { asset: pin.asset, variant: pin.variant, revision: pin.name === 'Safe4337Module' ? MODULE_REVISION : DEPLOYMENT_REVISION } : null,
  } as const
}

/** Proxy addresses are per account. A proxy runtime identifies the proxy family,
 * independently of the current implementation in slot zero. */
export async function inspectRuntimes(
  chainId: number, read: ReturnType<typeof runtimeReader>,
  address: Address, proxyHash: Hex, singleton: Address | null, handler: Address | null,
) {
  const version = PROXY_CODE_HASHES[proxyHash]
  const factory = DEPLOYMENTS.find(d => d.role === 'factory' && d.version === version && d.variant === 'canonical' && d.chains.includes(chainId))
  async function inspect(target: Address | null, role: 'singleton' | 'handler') {
    if (!target) return null
    const pin = [...DEPLOYMENTS, ...SAFE_4337].find(d => d.role === role && d.chains.includes(chainId) && d.address.toLowerCase() === target.toLowerCase())
    return evidence(target, await read(target), pin)
  }
  const [implementation, fallbackHandler] = await Promise.all([inspect(singleton, 'singleton'), inspect(handler, 'handler')])
  const binding = SAFE_4337.find(d => fallbackHandler?.status === 'matched' && fallbackHandler.address.toLowerCase() === d.address.toLowerCase())
  const entryPoint = binding ? {
    address: binding.entryPoint, expectedHash: binding.entryHash, observed: await read(binding.entryPoint),
  } : null
  return {
    entryPoint,
    revision: DEPLOYMENT_REVISION,
    proxy: {
      address, observedHash: proxyHash, status: factory ? 'matched' : 'unlisted',
      version: factory?.version, sourceFactory: factory?.address,
    },
    singleton: implementation,
    fallbackHandler,
  } as const
}

export type RuntimeInventory = Awaited<ReturnType<typeof inspectRuntimes>>
