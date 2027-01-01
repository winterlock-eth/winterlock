import { concatHex, getAddress, getContractAddress, isAddressEqual, keccak256, parseAbi, sliceHex, zeroAddress, zeroHash, type Address, type Hex, type PublicClient } from 'viem'
import manifest from '../../../contracts/flat-owner.json' with { type: 'json' }
import type { runtimeReader } from './runtime'

export const FLAT_ABI = parseAbi([
  'struct Key { bytes32 profile; bytes32 material; address scope; uint64 start; uint8 height; uint8 rights; }',
  'struct Row { Key key; bytes32 stamp; uint64 era; uint64 epoch; }',
  'function rowAt(uint128) view returns (Row)',
  'function active(bytes32) view returns (bool)',
])
const device = 1n << 64n
// Wallet conventions only. Arbitrary slots exist, and writes can replace the genesis manager.
const defaults = [0n, device, device + 1n, device + 2n]
const implementation = manifest.contracts.FlatSafeOwner
const prefix = manifest.member.runtimePrefix

export function flatRows(extra: readonly bigint[] = []) {
  if (extra.length > 16 || extra.some(n => n < 0n || n >= (1n << 128n))) throw new RangeError('Invalid flat row hints')
  return [...new Set([...defaults, ...extra])]
}

export async function inspectFlat(
  ctx: { client: PublicClient; blockNumber: bigint; readRuntime: ReturnType<typeof runtimeReader>; flatRows: bigint[]; flatBudget: number },
  safe: Address, owner: Address, code: Hex,
) {
  if (code.length !== prefix.length + 64 || !code.startsWith(prefix)) return
  const material = `0x${code.slice(prefix.length)}` as Hex
  if (material === zeroHash) return
  const predicted = getContractAddress({
    opcode: 'CREATE2', from: getAddress(manifest.deployer), salt: manifest.member.salt as Hex,
    bytecode: concatHex([manifest.member.initCodePrefix as Hex, material]),
  })
  if (!isAddressEqual(predicted, owner)) return
  const target = getAddress(implementation.address)
  const limited = ctx.flatBudget <= 0
  if (!limited) ctx.flatBudget--
  const observed = await ctx.readRuntime(target)
  const matched = observed === implementation.runtimeKeccak256
  const call = { address: owner, abi: FLAT_ABI, blockNumber: ctx.blockNumber }
  const profiles = new Map<Hex, Promise<boolean>>()
  const rows = matched && !limited ? await Promise.all(ctx.flatRows.map(async index => {
    const row = index.toString()
    try {
      const { key, stamp } = await ctx.client.readContract({ ...call, functionName: 'rowAt', args: [index] })
      if (stamp === zeroHash || key.rights === 0) return { row, status: 'empty' } as const
      const entry = Object.entries(manifest.profiles).find(([, p]) => p.id === key.profile)
      const config = {
        row, stamp, scope: key.scope, rights: key.rights, profile: key.profile,
        start: key.start.toString(), height: key.height,
        inScope: key.scope === zeroAddress || isAddressEqual(key.scope, safe),
      }
      if (!entry) return { ...config, status: 'unsupported-profile' } as const
      const [scheme, pin] = entry
      const verifier = getAddress(pin.dependency)
      const active = profiles.get(key.profile) ?? ctx.client.readContract({ ...call, functionName: 'active', args: [key.profile] })
      profiles.set(key.profile, active)
      const [enabled, runtime] = await Promise.all([active, ctx.readRuntime(verifier)])
      if (runtime !== pin.dependencyRuntime) return { ...config, verifier, status: 'unverified-verifier' } as const
      if (!enabled) return { ...config, verifier, status: 'inactive' } as const
      // Flat stateless material is root || seed. The standard owner exposes seed || root.
      const credential = scheme === 'd6' ? key.material : concatHex([sliceHex(key.material, 16), sliceHex(key.material, 0, 16)])
      return { ...config, verifier, scheme, credentialHash: keccak256(credential), status: 'active' } as const
    } catch {
      return { row, status: 'unread' } as const
    }
  })) : []
  return {
    implementation: target, expectedHash: implementation.runtimeKeccak256, observed, matched,
    manifestStatus: manifest.status, limited, rows, complete: false as const,
  }
}

export type FlatEvidence = NonNullable<Awaited<ReturnType<typeof inspectFlat>>>
