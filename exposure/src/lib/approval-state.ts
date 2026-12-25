import { getAddress, hashTypedData, isAddressEqual, parseAbi, type Address, type Hex, type PublicClient } from 'viem'
import { callbackOnly, contractSelector } from './approval'
import type { SafeReport } from './types'

export interface ActionQuery {
  /** The caller supplies the Safe transaction hash and labels the intended action. */
  transaction?: { action: 'payment' | 'configuration'; hash: Hex; sender?: Address }
  /** The external bytes32 digest supplied to ERC-1271, before the Safe wrapper. */
  messageDigest?: Hex
}

const ABI = parseAbi([
  'function approvedHashes(address owner, bytes32 hash) view returns (uint256)',
  'function signedMessages(bytes32 hash) view returns (uint256)',
])

export function messageHandler(r: SafeReport) {
  const h = r.runtimes.fallbackHandler
  if (!h) return 'absent'
  if (h.status !== 'matched') return 'unknown'
  if (callbackOnly(h)) return 'callback-only'
  // Safe4337Module requires Safe 1.4.1 or later.
  if (h.name === 'Safe4337Module' && (r.version === '1.4.1' || r.version === '1.5.0')) return 'module-compatibility'
  if (h.name === 'CompatibilityFallbackHandler' && h.version === r.version) return 'compatibility'
  return 'unknown'
}

export function safeMessageHash(chainId: number, safe: Address, digest: Hex) {
  return hashTypedData({
    domain: { chainId, verifyingContract: safe },
    types: { SafeMessage: [{ name: 'message', type: 'bytes' }] },
    primaryType: 'SafeMessage', message: { message: digest },
  })
}

/** Only current owners can supply a v=1 vote. Missing reads stay distinct from zero. */
async function votes(client: PublicClient, r: SafeReport, hash: Hex, sender?: Address) {
  const approved: Address[] = []
  const unread: Address[] = []
  const results = await Promise.all(r.owners.map(async ({ address }) => {
    try {
      return await client.readContract({
        address: r.address, abi: ABI, functionName: 'approvedHashes', args: [address, hash], blockNumber: r.block,
      })
    } catch { return null }
  }))
  for (const [i, value] of results.entries()) {
    if (value === null) unread.push(r.owners[i].address)
    else if (value !== 0n) approved.push(r.owners[i].address)
  }
  const senderOwner = sender && r.owners.find(o => isAddressEqual(o.address, sender))?.address
  const credited = new Set(approved)
  if (senderOwner) credited.add(senderOwner)
  return {
    hash, approved, unread, sender: sender ? getAddress(sender) : null, senderOwner: senderOwner ?? null,
    credited: [...credited], remaining: Math.max(0, r.threshold - credited.size),
  }
}

export async function readApprovalState(client: PublicClient, r: SafeReport, query: ActionQuery) {
  const { transaction, messageDigest } = query
  const supported = r.official.proxy && r.official.singleton && contractSelector(r.version)
  const tx = supported && transaction
    ? { action: transaction.action, ...await votes(client, r, transaction.hash, transaction.sender) } : null
  const handler = messageHandler(r)
  if (!supported || !messageDigest || (handler !== 'compatibility' && handler !== 'module-compatibility')) return { transaction: tx, message: null }
  const hash = safeMessageHash(r.chainId, r.address, messageDigest)
  // Both pinned modules inherit the older handler and call the three-argument
  // overload. Only the standalone 1.5.0 handler explicitly passes address(0).
  const executor = r.version === '1.5.0' && handler === 'compatibility' ? undefined : r.fallbackHandler!
  const [approvals, signed] = await Promise.all([
    votes(client, r, hash, executor),
    client.readContract({ address: r.address, abi: ABI, functionName: 'signedMessages', args: [hash], blockNumber: r.block })
      .then(value => value !== 0n, () => null),
  ])
  return { transaction: tx, message: { digest: messageDigest, signed, ...approvals } }
}

export type ApprovalState = Awaited<ReturnType<typeof readApprovalState>>
