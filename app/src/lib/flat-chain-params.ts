// What the flat wallet needs to know of each chain to read its history (#273): how wide one
// eth_getLogs request may be, the block below which no flat contract exists, and when an outcome
// is final. One table, so the testnet rollout fills it in one place: the deployment blocks come
// from contracts/flat-testnets.json.

import testnets from '../../../contracts/flat-testnets.json'

export type FinalityTag = 'safe' | 'finalized'

export interface FlatChainParams {
  /** The most blocks one eth_getLogs request spans, both ends counted. Unknown: UNKNOWN_LOG_BLOCKS. */
  logBlocks?: bigint
  /** The block where the shared flat contracts (contracts/flat-owner.json) were deployed on this
   * chain: no owner, member or wallet Safe of this wallet can be older. Unknown: a read that needs
   * it refuses (historyFloor). */
  deployBlock?: bigint
  /** An outcome counts as final once its block is at or under this tag's block, where the RPC
   * answers the tag. */
  finality?: FinalityTag
  /** Otherwise (no tag, or the RPC refuses it): how many blocks must follow an outcome's block. */
  confirmations: bigint
}

/** A chain's log cap when nothing better is known. Public RPCs cap eth_getLogs at 1,000 to 10,000
 * blocks, some lower. A range error halves it (log-range.ts). */
export const UNKNOWN_LOG_BLOCKS = 1_000n

/** The first block of the shared contracts' deployment on a test network, from the record in
 * contracts/flat-testnets.json. A contract that was there before (no block) is left out: this
 * wallet's owner, member and Safe all come after the deployment, which placed the rest. */
export function recordedDeployBlock(chain: number): bigint {
  const record = (testnets.chains as Record<string, { status: string, contracts: Record<string, { block: number | string }> }>)[String(chain)]
  const blocks = record?.status === 'deployed'
    ? Object.values(record.contracts).flatMap(c => (typeof c.block === 'number' ? [BigInt(c.block)] : []))
    : []
  if (!blocks.length) throw new Error(`No recorded deployment on chain ${chain}.`)
  return blocks.reduce((a, b) => (a < b ? a : b))
}

/** Exported mutable, so that tests can change a local chain's values. */
export const FLAT_CHAIN_PARAMS: Record<number, FlatChainParams> = {
  // The local Anvil chains: any range, contracts from block 0, and the wallet's own node, which
  // nobody else mines on. An outcome is final when it is mined, as before.
  31337: { logBlocks: 100_000n, deployBlock: 0n, confirmations: 0n },
  31338: { logBlocks: 100_000n, deployBlock: 0n, confirmations: 0n },
  // Sepolia. `safe` is the justified checkpoint, about 50 blocks (10 minutes) behind the head
  // (measured 2026-12-15). 64 blocks are two epochs, the usual distance to finality.
  11155111: { logBlocks: UNKNOWN_LOG_BLOCKS, deployBlock: recordedDeployBlock(11155111), finality: 'safe', confirmations: 64n },
  // Arbitrum Sepolia. `safe` follows the batches posted to L1; it was about 11 minutes behind the
  // head (measured). Blocks came about every 0.35 s: 2,000 are about 12 minutes.
  // The official RPC answered a range of 50,001 blocks; a smaller cap halves this.
  421614: { logBlocks: 10_000n, deployBlock: recordedDeployBlock(421614), finality: 'safe', confirmations: 2_000n },
  // Base Sepolia. Its official RPC refuses ranges of more than 201 blocks ("limited to a 200
  // range"). `safe` is the head derived from batches on L1, about 2 minutes behind (measured).
  // Blocks came every 0.2 s: 3,000 are 10 minutes.
  84532: { logBlocks: 201n, deployBlock: recordedDeployBlock(84532), finality: 'safe', confirmations: 3_000n },
}

/** A chain missing from the table: the smallest common log cap and L1 finality. */
const UNKNOWN: FlatChainParams = { finality: 'finalized', confirmations: 64n }

export function flatChainParams(chain: number): FlatChainParams {
  return FLAT_CHAIN_PARAMS[chain] ?? UNKNOWN
}

export function logBlocks(chain: number): bigint {
  const cap = flatChainParams(chain).logBlocks ?? UNKNOWN_LOG_BLOCKS
  if (cap < 1n) throw new Error(`Invalid log cap for chain ${chain}.`)
  return cap
}

/** The first block that can hold this wallet's contracts on `chain`: the later of the shared
 * contracts' deployment and `recorded`, a block the wallet recorded before its own contracts
 * existed (flat-owner.ts, Keys.since). Refuses where neither is known. */
export function historyFloor(chain: number, recorded?: bigint): bigint {
  const deployed = flatChainParams(chain).deployBlock
  if (deployed === undefined && recorded === undefined)
    throw new Error(`No deployment block is configured for chain ${chain}, so the wallet cannot bound its history reads there.`)
  return [deployed ?? 0n, recorded ?? 0n].reduce((a, b) => (a > b ? a : b))
}
