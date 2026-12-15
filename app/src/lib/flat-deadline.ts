// Every flat management statement names its deadline: the last block timestamp
// at which it may land (FlatOwner._current). A statement the wallet signs and
// sends at once gets one window after the latest block.

/** Seconds a statement stays valid after the latest block. */
export const FLAT_DEADLINE_WINDOW = 3600n

type Blocks = { getBlock(args: { blockNumber?: bigint }): Promise<{ timestamp: bigint }> }

/** The timestamp of the latest block, or of `blockNumber`. */
export async function blockTime(client: Blocks, blockNumber?: bigint) {
  return (await client.getBlock(blockNumber === undefined ? {} : { blockNumber })).timestamp
}

/** The deadline for a statement signed now and sent right away. */
export async function flatDeadline(client: Blocks, blockNumber?: bigint) {
  return await blockTime(client, blockNumber) + FLAT_DEADLINE_WINDOW
}

/** A deadline received as a decimal string: a nonzero uint64. */
export function parseDeadline(value: unknown) {
  if (typeof value !== 'string' || !/^[1-9][0-9]{0,19}$/.test(value) || BigInt(value) >= 1n << 64n)
    throw new Error('Invalid deadline.')
  return BigInt(value)
}
