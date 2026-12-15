// Public Safe state for read-only views. The owner is a public address.
import { type Address, getAddress } from 'viem'
import { type SafeState, ctxFor, safeState } from './chain'
import type { SafeAccount } from './db'
import { type Env, isOwnerOf } from './flows'
import { factoryProblem, isSoloSafe } from './solo'

export interface SafeView {
  state: SafeState
  isOwner: boolean
  problem: string | null
  /** the member's own Safe, not deployed on this chain yet: its first transfer creates it */
  toCreate?: boolean
  /** the Safe's ETH, in wei */
  balance: bigint
}

/** Where this browser stands with a Safe, read at one block. */
export async function safeView(env: Env, dev: SafeAccount, chainId: number, safe: Address): Promise<SafeView> {
  const ctx = await ctxFor(env.db, chainId)
  const block = await ctx.client.getBlockNumber({ cacheTime: 0 })
  const balance = await ctx.client.getBalance({ address: safe, blockNumber: block })
  const code = await ctx.client.getCode({ address: safe, blockNumber: block })
  if ((!code || code === '0x') && isSoloSafe(safe, getAddress(dev.owner))) {
    // its parameters are known: one owner, this member's, threshold 1
    const state = { nonce: 0, threshold: 1, owners: [getAddress(dev.owner)], version: '1.4.1' }
    return { state, isOwner: true, problem: await factoryProblem(ctx), toCreate: true, balance }
  }
  const state = await safeState(ctx, safe, block)
  const isOwner = isOwnerOf(state.owners, dev.owner)
  return { state, isOwner, problem: null, balance }
}
