import { getAddress, type Address } from 'viem'
import { readAdminTree, readOwner } from './admin-chain'
import type { Ctx } from './chain'
import { type AdminDeviceRecord, type Hex, type TreeRecord, txDeviceOf } from './db'
import type { Env } from './flows'
import { Refused } from './keylog'

export const reserved = 'The last one-time key at this nonce is reserved for cancellation. You can still use a transaction already signed or sign on another paired device.'

export interface Backup {
  slot: number
  setting: number
  root: Hex
}

export interface ReplacementOverride extends Backup {
  hash: Hex
}

// Chain state proves enrollment and coverage only. The member must separately
// confirm possession and remaining capacity on that device for this exact nonce.
export async function backupAt(env: Env, dev: AdminDeviceRecord, ctx: Ctx, safe: Address, tree: TreeRecord, nonce: number, block: bigint): Promise<Backup | undefined> {
  if (txDeviceOf(dev) !== 'browser') return
  const owner = getAddress(dev.owner)
  const state = await readOwner(ctx, env.core, owner, block)
  if (state.slots[dev.slot]?.setting !== dev.setting || state.slots[dev.slot]?.key.key.toLowerCase() !== dev.publicKey.toLowerCase()) return
  for (const [slot, active] of state.slots.entries()) {
    if (!active || slot === dev.slot || active.key.key.toLowerCase() === dev.publicKey.toLowerCase()) continue
    const other = await readAdminTree(ctx, env.core, owner, safe, slot, block)
    if (!other || other.setting !== active.setting || BigInt(other.root) === 0n || tree.root.toLowerCase().startsWith(other.root.toLowerCase())) continue
    if (nonce >= other.start && nonce < other.start + 2 ** (other.height - 1))
      return { slot, setting: other.setting, root: other.root }
  }
}

export async function checkOverride(env: Env, dev: AdminDeviceRecord, ctx: Ctx, tree: TreeRecord, nonce: number, hash: Hex, approval?: ReplacementOverride) {
  if (!approval || approval.hash.toLowerCase() !== hash.toLowerCase()) throw new Refused(reserved)
  const block = await ctx.client.getBlockNumber({ cacheTime: 0 })
  const current = await backupAt(env, dev, ctx, getAddress(tree.safe), tree, nonce, block)
  if (!current || current.slot !== approval.slot || current.setting !== approval.setting || current.root !== approval.root)
    throw new Refused('The backup device changed. Check its enrollment and remaining keys before replacing.')
}
