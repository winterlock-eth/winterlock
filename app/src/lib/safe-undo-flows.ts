// Plan and price a settings change without asking for a signature.
import type { Address, Hex } from 'viem'
import { type Quoted, quoteCall } from './safe-quote'
import { ctxFor, safeCallFails, safeState } from './chain'
import type { Env, Step } from './flows'
import { addressBook } from './recipients'
import { safeTx } from './safe'
import { type Undo, type UndoAsk, undoCall, undoFor } from './safe-undo'
import { refuseTakeover } from './takeover'

export interface UndoPlan {
  undo: Undo
  call: { to: Address; value: bigint; data: Hex }
  /** the Safe's threshold now: a 1-of-1 Safe's transaction is sent at once */
  threshold: number
  version: string
  /** why the Safe's own call fails now, if it does: then nothing is quoted */
  fails: string | null
}

/** What the member asked for, as the Safe's call, checked: the takeover rule, then the Safe's call
 * itself. Nothing is signed. */
export async function planUndo(env: Env, chainId: number, safe: Address, ask: UndoAsk, step: Step): Promise<UndoPlan> {
  const ctx = await ctxFor(env.db, chainId)
  step('Reading the Safe')
  const st = await safeState(ctx, safe)
  const undo = await undoFor(ctx, safe, ask)
  const call = undoCall(safe, undo)
  step('Checking what the transaction can change in the Safe')
  await refuseTakeover(ctx, safe, safeTx({ ...call, nonce: BigInt(st.nonce) }), 'screen')
  return { undo, call, threshold: st.threshold, version: st.version, fails: await safeCallFails(ctx, safe, call) }
}

/** The relayer's quote for a plan's call, at the Safe's next free nonce. */
export function quoteUndo(env: Env, chainId: number, safe: Address, plan: UndoPlan): Promise<Quoted> {
  return quoteCall(env, chainId, safe, plan.call)
}

/** The member's name for an address in the address book, if it has one. */
export async function bookNameOf(db: IDBDatabase, address: Address): Promise<string | undefined> {
  return (await addressBook(db)).find((e) => e.address.toLowerCase() === address.toLowerCase())?.name
}
