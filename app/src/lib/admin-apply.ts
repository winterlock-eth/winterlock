import type { Address } from 'viem'
import { type OwnerState, outcome, readOwner, walkFrom, withRelayerOps } from './admin-chain'
import { ctxFor } from './chain'
import type { ChainConfig } from './chains'
import { type KeyRef, type OpRecord, dropAnswer, markCarried, ops } from './db'
import type { Core } from './keylog'
import { RelayerError, relayerOps, relayerUrl } from './relayer'

interface Env {
  db: IDBDatabase
  core: Core
}

export class Stopped extends Error {
  constructor(
    readonly number: number,
    readonly carried: boolean,
  ) {
    super(
      carried
        ? `This browser handed operation ${number} to the relayer before, and it can no longer apply: your Winterlock signer below it isn’t the one it was planned on any more. This browser hands in nothing past it until another device of yours uses number ${number}. Or set Winterlock up in another browser profile, where it starts afresh.`
        : `Your Winterlock signer below operation ${number} changed after this browser planned it, so its answer is never used.`,
    )
  }
}

/** The caller's slot operation, by `chain` alone (the relayer's list unread): its number is used up
 * there, and it didn't do this, whether another operation took the number or this one changed
 * nothing (`outcome`, 'other' and `unsure`). Said as the relayer says another operation: a 409. */
export class UsedUp extends RelayerError {
  constructor(number: number, chain: string) {
    super(`Number ${number} of your Winterlock signer is used up on ${chain}, and operation ${number} didn’t do this there.`, 409)
  }
}

/** A record changed in another tab between reading the list and marking it carried. */
class Changed extends Error {}

/** What a request to the relayer for `chain` carries (a hand-in, or a setup's operations): the walk
 * from the chain's counter over the merged list (`walkFrom`, up to `upTo`, or `mine`'s number). Under
 * a number the relayer holds its operation is the one in the list, and this browser's other one there
 * is never sent. One of this browser's goes only while the walk below it gives the owner it was
 * planned on; at the first that doesn't the walk stops, and that record loses its answer unless it
 * was carried (`dropAnswer`). This browser's operations the request carries (`todo`) are marked
 * carried before it leaves (`markCarried`). It plans and signs nothing.
 * `mine`: the caller's operation. If another one took its number (`verdict`: at the relayer, or on
 * this chain once it has passed the number, whatever its counter says), it is never used: a
 * RelayerError 409, as the relayer says it. A stop at or below it: `Stopped`, thrown. A record another
 * tab changed meanwhile: the lists read again, once. */
export async function carryFor(env: Env, owner: Address, firstAdmin: KeyRef, chain: ChainConfig, opts: { upTo?: number; mine?: OpRecord } = {}): Promise<{ st: OwnerState; url: string; ops: OpRecord[]; todo: OpRecord[]; stopped?: Stopped }> {
  const url = await relayerUrl(env.db)
  const once = async () => {
    const st = await readOwner(await ctxFor(env.db, chain.id), env.core, owner)
    const local = await ops(env.db, owner)
    const remote = await relayerOps(url, owner).then(
      (r) => r.operations,
      () => null,
    )
    const list = remote ? withRelayerOps(local, owner, remote) : local
    const held = new Set((remote ?? []).map((r) => r.number))
    const mine = opts.mine
    const upTo = opts.upTo ?? mine?.number
    const v = mine ? outcome(remote, st, mine, firstAdmin) : undefined
    if (mine && v?.kind === 'other' && v.unsure) throw new UsedUp(mine.number, chain.name)
    if (mine && v?.kind === 'other') throw new RelayerError(`Operation ${mine.number} of your Winterlock signer is another operation ${held.has(mine.number) ? 'at the relayer' : `on ${chain.name}`}.`, 409)
    const w = walkFrom(st, firstAdmin, list, held, upTo)
    let stopped: Stopped | undefined
    if (w.stopped) {
      const what = await dropAnswer(env.db, w.stopped)
      if (what === 'changed') throw new Changed()
      stopped = new Stopped(w.stopped.number, what === 'carried')
      if (mine && v?.kind === 'open' && w.stopped.number <= mine.number) throw stopped
    }
    if (mine && v?.kind === 'open' && !w.ops.some((o) => o.number === mine.number))
      throw new Error(`Operation ${mine.number} can’t be sent: an operation below it is in neither this browser’s list nor the relayer’s.`)
    const todo = w.ops.filter((o) => !held.has(o.number))
    if (!(await markCarried(env.db, todo))) throw new Changed()
    return { st, url, ops: w.ops, todo, ...(stopped ? { stopped } : {}) }
  }
  try {
    return await once()
  } catch (e) {
    if (!(e instanceof Changed)) throw e
    return await once()
  }
}
