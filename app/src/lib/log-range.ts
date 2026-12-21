// Reads of a chain's logs within public RPC limits (#273). A range is read in requests of at most a
// chain's cap (flat-chain-params.ts, logBlocks), one after another, so the logs keep the chain's
// order. A request the RPC refuses as too wide is split in half and asked again, a bounded number
// of times. Nothing below the given floor is read.

import { logBlocks } from './flat-chain-params'

export interface BlockRange {
  fromBlock: bigint
  toBlock: bigint
}

export interface LogReadOptions extends BlockRange {
  /** Nothing below this block is read, whatever `fromBlock` says. */
  floor: bigint
  /** The most blocks one request spans, both ends counted. */
  maxBlocks: bigint
  /** How many times a range error may halve the request before the read fails. */
  halvings?: number
  /** The most requests one read may make, retries counted. A read that needs more fails. */
  maxRequests?: number
}

export const MAX_HALVINGS = 8
export const MAX_REQUESTS = 500

/** The RPC no longer keeps the history or the state a read needs: not an archive node, or one that
 * prunes old logs. Asking again won't help; another RPC might. */
export class HistoryUnavailableError extends Error {}

/** A read that would take more requests than it may (LogReadOptions.maxRequests). */
export class LongReadError extends Error {}

/** The messages of an error and its causes, viem's details included. */
export function errorText(e: unknown): string {
  const parts: string[] = []
  let x: any = e
  for (let i = 0; x && i < 8; i++, x = x.cause) {
    if (typeof x === 'string') {
      parts.push(x)
      break
    }
    for (const k of ['details', 'shortMessage', 'message']) if (typeof x[k] === 'string') parts.push(x[k])
  }
  return parts.join(' | ')
}

const RATE = /rate.?limit|too many requests|\b429\b|quota|credits|compute units|capacity/i
const RANGE = new RegExp([
  'block range', 'range (is )?too (large|wide|big)', 'too (large|wide) (a )?range', 'limited to an? [\\d,]+',
  'max(imum)? (allowed )?(block )?range', 'range limit', 'ranges over', 'response size', 'returned more than',
  'more than [\\d,]+ (results|logs)', 'too many (results|logs|blocks)', 'requested blocks', 'query exceeds',
].join('|'), 'i')

/** Whether the RPC refused a request as too wide: too many blocks, or too many logs in the answer. */
export function isRangeError(e: unknown): boolean {
  const text = errorText(e)
  return !RATE.test(text) && RANGE.test(text)
}

const PRUNED = new RegExp([
  'pruned', 'historical state', 'missing trie node', 'state (is )?not available', 'state [^|]*unavailable',
  'history (is )?(unavailable|expired|not available)', 'state histor', 'world state',
  'archive node',
].join('|'), 'i')

function hasCode(e: unknown, wanted: number): boolean {
  let x: unknown = e
  for (let i = 0; x && typeof x === 'object' && i < 8; i++, x = (x as { cause?: unknown }).cause) {
    if ((x as { code?: unknown }).code === wanted) return true
  }
  return false
}

/** Whether the RPC specifically said old state or history was pruned (excluding "header not found",
 * which lagging nodes also return for a block just past their head). */
export function isPrunedHistory(e: unknown): boolean {
  return e instanceof HistoryUnavailableError || hasCode(e, 4444) || PRUNED.test(errorText(e))
}

/** Whether the RPC refused a read because it no longer keeps that block's logs or state. */
export function isHistoryUnavailable(e: unknown): boolean {
  return isPrunedHistory(e) || /header not found/i.test(errorText(e))
}

/** Reads [max(fromBlock, floor), toBlock] with `read`, in chain order. */
export async function readLogRange<T>(read: (range: BlockRange) => Promise<readonly T[]>, options: LogReadOptions): Promise<T[]> {
  const { toBlock, floor, halvings = MAX_HALVINGS, maxRequests = MAX_REQUESTS } = options
  let from = options.fromBlock > floor ? options.fromBlock : floor
  if (from < 0n || toBlock < from) return []
  let size = options.maxBlocks
  if (size < 1n) throw new Error('Invalid log request size.')
  if ((toBlock - from) / size + 1n > BigInt(maxRequests))
    throw new LongReadError(`Reading blocks ${from} to ${toBlock} would take more than ${maxRequests} requests.`)
  const out: T[] = []
  let requests = 0
  let halved = 0
  while (from <= toBlock) {
    const to = from + size - 1n < toBlock ? from + size - 1n : toBlock
    if (++requests > maxRequests) throw new LongReadError(`Reading blocks ${options.fromBlock} to ${toBlock} took more than ${maxRequests} requests.`)
    let logs: readonly T[]
    try {
      logs = await read({ fromBlock: from, toBlock: to })
    } catch (e) {
      if (isRangeError(e) && size > 1n && halved < halvings) {
        // Too wide for this RPC: ask again for the first half, and keep the smaller size.
        size = (to - from + 2n) / 2n
        halved++
        continue
      }
      if (isHistoryUnavailable(e))
        throw new HistoryUnavailableError(`This RPC no longer serves the logs of blocks ${from} to ${to}.`, { cause: e })
      throw e
    }
    for (const log of logs) out.push(log)
    from = to + 1n
  }
  return out
}

/** readLogRange with the chain's own cap. */
export function readChainLogs<T>(chain: number, read: (range: BlockRange) => Promise<readonly T[]>,
  options: BlockRange & { floor: bigint; maxRequests?: number }): Promise<T[]> {
  return readLogRange(read, { ...options, maxBlocks: logBlocks(chain) })
}
