// Local SafeL2 1.4.1. How a Safe transaction ended is read from the Safe's own event for it, whoever
// called the Safe. Historical state narrows an arbitrarily old payment to one block. The nonce
// alone never tells us which transaction won, or if it paid.
//
// An outcome counts as final only once its block is final on the chain (flat-chain-params.ts):
// under the chain's finality tag, or enough blocks deep. Before that a reorganization can still
// take it away, and the approval stays pending.
import { type Address, type Hex, type Log, type TransactionReceipt, getAddress, parseEventLogs } from 'viem'
import { flatChainParams, logBlocks } from './flat-chain-params'
import type { Local } from './flat-owner'
import type { FlatToken } from './flat-tokens'
import { HistoryUnavailableError, isHistoryUnavailable, readChainLogs } from './log-range'
import { SAFE_ABI } from './safe'

type Client = Local['client']

/** The highest block that counts as final on `chain` now: the block of the chain's finality tag
 * where the RPC answers it, else the head less the chain's confirmations. */
export async function finalBlock(client: Pick<Client, 'getBlock' | 'getBlockNumber'>, chain: number): Promise<bigint> {
  const { finality, confirmations } = flatChainParams(chain)
  if (finality) {
    // An RPC that refuses the tag gets the depth rule, which the table sets at least as far back.
    const tagged = await client.getBlock({ blockTag: finality }).catch(() => undefined)
    if (typeof tagged?.number === 'bigint') return tagged.number
  }
  const head = await client.getBlockNumber()
  return head > confirmations ? head - confirmations : 0n
}

/** Whether a block that held an outcome is still on the chain, and final. */
export async function confirmation(client: Pick<Client, 'getBlock' | 'getBlockNumber'>, chain: number, number: bigint, hash: Hex) {
  const final = await finalBlock(client, chain)
  const block = await client.getBlock({ blockNumber: number }).catch(() => undefined)
  if (block?.hash !== hash) return { final: false, reorged: true, finalBlock: final }
  return { final: number <= final, reorged: false, finalBlock: final }
}

/** An outcome on chain the wallet doesn't record yet: its block isn't final. The approval stays
 * pending, and the wallet checks again. */
export class FlatWaitingError extends Error {
  static at(block: bigint) {
    return new FlatWaitingError(`The transaction is in block ${block}, waiting for confirmation. The wallet records the outcome once the chain counts that block as final. Check again in a few minutes.`)
  }
}

/** A Safe read at a past block, refused by an RPC that keeps no state that old. */
function stateGone(block: bigint, nonce: bigint, e: unknown): never {
  if (!isHistoryUnavailable(e)) throw e
  throw new HistoryUnavailableError(`This RPC no longer serves the Safe's history at block ${block}, which finding the transaction that used nonce ${nonce} needs. ` +
    'Check again with an RPC that keeps the chain\'s history (an archive node).', { cause: e })
}

/** A Safe transaction as the Safe ran it: the Safe's own event for it, in a transaction's receipt. */
export interface Execution {
  safeHash: Hex
  receipt: TransactionReceipt
  success: boolean
  refund: bigint
  logIndex: number
}

/** The Safe's two events for a transaction it ran. */
const RAN = SAFE_ABI.filter(x => x.type === 'event' && (x.name === 'ExecutionSuccess' || x.name === 'ExecutionFailure'))

/** The Safe's events for the transactions it ran, among `logs`, in the chain's order. Only the
 * Safe's own code writes a log at the Safe's address, and a Safe transaction's hash holds the
 * Safe, the chain and the nonce. So its event says that this Safe transaction ran and how it
 * ended, whoever called the Safe and however: directly, through a contract, with ETH attached, or
 * with bytes after the call. */
const ranIn = (safe: Address, logs: readonly Log[]) =>
  parseEventLogs({ abi: SAFE_ABI, eventName: ['ExecutionSuccess', 'ExecutionFailure'], logs: logs as Log[], strict: true })
    .filter(e => getAddress(e.address) === getAddress(safe))
    .sort((x, y) => Number(x.logIndex) - Number(y.logIndex))

/** Each transaction of `safe` that the chain's transaction `hash` ran, in order. None where that
 * transaction failed as a whole. */
export async function executionsIn(local: Pick<Local, 'client'>, safe: Address, hash: Hex): Promise<Execution[]> {
  const receipt = await local.client.getTransactionReceipt({ hash })
  if (receipt.status !== 'success' || receipt.transactionHash !== hash) return []
  return ranIn(safe, receipt.logs).map(e => ({
    safeHash: e.args.txHash, receipt, success: e.eventName === 'ExecutionSuccess', refund: e.args.payment, logIndex: Number(e.logIndex),
  }))
}

/** The Safe transaction `safeHash` as the chain's transaction `hash` ran it. Undefined where it
 * didn't. The Safe writes its event after the transaction's own calls: of several for one hash, the
 * last is it. */
export async function executionOf(local: Pick<Local, 'client'>, safe: Address, safeHash: Hex, hash: Hex): Promise<Execution | undefined> {
  return (await executionsIn(local, safe, hash)).filter(r => r.safeHash.toLowerCase() === safeHash.toLowerCase()).at(-1)
}

/** The Safe transaction that used `nonce`, from the first block whose state shows it used, searched
 * from `start` (a block where the nonce was still open: at it, or under it where a reorganization
 * dropped an earlier payment signed before this one) to `latest`. Each Safe transaction that runs
 * takes the next nonce and writes one event, so in that block the Safe's events count up from the
 * nonce the block began with: the one at `nonce` is it, whoever called the Safe. Needs the Safe's
 * state at past blocks: an RPC without it throws HistoryUnavailableError. */
export async function consumedNonce(local: Local, safe: Address, nonce: bigint, start: bigint, latest: bigint) {
  const { client } = local
  const at = (blockNumber: bigint) => client.readContract({
    address: safe, abi: SAFE_ABI, functionName: 'nonce', blockNumber,
  }).catch(e => stateGone(blockNumber, nonce, e))
  if (latest <= start || await at(start) > nonce || await at(latest) <= nonce)
    throw new Error(`Cannot verify the Safe's history for nonce ${nonce}. Check again.`)
  let low = start
  let high = latest
  while (low + 1n < high) {
    const mid = (low + high) / 2n
    if (await at(mid) <= nonce) low = mid
    else high = mid
  }
  const began = await at(low)
  if (began > nonce) throw new Error(`Inconsistent Safe history for nonce ${nonce}. Check again.`)
  const block = await client.getBlock({ blockNumber: high })
  const logs = await client.getLogs({ address: safe, blockHash: block.hash }).catch(e => stateGone(high, nonce, e))
  const events = ranIn(safe, logs)
  const unclear = () => new Error(`No unique execution at Safe nonce ${nonce}. Check what executed on chain before paying again.`)
  // As many events as nonces the block used: else the count doesn't say which one is this nonce's.
  const event = events[Number(nonce - began)]
  if (await at(high) - began !== BigInt(events.length) || !event?.transactionHash) throw unclear()
  const run = (await executionsIn(local, safe, event.transactionHash)).find(r => r.logIndex === Number(event.logIndex))
  if (!run || run.receipt.blockHash !== block.hash || run.safeHash !== event.args.txHash || run.refund !== event.args.payment ||
      run.success !== (event.eventName === 'ExecutionSuccess') || (await client.getBlock({ blockNumber: high })).hash !== block.hash) throw unclear()
  return run
}

/** How many windows of logs one search by the Safe's event reads: each as wide as the chain's cap
 * for one request (flat-chain-params.ts, logBlocks). */
export const EVENT_WINDOWS = 24

/** How far up from the block after `start` the searches for the same transactions have read while
 * the wallet is open: no block under it showed one of them, and all of them were final. Kept for
 * the RPC that answered: another one starts again. */
const searchedTo = new Map<string, bigint>()
/** Forget what the searches have read, for tests. */
export const forgetSearches = () => searchedTo.clear()

/** What one search by the Safe's event read (searchEvents). */
export interface EventSearch {
  /** the transaction that ran one of them, where the logs read show exactly one */
  run?: Execution
  /** how many of the `all` blocks after `start` the searches have read so far */
  read: bigint
  all: bigint
  /** the logs read show more than one of them: the events don't say which it was */
  several?: true
  /** why the RPC gave no logs for a window */
  failed?: unknown
}

/** The search hasn't read every block yet and the Safe's past state isn't there to ask: the next
 * check reads on. */
export class SearchGoesOnError extends Error {
  constructor(nonce: bigint, readonly read: bigint, readonly all: bigint) {
    super(`The wallet is still looking for the transaction that used nonce ${nonce}: it has read ${read.toLocaleString('en-US')} of the ${all.toLocaleString('en-US')} blocks since this was signed. Each check reads further.`)
  }
}
/** The RPC gave no answer to the search, and not because it keeps no history. */
export const EVENTS_NOT_READ = (nonce: bigint) => `The network’s RPC didn’t answer the search for the transaction that used nonce ${nonce}. Check again in a minute.`

/** One of the Safe transactions `hashes` as it ran after block `start`, found by the Safe's own
 * event for it. It needs the chain's logs and no state at past blocks, which a public RPC keeps
 * for minutes or hours only: so a transaction whose hash the wallet was never told (the person's
 * own account sent it, say) is found without an archive node.
 *
 * A search reads EVENT_WINDOWS windows. Half of them are the newest blocks, the newest first, read
 * again every time: sent just now. The rest are the oldest after `start`: sent soon after signing,
 * and the wallet opened much later. While the wallet is open the next search goes on upwards from
 * where the last one stopped, so repeated checks reach the whole stretch.
 *
 * No `run` where the logs read show none of them (another transaction may have used the nonce,
 * or it ran in blocks not read yet), where they show more than one (`several`), or where the RPC
 * doesn't give them (`failed`): consumedNonce then says which. */
export async function searchEvents(local: Pick<Local, 'client' | 'chain'>, safe: Address, hashes: readonly Hex[],
  start: bigint, latest: bigint): Promise<EventSearch> {
  const { client, chain } = local
  const wanted = hashes.map(h => h.toLowerCase())
  const size = logBlocks(chain)
  const rpc = (client as { transport?: { url?: string } }).transport?.url ?? ''
  const key = [chain, rpc, safe.toLowerCase(), start, ...[...wanted].sort()].join(':')
  const max = (a: bigint, b: bigint) => (a > b ? a : b)
  const min = (a: bigint, b: bigint) => (a < b ? a : b)
  const all = max(latest - start, 0n)
  let left = EVENT_WINDOWS
  let stopped: Pick<EventSearch, 'several' | 'failed'> | undefined
  /** The transaction that ran one of them in these blocks, 'none', or 'stop': more than one, or no logs from the RPC. */
  const read = async (from: bigint, to: bigint): Promise<Execution | 'none' | 'stop'> => {
    left--
    let sent: Hex[]
    try {
      const logs = await readChainLogs(chain, range => client.getLogs({ address: safe, events: RAN, ...range, strict: true }),
        { fromBlock: from, toBlock: to, floor: from, maxRequests: 8 })
      sent = [...new Set(logs.flatMap(l => (l.transactionHash && wanted.includes((l.args as { txHash: Hex }).txHash.toLowerCase()) ? [l.transactionHash] : [])))]
    } catch (e) {
      stopped = { failed: e }
      return 'stop'
    }
    const runs: Execution[] = []
    for (const hash of sent) runs.push(...(await executionsIn(local, safe, hash)).filter(r => wanted.includes(r.safeHash.toLowerCase())))
    if (runs.length > 1) stopped = { several: true }
    return runs.length === 1 ? runs[0] : runs.length ? 'stop' : 'none'
  }
  // the newest blocks, the newest first: `low` is the lowest of them read
  let low = latest + 1n
  let next = max(searchedTo.get(key) ?? 0n, start + 1n)
  /** what the searches have read: under `next`, and from `low` up */
  const so = (): EventSearch => ({ read: next >= low ? all : min(all, next - start - 1n + latest + 1n - low), all, ...stopped })
  const found = (run: Execution): EventSearch => {
    searchedTo.delete(key)
    return { ...so(), run }
  }
  while (left > EVENT_WINDOWS / 2 && low > start + 1n) {
    const from = max(low - size, start + 1n)
    const r = await read(from, low - 1n)
    if (r === 'stop') return so()
    if (r !== 'none') return found(r)
    low = from
  }
  // the oldest after `start`, on from where the last search stopped. Only blocks that can't change
  // any more are kept as read.
  const settled = latest - flatChainParams(chain).confirmations
  while (left > 0 && next < low) {
    const to = min(next + size - 1n, low - 1n)
    const r = await read(next, to)
    if (r === 'stop') break
    if (r !== 'none') return found(r)
    next = to + 1n
    searchedTo.set(key, max(searchedTo.get(key) ?? 0n, min(next, settled + 1n)))
  }
  return so()
}

/** The transaction that the search by the Safe's event found (searchEvents), if it found one. */
export const executionInLogs = async (local: Pick<Local, 'client' | 'chain'>, safe: Address, hashes: readonly Hex[], start: bigint, latest: bigint) =>
  (await searchEvents(local, safe, hashes, start, latest)).run

/** The Safe transaction that used `nonce` after block `start`: one of `hashes` where the Safe's
 * event shows that it ran (searchEvents), else whichever the Safe's state at past blocks leads to
 * (consumedNonce). Where the RPC keeps no state that old, the events are all there is: while the
 * search hasn't read every block it goes on with the next check (SearchGoesOnError), and a search
 * that the RPC didn't answer says so. */
export async function usedNonce(local: Local, safe: Address, nonce: bigint, hashes: readonly Hex[], start: bigint, latest: bigint): Promise<Execution> {
  const search = await searchEvents(local, safe, hashes, start, latest)
  if (search.run) return search.run
  try {
    return await consumedNonce(local, safe, nonce, start, latest)
  } catch (e) {
    if (!(e instanceof HistoryUnavailableError) || search.several) throw e
    if (search.failed !== undefined) {
      // an RPC that keeps no logs that old either: the history's own sentence
      if (search.failed instanceof HistoryUnavailableError || isHistoryUnavailable(search.failed)) throw e
      throw new Error(EVENTS_NOT_READ(nonce), { cause: search.failed })
    }
    if (search.read < search.all) throw new SearchGoesOnError(nonce, search.read, search.all)
    throw e
  }
}

/** One outcome alone: the same payment can be signed again at a nonce still open and end another way,
 * under the same hash. */
export const outcomeId = (o: FlatOutcome) => [o.hash, o.status, o.transaction ?? ''].join(':')

/** Whether the member has to hear of it: the payment didn't do what it was signed for. */
export const isNotice = (o: FlatOutcome) => ['failed', 'superseded', 'retired'].includes(o.status)

export interface FlatOutcome {
  status: 'paid' | 'cancelled' | 'failed' | 'superseded' | 'retired'
  hash: Hex
  safe: Address
  nonce: string
  /** What a paid approval paid: ETH or a call's value in wei to `to`, or a token amount in its
   * smallest unit to the token's recipient. */
  payment?: { kind: 'eth' | 'erc20' | 'call'; to: Address; value: string; token?: FlatToken }
  transaction?: Hex
  winner?: Hex
  refund?: string
}
