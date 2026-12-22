// Local SafeL2 1.4.1. Historical state narrows an arbitrarily old payment to
// one block. The nonce alone never tells us which call won, or if it paid.
//
// An outcome counts as final only once its block is final on the chain (flat-chain-params.ts):
// under the chain's finality tag, or enough blocks deep. Before that a reorganization can still
// take it away, and the approval stays pending.
import { type Address, type Hex, type TransactionReceipt, getAddress, parseEventLogs } from 'viem'
import { flatChainParams } from './flat-chain-params'
import type { Local } from './flat-owner'
import type { FlatToken } from './flat-tokens'
import { HistoryUnavailableError, isHistoryUnavailable, readChainLogs } from './log-range'
import { SAFE_ABI, splitExec } from './safe'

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

export interface Execution {
  safeHash: Hex
  input: Hex
  receipt: TransactionReceipt
  success: boolean
  refund: bigint
  logIndex: number
}

/** The direct Safe call in transaction `hash`, if it executed this Safe's transaction at `nonce`:
 * its SafeTx hash, input, receipt, success and refund. Undefined for anything else. */
export async function executionOf(local: Pick<Local, 'client'>, safe: Address, nonce: bigint, hash: Hex): Promise<Execution | undefined> {
  const { client } = local
  const sent = await client.getTransaction({ hash })
  if (!sent.to || getAddress(sent.to) !== safe || sent.value !== 0n || sent.hash !== hash || !sent.blockHash) return
  const call = splitExec(sent.input)
  if (!call || call.rest !== '0x') return
  const t = call.tx
  // A pure function of the call, the chain and the Safe's address: read at the head, it needs no
  // historical state.
  const safeHash = await client.readContract({
    address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
    args: [t.to, t.value, t.data, t.operation, t.safeTxGas, t.baseGas, t.gasPrice, t.gasToken, t.refundReceiver, nonce],
  })
  const receipt = await client.getTransactionReceipt({ hash })
  const found = parseEventLogs({ abi: SAFE_ABI, eventName: ['ExecutionSuccess', 'ExecutionFailure'], logs: receipt.logs, strict: true })
    .filter(e => getAddress(e.address) === safe && e.args.txHash === safeHash)
  if (receipt.status !== 'success' || receipt.transactionHash !== hash || receipt.blockHash !== sent.blockHash ||
      !receipt.to || getAddress(receipt.to) !== safe || found.length !== 1) return
  const [event] = found
  return {
    safeHash, input: sent.input, receipt, success: event.eventName === 'ExecutionSuccess', refund: event.args.payment,
    logIndex: event.logIndex,
  }
}

/** The transaction that used `nonce`, from the first block whose state shows it used, searched
 * from `start` (a block where the nonce was still open: at it, or under it where a reorganization
 * dropped an earlier payment signed before this one) to `latest`. Needs the Safe's state at
 * past blocks: an RPC without it throws HistoryUnavailableError. */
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
  if (await at(low) > nonce) throw new Error(`Inconsistent Safe history for nonce ${nonce}. Check again.`)
  const block = await client.getBlock({ blockNumber: high })
  const logs = await client.getLogs({ address: safe, blockHash: block.hash }).catch(e => stateGone(high, nonce, e))
  const events = parseEventLogs({ abi: SAFE_ABI, eventName: ['ExecutionSuccess', 'ExecutionFailure'], logs, strict: true })
  const matches = []
  for (const event of events) {
    const hash = event.transactionHash
    if (!hash || getAddress(event.address) !== safe) continue
    // Multiple nonces may execute in one block. Match the Safe's event to
    // this exact nonce and direct call, independent of transaction ordering.
    const run = await executionOf(local, safe, nonce, hash)
    if (!run || run.receipt.blockHash !== block.hash || run.safeHash !== event.args.txHash || run.logIndex !== event.logIndex ||
        run.refund !== event.args.payment || run.success !== (event.eventName === 'ExecutionSuccess')) continue
    matches.push(run)
  }
  if (matches.length !== 1 || (await client.getBlock({ blockNumber: high })).hash !== block.hash)
    throw new Error(`No unique direct execution at Safe nonce ${nonce}. Check what executed on chain before paying again.`)
  return matches[0]
}

/** The execution at `nonce` of one of `hashes`, SafeTx hashes signed for it, from the events the Safe
 * logged between `start` and `latest`: it needs no state at past blocks, which consumedNonce does.
 * Undefined where none of them ran: nothing is known then of what used the nonce. */
export async function loggedExecution(local: Pick<Local, 'client' | 'chain'>, safe: Address, nonce: bigint, hashes: Hex[], start: bigint, latest: bigint) {
  const logs = await readChainLogs(local.chain, range => local.client.getLogs({ address: safe, ...range }), { fromBlock: start, toBlock: latest, floor: start })
  const ran = parseEventLogs({ abi: SAFE_ABI, eventName: ['ExecutionSuccess', 'ExecutionFailure'], logs, strict: true })
    .find(e => hashes.includes(e.args.txHash))
  const run = ran?.transactionHash && await executionOf(local, safe, nonce, ran.transactionHash)
  return run && hashes.includes(run.safeHash) ? run : undefined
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
