// Local SafeL2 1.4.1. Historical state narrows an arbitrarily old payment to
// one block. The nonce alone never tells us which call won, or if it paid.
import { type Address, type Hex, getAddress, parseEventLogs } from 'viem'
import { flatChainParams } from './flat-chain-params'
import type { Local } from './flat-owner'
import type { FlatToken } from './flat-tokens'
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

export async function consumedNonce(local: Local, safe: Address, nonce: bigint, start: bigint, latest: bigint) {
  const { client } = local
  const at = (blockNumber: bigint) => client.readContract({
    address: safe, abi: SAFE_ABI, functionName: 'nonce', blockNumber,
  })
  if (latest <= start || await at(start) !== nonce || await at(latest) <= nonce)
    throw new Error('Cannot verify the original Safe nonce. The approval is still pending.')
  let low = start
  let high = latest
  while (low + 1n < high) {
    const mid = (low + high) / 2n
    if (await at(mid) <= nonce) low = mid
    else high = mid
  }
  if (await at(low) !== nonce) throw new Error('Inconsistent Safe history. The approval is still pending.')
  const block = await client.getBlock({ blockNumber: high })
  const logs = await client.getLogs({ address: safe, blockHash: block.hash })
  const events = parseEventLogs({ abi: SAFE_ABI, eventName: ['ExecutionSuccess', 'ExecutionFailure'], logs, strict: true })
  const matches = []
  for (const event of events) {
    const hash = event.transactionHash
    if (!hash || getAddress(event.address) !== safe) continue
    const sent = await client.getTransaction({ hash })
    if (!sent.to || getAddress(sent.to) !== safe || sent.value !== 0n || sent.hash !== hash || sent.blockHash !== block.hash) continue
    const call = splitExec(sent.input)
    if (!call || call.rest !== '0x') continue
    const t = call.tx
    const safeHash = await client.readContract({
      address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash', blockNumber: high,
      args: [t.to, t.value, t.data, t.operation, t.safeTxGas, t.baseGas, t.gasPrice, t.gasToken, t.refundReceiver, nonce],
    })
    // Multiple nonces may execute in one block. Match the Safe's event to
    // this exact nonce and direct call, independent of transaction ordering.
    if (event.args.txHash !== safeHash) continue
    const receipt = await client.getTransactionReceipt({ hash })
    const found = parseEventLogs({ abi: SAFE_ABI, eventName: event.eventName, logs: receipt.logs, strict: true })
    if (receipt.status !== 'success' || receipt.transactionHash !== hash || receipt.blockHash !== block.hash ||
        !receipt.to || getAddress(receipt.to) !== safe || !found.some(e => getAddress(e.address) === safe &&
          e.logIndex === event.logIndex && e.args.txHash === safeHash && e.args.payment === event.args.payment)) continue
    matches.push({ safeHash, input: sent.input, receipt, success: event.eventName === 'ExecutionSuccess', refund: event.args.payment })
  }
  if (matches.length !== 1 || (await client.getBlock({ blockNumber: high })).hash !== block.hash)
    throw new Error('No unique direct execution at this Safe nonce. The approval is still pending.')
  return matches[0]
}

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
