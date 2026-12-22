// A connected page's transactions and reads in the flat wallet (#271): one call from the Safe that
// the member reviews and approves in the side panel (flat-dapps.ts), and an explicit list of reads
// passed to the local chain's RPC. Never a batch, a delegatecall, a contract creation, a raw or
// signed transaction, or gas terms from the site.
//
// The reads (FLAT_READS) are the chain, block, account, call, log and fee reads that site
// libraries make around a transaction: the latest block and fee reads for their fee estimates,
// receipts and blocks while they wait. The wallet ignores the fees they estimate.
//
// eth_sendTransaction takes one transaction object:
//   from      required: the connected Safe
//   to        required: no contract creation
//   value     optional, a hex quantity
//   data      optional hex; `input` is taken too, and both must then agree
//   chainId   optional: if given, the wallet's chain
//   gas, gasLimit, gasPrice, maxFeePerGas, maxPriorityFeePerGas, nonce, type and accessList are
//   ignored: the Safe nonce comes from the chain and the fee from the relayer's quote. Any other
//   field is refused.
// Exactly transfer(address,uint256) on a listed token (flat-tokens.ts) with value 0 is a token
// payment (an `erc20` intent, reviewed and settled as the wallet's own token payments); anything
// else is a `call` intent (flat-intent.ts).
//
// What a site hears (EIP-1193 and EIP-1474 codes):
//   the Ethereum transaction hash   once the wallet has verified the receipt of exactly the signed
//                                   bytes (flat-owner.ts, finishPayment); never a hash it hasn't
//   4001     the member rejected it
//   4100     the page is not connected
//   4200     a method the wallet doesn't offer here: wallet_sendCalls and every other method not
//            named in flat-dapps.ts, among them every signing and wallet_* method; and a contract creation
//   -32602   the request is malformed, or names something the wallet never signs (another sender
//            or chain, a call to the Safe or its owner)
//   -32003   the wallet's checks refused it before review: the call fails from the Safe, the target
//            controls the Safe, a warning list names it, or the balance doesn't cover value plus fee
//   -32002   a signed payment is pending in the wallet: the member resolves it there first, and
//            the pending one is left as it is
//   -32005   another of the page's requests is waiting for review
//   -32000   the member approved and the wallet signed and saved it, but didn't verify a success (still
//            pending at the relayer, delivery lost, the wallet locked meanwhile, the panel closed):
//            the page hears to check it in the wallet, never that it was refused. Sending it again
//            would be refused (-32002) until it is in a block.
import { type Address, type Hex, getAddress, isAddress, isHex } from 'viem'
import { CODE, RpcFail, printable } from './dapp-rpc'
import type { FlatIntent } from './flat-intent'
import { listedToken } from './flat-tokens'
import { decode, safeTx } from './safe'

/** The reads a connected page may pass to the local chain's RPC, exactly; all read-only. eth_chainId
 * and net_version are answered by the wallet itself. Nothing else is forwarded. */
export const FLAT_READS: ReadonlySet<string> = new Set([
  'eth_chainId', 'eth_blockNumber', 'eth_getBlockByNumber', 'eth_getBlockByHash', 'eth_call', 'eth_estimateGas',
  'eth_getBalance', 'eth_getCode', 'eth_getTransactionByHash', 'eth_getTransactionReceipt', 'eth_getTransactionCount',
  'eth_getLogs', 'eth_getStorageAt', 'eth_gasPrice', 'eth_maxPriorityFeePerGas', 'eth_feeHistory', 'net_version',
])

/** The codes the head of this file lists, beyond EIP-1193's own. */
export const SITE_TX = {
  invalid: CODE.params,
  refused: -32003,
  busy: -32002,
  waiting: -32005,
  pending: CODE.failed,
} as const

/** The fields a site may send that the wallet ignores, named on the review. */
export const IGNORED_FIELDS = ['gas', 'gasLimit', 'gasPrice', 'maxFeePerGas', 'maxPriorityFeePerGas', 'nonce', 'type', 'accessList'] as const
const USED_FIELDS = ['from', 'to', 'value', 'data', 'input', 'chainId']

const MAX_DATA = 64 * 1024

/** One call a site asks the Safe to make, and the fields it sent that the wallet ignores. */
export interface SiteCall {
  to: Address
  value: bigint
  data: Hex
  ignored: string[]
}

const invalid = (message: string) => new RpcFail(SITE_TX.invalid, message)

/** A JSON-RPC quantity: a hex string, or a nonnegative safe integer. A decimal string is refused:
 * "10" could mean either. */
function quantity(v: unknown, what: string): bigint {
  if (typeof v === 'number' && Number.isSafeInteger(v) && v >= 0) return BigInt(v)
  if (typeof v === 'string' && /^0x[0-9a-fA-F]{1,64}$/.test(v)) return BigInt(v)
  throw invalid(`The transaction's ${what} is not a hex quantity.`)
}

function hexData(v: unknown, what: string): Hex {
  if (typeof v !== 'string' || !isHex(v, { strict: true }) || v.length % 2)
    throw invalid(`The transaction's ${what} is not hex bytes.`)
  if (v.length > 2 + 2 * MAX_DATA) throw invalid('The transaction’s data is too large to review.')
  return v.toLowerCase() as Hex
}

/** eth_sendTransaction's params, checked as the head of this file says. Throws RpcFail. */
export function parseSiteTx(safe: Address, chain: number, params: unknown): SiteCall {
  if (!Array.isArray(params) || params.length !== 1) throw invalid('Expected one transaction object.')
  const [tx] = params
  if (!tx || typeof tx !== 'object' || Array.isArray(tx)) throw invalid('Expected one transaction object.')
  const t = tx as Record<string, unknown>
  const keys = Object.keys(t).filter(k => t[k] !== undefined)
  const unknown = keys.filter(k => !USED_FIELDS.includes(k) && !(IGNORED_FIELDS as readonly string[]).includes(k))
  if (unknown.length) throw invalid(`The wallet does not support the field ${printable(unknown[0], 40)} in a transaction.`)
  if (typeof t.from !== 'string' || !isAddress(t.from, { strict: false }) || getAddress(t.from) !== safe)
    throw invalid(`The transaction must be from the connected Safe ${safe}.`)
  if (t.chainId != null && quantity(t.chainId, 'chainId') !== BigInt(chain))
    throw invalid(`The transaction is for chain ${printable(t.chainId, 30)}, not ${chain}.`)
  if (t.to == null || t.to === '') throw new RpcFail(CODE.unsupported, 'The Safe does not create contracts for a site.')
  if (typeof t.to !== 'string' || !isAddress(t.to, { strict: false })) throw invalid('The transaction’s to is not an address.')
  const value = t.value == null ? 0n : quantity(t.value, 'value')
  const data = t.data == null ? undefined : hexData(t.data, 'data')
  const input = t.input == null ? undefined : hexData(t.input, 'input')
  if (data !== undefined && input !== undefined && data !== input) throw invalid('The transaction’s data and input differ.')
  return { to: getAddress(t.to), value, data: data ?? input ?? '0x', ignored: keys.filter(k => (IGNORED_FIELDS as readonly string[]).includes(k)) }
}

/** The intent of a site's call at `nonce`: a token payment if it is exactly transfer(address,uint256)
 * on a listed token with value 0, else a call. checkedIntent (flat-intent.ts) checks it. */
export function siteIntent(chain: number, safe: Address, call: Pick<SiteCall, 'to' | 'value' | 'data'>, nonce: bigint): Extract<FlatIntent, { kind: 'erc20' | 'call' }> {
  const data = call.data.toLowerCase() as Hex
  const token = call.value === 0n ? listedToken(chain, call.to) : undefined
  if (token) {
    const d = decode(safeTx({ to: call.to, data, nonce }), safe).decoded
    if (d.kind === 'erc20') return { kind: 'erc20', nonce, token, to: d.to, amount: d.amount }
  }
  return { kind: 'call', nonce, to: call.to, value: call.value, data }
}

/** A connected page's read, passed to the local chain's RPC as it is: the RPC's own error included
 * (a revert's data, say). Only FLAT_READS. */
export async function flatRead(url: string, method: string, params: unknown): Promise<unknown> {
  if (!FLAT_READS.has(method)) throw new RpcFail(CODE.unsupported, `${printable(method, 60)} is not supported by the local wallet.`)
  const list = params == null ? [] : params
  if (!Array.isArray(list)) throw invalid('Expected the parameters as a list.')
  const body = JSON.stringify({ jsonrpc: '2.0', id: 1, method, params: list })
  if (body.length > 256 * 1024) throw invalid('The request is too large.')
  let j: any
  try {
    const r = await fetch(url, { method: 'POST', headers: { 'content-type': 'application/json' }, body, redirect: 'error', credentials: 'omit', cache: 'no-store' })
    j = await r.json()
  } catch {
    throw new RpcFail(CODE.internal, 'The local RPC did not answer.')
  }
  if (!j || typeof j !== 'object') throw new RpcFail(CODE.internal, 'The local RPC did not answer.')
  if (j.error) {
    const e = j.error
    throw new RpcFail(typeof e.code === 'number' ? e.code : CODE.internal, printable(e.message ?? 'The local RPC refused the request.', 300), e.data)
  }
  return j.result
}
