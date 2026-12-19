import { type Address, encodeFunctionData, isAddressEqual, zeroAddress } from 'viem'
import { type Ctx, ctxFor, safeState } from './chain'
import type { Hex } from './db'
import { type Env, type Transfer, nextNonce, safeTxHash } from './flows'
import { Refused } from './keylog'
import { type Quote, type RelayedView, RelayerError, type RelayerTerms, type SafeTxJson, askQuote, relayedStatus, relayerTerms, relayerUrl } from './relayer'
import { amountAttrs } from './amounts'
import { ERC20_ABI, type SafeTx, fmtFee, fromService, mostPaid } from './safe'
import { chainById } from './chains'
import { refuseTakeover } from './takeover'

async function relayerOf(env: Env): Promise<{ url: string; terms: RelayerTerms }> {
  const url = await relayerUrl(env.db)
  return { url, terms: await relayerTerms(url) }
}

export const toJson = (t: SafeTx): SafeTxJson => ({
  to: t.to,
  value: t.value.toString(),
  data: t.data,
  operation: t.operation,
  safeTxGas: t.safeTxGas.toString(),
  baseGas: t.baseGas.toString(),
  gasPrice: t.gasPrice.toString(),
  gasToken: t.gasToken,
  refundReceiver: t.refundReceiver,
  nonce: t.nonce.toString(),
})

/** The most a SafeTx's refund pays (lib/safe.ts). */
export { mostPaid }

/** Whether a SafeTx pays the relayer at `feeAccount`. */
export const paysRelayer = (t: SafeTx, feeAccount: Address): boolean => t.gasPrice > 0n && isAddressEqual(t.refundReceiver, feeAccount)

export interface Quoted {
  tx: SafeTx
  quote: Quote
  /** the most the Safe pays the relayer, as text: "0.62 USDC", three significant digits, rounded up */
  most: string
  /** the same, exactly, for the element that shows `most`: its title and data-value (lib/amounts.ts) */
  mostAttrs: { title: string; 'data-value': string }
  /** the part of it that pays back this Safe's setups, as text, if any */
  debt?: string
}

/**
 * The relayer's refund fields for a call at `nonce`, checked here: the quote must keep the call as
 * asked, pay the relayer's own fee account, and hash as its fields do; what it can cost is computed
 * here from the fields, not taken from the quote's text.
 */
export async function quoteSafe(env: Env, chainId: number, safe: Address, call: { to: Address; value: bigint; data: Hex; operation: 0 | 1 }, nonce: number): Promise<Quoted> {
  const { url, terms } = await relayerOf(env)
  if (!terms.chains.some((c) => c.chainId === chainId)) throw new Refused(`The relayer at ${url} doesn’t serve ${chainById(chainId).name}.`)
  const quote = await askQuote(url, { chainId, safe, to: call.to, value: call.value.toString(), data: call.data, operation: call.operation, nonce: String(nonce) })
  const tx = fromService(quote.safeTx)
  if (!isAddressEqual(tx.to, call.to) || tx.value !== call.value || tx.data.toLowerCase() !== call.data.toLowerCase() || tx.operation !== call.operation || tx.nonce !== BigInt(nonce))
    throw new Refused('The relayer’s quote changes the transaction itself: refusing it.')
  if (!paysRelayer(tx, terms.feeAccount)) throw new Refused('The relayer’s quote pays its refund elsewhere than to its fee account: refusing it.')
  const token = quote.currency === 'ETH' ? zeroAddress : quote.token
  if (!token || !isAddressEqual(tx.gasToken, token)) throw new Refused(`The relayer’s quote pays in another token than ${quote.currency}: refusing it.`)
  const hash = await safeTxHash(env.core, chainId, safe, tx)
  if (hash.toLowerCase() !== quote.safeTxHash.toLowerCase()) throw new Refused('The relayer’s SafeTx hash isn’t the one its fields give: refusing it.')
  // at most: rounded up (lib/amounts.ts)
  const most = `${fmtFee(mostPaid(tx), quote.decimals)} ${quote.currency}`
  const debt = BigInt(quote.debt) > 0n ? `${fmtFee(BigInt(quote.debt), 18)} ETH of gas` : undefined
  return { tx, quote, most, mostAttrs: amountAttrs(mostPaid(tx), quote.decimals, quote.currency), debt }
}

/** A transfer's call. */
export function transferCall(t: Transfer): { to: Address; value: bigint; data: Hex; operation: 0 } {
  return t.token
    ? { to: t.token, value: 0n, data: encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [t.to, t.amount] }), operation: 0 }
    : { to: t.to, value: t.amount, data: '0x', operation: 0 }
}

/** A call (a dapp's, say) at the Safe's next free nonce, with the relayer's refund. */
export async function quoteCall(env: Env, chainId: number, safe: Address, call: { to: Address; value: bigint; data: Hex }): Promise<Quoted> {
  const ctx = await ctxFor(env.db, chainId)
  const st = await safeState(ctx, safe)
  return quoteSafe(env, chainId, safe, { ...call, operation: 0 }, await nextNonce(env, chainId, safe, st.nonce))
}

/** A transfer at the Safe's next free nonce, with the relayer's refund. */
export function quoteTransfer(env: Env, chainId: number, safe: Address, t: Transfer): Promise<Quoted> {
  return quoteCall(env, chainId, safe, transferCall(t))
}

export function cancelSignable(ctx: Ctx, safe: Address, terms: () => Promise<RelayerTerms>): (tx: SafeTx) => Promise<boolean> {
  let got: Promise<RelayerTerms> | undefined
  const once = () => (got ??= terms())
  return async (tx) => {
    try {
      await refuseTakeover(ctx, safe, tx, 'queue', once)
      return true
    } catch (e) {
      if (e instanceof Refused) return false
      throw e
    }
  }
}
/** The relayer's view of a transaction it was handed, or null when the relayer doesn't hold it (404). */
export async function relayed(env: Env, hash: Hex): Promise<RelayedView | null> {
  try {
    return await relayedStatus(await relayerUrl(env.db), hash)
  } catch (e) {
    if (e instanceof RelayerError && e.status === 404) return null
    throw e
  }
}
