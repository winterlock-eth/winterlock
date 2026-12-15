// Local sponsorship of flat payments, the refund in ETH. Never forward a signature
// across a redirect, or substitute direct execution if the relayer fails.
import { type Address, type Hex, getAddress, zeroAddress } from 'viem'
import type { FlatAccount } from './flat-owner'
import type { Quote, RelayedView, RelayerTerms, SafeTxJson } from './relayer'
import { type SafeTx, mostPaid, toService } from './safe'

export function flatRelayUrl(config: string | undefined = import.meta.env.VITE_FLAT_RELAYER) {
  if (config === undefined || config === '') return undefined
  const u = new URL(config)
  if (u.protocol !== 'http:' || u.hostname !== '127.0.0.1' || u.username || u.password || u.pathname !== '/' || u.search || u.hash)
    throw new Error('Expected a local relayer at http://127.0.0.1 with an optional port.')
  return u.origin
}

class RelayError extends Error {
  constructor(readonly status: number, message: string) { super(message) }
}

async function request<T>(url: string, path: string, body?: unknown, timeout = 15_000): Promise<T> {
  const response = await fetch(url + path, {
    redirect: 'error', credentials: 'omit', cache: 'no-store', signal: AbortSignal.timeout(timeout),
    ...body === undefined ? {} : { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body) },
  })
  const json = await response.json()
  if (!response.ok) throw new RelayError(response.status, `The local relayer refused the request. ${json.error ?? response.status}`)
  return json
}

interface FlatSetup {
  chainId: number
  owner: Address
  safe: Address
  manager: Hex
  device: Hex
  /** The one deadline every proof in this setup names, in decimal. */
  deadline: string
  grant: Hex
  possession: Hex
  retire?: Hex
  resumeRetired?: true
}

type TreeSetup = Omit<FlatSetup, 'possession' | 'retire' | 'resumeRetired'> & {
  tree: Hex
  start: number
  configure?: Hex
}

type SetupResult = Pick<FlatSetup, 'chainId' | 'owner' | 'safe' | 'device'> & { txHash: Hex | null }

/** No secret or cached key state crosses this boundary. A null transaction
 * hash means another request already completed the same enrollment. */
export function sponsorFlat(url: string, setup: TreeSetup): Promise<Hex | null>
export function sponsorFlat(url: string, setup: FlatSetup): Promise<Hex | null>
export async function sponsorFlat(url: string, setup: FlatSetup | TreeSetup) {
  if (url !== flatRelayUrl()) throw new Error('The configured relayer changed.')
  const { chainId, owner, safe, manager, device, deadline, grant } = setup
  const proof = 'tree' in setup
    ? { tree: setup.tree, start: setup.start, configure: setup.configure }
    : { possession: setup.possession, retire: setup.retire, resumeRetired: setup.resumeRetired }
  const result = await request<SetupResult>(url, '/flat/setup',
    { chainId, owner, safe, manager, device, deadline, grant, ...proof }, 45_000)
  if (result.chainId !== chainId || result.owner !== owner || result.safe !== safe || result.device !== device ||
      (result.txHash !== null && (typeof result.txHash !== 'string' || !/^0x[0-9a-f]{64}$/.test(result.txHash))))
    throw new Error('The relayer returned a different setup.')
  return result.txHash
}

function uint(n: string) {
  if (typeof n !== 'string' || !/^[1-9]\d{0,77}$/.test(n) || BigInt(n) >= 1n << 256n)
    throw new Error('Invalid relayer gas fields.')
  return BigInt(n)
}

export function flatTxJson(tx: SafeTx): SafeTxJson {
  return { ...toService(tx), nonce: tx.nonce.toString() }
}

function matches(tx: SafeTx, actual: SafeTxJson) {
  const expected = flatTxJson(tx)
  return (Object.keys(expected) as (keyof SafeTxJson)[]).every(k => actual[k] === expected[k])
}

export interface FlatQuote {
  url: string
  chain: number
  safe: Address
  registration: Hex
  hash: Hex
  receiver: Address
  safeTxGas: bigint
  baseGas: bigint
  total: bigint
}

// Reconstruct the payment from the user's intent and only the reviewed
// refund terms. A relayer cannot supply a different call, nonce or token.
export function withFlatRefund(tx: SafeTx, quote: FlatQuote): SafeTx {
  return {
    ...tx, safeTxGas: quote.safeTxGas, baseGas: quote.baseGas, gasPrice: 1n,
    gasToken: zeroAddress, refundReceiver: quote.receiver,
  }
}

export async function quoteFlat(chain: number, wallet: FlatAccount, tx: SafeTx): Promise<FlatQuote | undefined> {
  const url = flatRelayUrl()
  if (!url) return
  const { safe, owner, registration } = wallet
  const terms = await request<RelayerTerms>(url, '/')
  const receiver = getAddress(terms.feeAccount)
  if (receiver === zeroAddress || !terms.chains.some(c => c.chainId === chain && c.currencies.ETH === null))
    throw new Error('The local relayer does not serve this chain in ETH.')
  const q = await request<Quote>(url, '/quote', {
    chainId: chain, safe, to: tx.to, value: tx.value.toString(), data: tx.data, operation: tx.operation,
    nonce: tx.nonce.toString(), currency: 'ETH',
  })
  if (q.chainId !== chain || q.safe !== safe || q.currency !== 'ETH' || q.token !== null || q.decimals !== 18 ||
      q.signers.length !== 1 || q.signers[0] !== owner || q.debt !== '0' || !/^0x[0-9a-f]{64}$/.test(q.safeTxHash))
    throw new Error('The relayer quoted a different account or currency, or added setup debt.')
  const quote = {
    url, chain, safe, registration, hash: q.safeTxHash, receiver,
    safeTxGas: uint(q.safeTx.safeTxGas), baseGas: uint(q.safeTx.baseGas), total: uint(q.total),
  }
  const payment = withFlatRefund(tx, quote)
  if (!matches(payment, q.safeTx) || mostPaid(payment) !== quote.total)
    throw new Error('The relayer changed the payment or misreported the refund.')
  if (tx.value + quote.total > wallet.balance) throw new Error('Insufficient local Safe balance including the refund.')
  return quote
}

export type RelayIdentity = Pick<FlatQuote, 'url' | 'chain' | 'safe' | 'hash' | 'registration'>
type Included = { hash: Hex; payment: bigint }

/** On recovery look up the exact SafeTx first. The caller can find an
 * already mined transaction, or authorize resubmission on a confirmed 404. */
export async function deliverFlat(quote: RelayIdentity, tx: SafeTx, signatures: Hex,
  recover?: (missing: boolean) => Promise<Included | undefined>) {
  const { safe, chain: chainId, hash, url } = quote
  if (url !== flatRelayUrl()) throw new Error('The configured relayer changed.')
  const safeTx = flatTxJson(tx)
  const deadline = Date.now() + 60_000
  const send = () => request<RelayedView>(url, '/transactions', { chainId, safe, safeTx, signatures })
  let rec: RelayedView
  if (recover) {
    try {
      rec = await request<RelayedView>(url, `/transactions/${hash}`)
    } catch (error) {
      const missing = error instanceof RelayError && error.status === 404
      const found = await recover(missing)
      if (found) return found
      if (!missing) throw error
      rec = await send()
    }
  } else rec = await send()
  while (true) {
    if (rec.id !== hash || rec.chainId !== chainId || rec.safe !== safe || rec.nonce !== safeTx.nonce ||
        rec.currency !== 'ETH' || !matches(tx, rec.safeTx)) throw new Error('Relayer status does not match the signed payment.')
    if (rec.status === 'refused') throw new Error(rec.reason || 'The relayer refused the transaction.')
    if (rec.status === 'included') {
      if (!rec.txHash || !/^0x[0-9a-f]{64}$/.test(rec.txHash) || rec.callSuccess !== true || !rec.payment)
        throw new Error('The relayer did not report a successful payment.')
      return { hash: rec.txHash, payment: uint(rec.payment) }
    }
    if (rec.status !== 'waiting' && rec.status !== 'sent') throw new Error('Unknown relayer status.')
    if (Date.now() >= deadline) throw new Error('The transaction is still pending. Check the Safe before trying again.')
    await new Promise(resolve => setTimeout(resolve, 500))
    rec = await request<RelayedView>(url, `/transactions/${hash}`)
  }
}
