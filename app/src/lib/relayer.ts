// The relayer's terms, Safe quotes and signed transactions.
import { type Address, type Hex, getAddress, isAddress } from 'viem'
import { putSetting, setting } from './db'
import { flatTestnets } from './flat-networks'
import { flatRelayUrl } from './flat-relay'

/** The relayer this build uses until Settings names another: the one RELAYER_URL named at build
 * time (vite.config.ts), else one on this machine. */
export const DEFAULT_RELAYER = __DEFAULT_RELAYER__ || 'http://127.0.0.1:8547'

/** The relayer this browser uses: the one Settings names, else in a flat wallet's build the flat
 * wallet's own (lib/flat-relay.ts, flatRelayUrl: the hosted one on the test networks, or the one
 * VITE_FLAT_RELAYER names), so that its screens read the queue its payments go through; else
 * DEFAULT_RELAYER. */
export async function relayerUrl(db: IDBDatabase): Promise<string> {
  const flat = flatBuild() ? flatRelayUrl() : undefined
  return (await setting<string | null>(db, 'relayer')) ?? flat ?? DEFAULT_RELAYER
}

/** Whether this is a flat wallet's build: on the test networks, or on a local chain. */
export const flatBuild = () => flatTestnets() || !!import.meta.env.VITE_FLAT_RPC

export async function putRelayerUrl(db: IDBDatabase, url: string | null) {
  if (url !== null) {
    const u = new URL(url.trim())
    if (u.protocol !== 'https:' && !['localhost', '127.0.0.1'].includes(u.hostname)) throw new Error('Use an https:// URL.')
    url = u.origin
  }
  await putSetting(db, 'relayer', url)
}

/** The relayer's refusal, with its HTTP status. */
export class RelayerError extends Error {
  constructor(
    message: string,
    readonly status: number,
  ) {
    super(message)
  }
}

/** How long a request to the relayer may take, its answer read in full: one that takes longer
 * fails as one that doesn't answer (as the toolbar badge's queue reads, extension/background.js). */
const RELAYER_WAIT_MS = 20_000

async function call<T>(url: string, path: string, body?: unknown): Promise<T> {
  const signal = AbortSignal.timeout(RELAYER_WAIT_MS)
  let res: Response
  try {
    res = await fetch(`${url}${path}`, body === undefined ? { signal } : { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body), signal })
  } catch {
    throw new Error(`The relayer at ${url} doesn’t answer.`)
  }
  const json = await res.json().catch(() => {
    // an answer cut off by the time limit is no answer, never an empty one
    if (signal.aborted) throw new Error(`The relayer at ${url} doesn’t answer.`)
    return {}
  })
  if (!res.ok) throw new RelayerError(json.error ? `The relayer: ${json.error}` : `The relayer answered ${res.status}.`, res.status)
  return json as T
}

/** GET /: the chains served, the account refunds go to, the fee, the setup terms. */
export interface RelayerTerms {
  chains: {
    chainId: number
    name: string
    currencies: { [c: string]: Address | null }
    /** a test network's setups at the relayer's cost for good: never the Safe's debt, no ETH needed */
    freeSetups?: boolean
    /** a first balance with a Safe's first setup there, in USDC's millionths */
    grant?: { usdc: string; perDay: number }
    /** its queue of proposals and confirmations on the chain, in Safe's service's shapes: a path
     * under the relayer's URL (queues.ts) */
    queue?: string
    /** its queue is the only one on the chain: Safe's app doesn't serve it */
    onlyQueue?: boolean
  }[]
  feeAccount: Address
  feeUsd: string
  usdDecimals: number
  /** its queue's limits (queues.ts checks the room at a nonce with them before a key signs) */
  queueLimits?: QueueLimits
  setup?: { perDay: number; perSafePerDay?: number; renewWithin?: number; minSafeBalance: string }
}

/** The relayer queue's limits, as GET / names them (relayer/src/queue.ts). */
export interface QueueLimits {
  /** transactions at one nonce, cancels apart if `cancelsApart` */
  perNonce: number
  /** of them, proposed by one owner */
  perOwnerPerNonce?: number
  /** a cancel (to the Safe, no value, no data, a call) doesn't count toward the two above */
  cancelsApart?: boolean
  cancelsPerOwnerPerNonce?: number
  /** nonces past the Safe's it takes */
  ahead?: number
  signatureBytes?: number
  sigsPerOwner?: number
  /** days a transaction's data is kept after its nonce was used, if the relayer didn't see it executed */
  keepDataDays?: number
}

export const relayerTerms = (url: string) => call<RelayerTerms>(url, '/')

/** What the relayer offers on a chain: its USDC, whether setups are free there (a test network),
 * and the first balance in USDC a Safe gets with its first setup (millionths). */
export interface ChainOffer {
  usdc: Address | null
  freeSetups: boolean
  grantUsdc: bigint | null
  /** the relayer's queue is the only one on the chain (its terms' onlyQueue) */
  onlyQueue: boolean
}

const termsRead = new Map<string, { at: number; terms: Promise<RelayerTerms> }>()
/** Each chain's USDC as the last terms read that answered names it: a failed read keeps it. */
const usdcRead = new Map<number, Address>()

/** A relayer's terms, read at most every ten minutes (a failed read isn't kept). */
export function cachedTerms(url: string): Promise<RelayerTerms> {
  let o = termsRead.get(url)
  if (!o || Date.now() - o.at > 600_000) {
    o = { at: Date.now(), terms: relayerTerms(url) }
    termsRead.set(url, o)
    o.terms.then(
      (t) => {
        usdcRead.clear()
        for (const c of t.chains ?? []) if (c.currencies?.USDC && isAddress(c.currencies.USDC, { strict: false })) usdcRead.set(c.chainId, getAddress(c.currencies.USDC))
      },
      () => termsRead.delete(url),
    )
  }
  return o.terms
}

/** The relayer's USDC on `chainId` as its last terms read that answered named it, or null: where a
 * later read fails or doesn't answer, the copy sign still knows it (lib/hidden-tokens.ts,
 * originals). A public contract's address, kept in memory only. */
export const lastUsdc = (chainId: number): Address | null => usdcRead.get(chainId) ?? null

/** The relayer's offer on a chain, its terms read at most every ten minutes. */
export async function chainOffer(db: IDBDatabase, chainId: number): Promise<ChainOffer> {
  const url = await relayerUrl(db)
  const c = (await cachedTerms(url)).chains.find((x) => x.chainId === chainId)
  return { usdc: c?.currencies.USDC ? getAddress(c.currencies.USDC) : null, freeSetups: !!c?.freeSetups, grantUsdc: c?.grant ? BigInt(c.grant.usdc) : null, onlyQueue: !!c?.onlyQueue }
}

/** A SafeTx as JSON, numbers as decimal strings (the relayer's parse.ts). */
export interface SafeTxJson {
  to: Address
  value: string
  data: Hex
  operation: number
  safeTxGas: string
  baseGas: string
  gasPrice: string
  gasToken: Address
  refundReceiver: Address
  nonce: string
}

export interface QuoteRequest {
  chainId: number
  safe: Address
  to: Address
  value: string
  data: Hex
  operation: number
  nonce?: string
  currency?: 'USDC' | 'ETH'
}

export interface Quote {
  chainId: number
  safe: Address
  safeTx: SafeTxJson
  safeTxHash: Hex
  currency: 'USDC' | 'ETH'
  token: Address | null
  decimals: number
  /** the most the Safe pays the relayer, in the currency's smallest unit, and as text */
  total: string
  totalText: string
  fee: string
  /** the gas of this Safe's setups the relayer paid for, in wei, which this transaction pays back */
  debt: string
  signers: Address[]
  estimate: { gas: string; callGas: string; gasPrice: string; ethUsd: string }
}

export interface RelayedView {
  id: Hex
  chainId: number
  safe: Address
  nonce: string
  status: 'waiting' | 'sent' | 'included' | 'refused'
  reason?: string
  currency: 'USDC' | 'ETH'
  safeTx: SafeTxJson
  txHash?: Hex
  callSuccess?: boolean
  payment?: string
  sentByOthers?: boolean
}

export const askQuote = (url: string, req: QuoteRequest) => call<Quote>(url, '/quote', req)
export const handIn = (url: string, req: { chainId: number; safe: Address; safeTx: SafeTxJson; signatures: Hex }) => call<RelayedView>(url, '/transactions', req)
export const relayedStatus = (url: string, id: Hex) => call<RelayedView>(url, `/transactions/${id}`)
