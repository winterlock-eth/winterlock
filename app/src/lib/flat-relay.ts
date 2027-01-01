// Sponsorship of flat payments, the refund in ETH: a local relayer on loopback Anvil, or on the
// test networks the hosted one (flat-networks.ts). Never forward a signature across a redirect, or
// substitute direct execution if the relayer fails. On the test networks each refusal says what
// happened in plain words (flat-refusals.ts), and a refusal's Retry-After holds back the same
// request until then: nothing here asks for a signature by itself, and only a batch that another
// transaction overtook is sent again (`sending`).
import { type Address, type Hex, getAddress, zeroAddress } from 'viem'
import { exactUnits, feeUnits } from './amounts'
import { DEVICE, type FlatAccount, type TeamAccount } from './flat-owner'
import { endpointProblem, flatNetworkName, flatTestnets } from './flat-networks'
import { type Refusal, type RelayerTerms, refusalText } from './flat-refusals'
import type { Quote, RelayedView, RelayerTerms as Terms, SafeTxJson } from './relayer'
import { type SafeTx, mostPaid, toService } from './safe'

/** The hosted relayer the test networks' wallet uses unless a development build names another. */
export const HOSTED_RELAYER = 'https://relayer.offbearin.gs'

export function flatRelayUrl(config: string | undefined = import.meta.env.VITE_FLAT_RELAYER, testnets = flatTestnets()) {
  if (testnets) {
    const raw = config || HOSTED_RELAYER
    const u = endpointProblem(raw) ? undefined : new URL(raw)
    if (!u || u.pathname !== '/' || u.search || u.hash)
      throw new Error('Expected the relayer at an https origin, or on 127.0.0.1 in development.')
    return u.origin
  }
  if (config === undefined || config === '') return undefined
  const u = new URL(config)
  if (u.protocol !== 'http:' || u.hostname !== '127.0.0.1' || u.username || u.password || u.pathname !== '/' || u.search || u.hash)
    throw new Error('Expected a local relayer at http://127.0.0.1 with an optional port.')
  return u.origin
}

/** `said`: the relayer's own words, where it gave any. */
export class RelayError extends Error {
  constructor(readonly status: number, message: string, readonly code?: string, readonly retryAt?: number, readonly said?: string) { super(message) }
}

const eth = (value: bigint) => `${exactUnits(value, 18)} ETH`

/** Where the Safe's ETH doesn't cover what a transaction sends and the relayer's fee (Q323): `said`,
 * or `shared` where a shared Safe pays its own fee (Q329), then what it holds, what the transaction
 * sends and, where the relayer's quote gave it, the most the fee takes, rounded up as a fee shows
 * (feeUnits, "up to 0.000001 ETH" below that). */
export const LOW_ETH = {
  said: 'Your wallet needs more ETH to pay the fee for this transaction.',
  shared: 'This Safe needs more ETH to pay the fee for this transaction.',
  amounts: (balance: bigint, value: bigint, fee?: bigint) =>
    `It holds ${eth(balance)}${value ? `, and this transaction sends ${eth(value)}` : ''}${fee === undefined ? '' : `; the fee is up to ${feeUnits(fee, 18).replace(/^less than /, '')} ETH`}.`,
}

/** LOW_ETH in full, as quoteFlat refuses: the Safe's `balance`, what the transaction sends
 * (`value`), and the most the fee takes where a quote said it (`fee`); in the shared Safe's words
 * where `shared`. */
export class LowEth extends Error {
  constructor(readonly balance: bigint, readonly value: bigint, readonly fee?: bigint, readonly shared = false) {
    super(`${shared ? LOW_ETH.shared : LOW_ETH.said} ${LOW_ETH.amounts(balance, value, fee)}`)
  }
}

/** Matches the relayer's quote refusal where the Safe's balance doesn't cover what the
 * transaction sends and the fee (`ethOnly`: ETH alone, as quoteFlat checks; otherwise ETH, USDC,
 * or USDC or ETH, as send-max checks; the relayer's quote.ts). */
export function isLowBalanceRefusal(said: string, ethOnly = false): boolean {
  const m = /^the Safe holds too little (USDC or ETH|ETH|USDC) to pay for this transaction and what it sends\.?$/i.exec(said)
  return !!m && (!ethOnly || m[1].toUpperCase() === 'ETH')
}

/** The relayer's refusal of a quote where the Safe's ETH doesn't cover what the transaction sends
 * and the fee: 400 with no code, in these words alone (the relayer's quote.ts). */
export const relayerLowEth = (e: unknown) => e instanceof RelayError && e.status === 400 && !e.code &&
  isLowBalanceRefusal(e.said ?? '', true)

/** Requests the relayer asked to wait for (Retry-After), by kind: until then they aren't sent. */
const held = new Map<string, RelayError>()
// a team Safe's key grant and another device's count against the same day's setups as a setup
// (relayer: POST /flat/grant, POST /flat/device)
const holdKey = (path: string, post: boolean, chain?: number) =>
  `${post ? 'POST' : 'GET'} ${/^\/(transactions|signers)\//.exec(path)?.[0] ?? (path === '/flat/grant' || path === '/flat/device' ? '/flat/setup' : path)} ${chain ?? ''}`

/** Throws the refusal the relayer gave for this kind of request if its Retry-After hasn't passed. */
export function heldRefusal(path: string, post: boolean, chain?: number) {
  const key = holdKey(path, post, chain)
  const error = held.get(key)
  if (error && error.retryAt !== undefined && Date.now() < error.retryAt) throw error
  held.delete(key)
}

/** Forget every Retry-After, for tests. */
export const forgetHeldRefusals = () => held.clear()

/** Refusals that name the time they end as `resetsAt`, also where no Retry-After came with them. */
const RESET_CODES = ['setup_daily_cap', 'removal_failed_often', 'words_too_often', 'removals_daily_cap', 'changes_daily_cap']

/** Retry-After in seconds: a number, or an HTTP date. A page reads it only where the relayer
 * exposes it to other origins (Access-Control-Expose-Headers); without it, the wait a refusal
 * carries in its body (the day's reset) or the relayer's documented one for its code. */
export function retryAfterOf(header: string | null, status: number, code?: string, extra: Record<string, unknown> = {}, now = Date.now()) {
  const seconds = (at: number) => Math.max(1, Math.ceil((at - now) / 1000))
  if (header && /^\d+$/.test(header.trim())) return Number(header.trim())
  if (header && Number.isFinite(Date.parse(header))) return seconds(Date.parse(header))
  const reset = Date.parse(String(extra.resetsAt ?? ''))
  if (code !== undefined && RESET_CODES.includes(code) && Number.isFinite(reset)) return seconds(reset)
  if (code === 'rate_limited' || code === 'busy_new_safes' || code === 'busy_node_calls') return 60
  if (status === 503) return 30
  return undefined
}

/** The relayer answers a setup, or another edit, once the transaction is in a block, which a network
 * can take minutes for. Asked again, it goes on with the same transaction. */
export class RelaySlowError extends Error {
  constructor(sent: boolean, cause: unknown) {
    super(sent ? 'The network is taking longer than usual. What you approved can still go through. Try again in a minute.'
      : 'The relayer didn’t answer in time. Try again in a minute.', { cause })
  }
}

/** The relayer can't be reached: the browser's request failed before any answer ("Failed to
 * fetch", a TypeError). Said in plain words, with the browser's own as the cause. */
export class RelayAwayError extends Error {
  constructor(cause: unknown) {
    super('The relayer can’t be reached right now. Check your connection, or try again in a minute.', { cause })
  }
}

/** Requests that ended without any answer of the relayer's, and answers the wallet can't go on with. */
const unanswered = new WeakSet<object>()

/** Whether `e` says the relayer didn't do what it was asked: it refused, it was slow, or it gave no
 * answer at all. Where that stands in the way of a review, the person's own account can send in the
 * relayer's place (own-send.ts): their choice, never what the wallet does by itself. */
export const relayerFailed = (e: unknown): boolean =>
  e instanceof RelayError || e instanceof RelaySlowError || e instanceof RelayAwayError || (typeof e === 'object' && e !== null && unanswered.has(e))

async function request<T>(url: string, path: string, body?: unknown, timeout = 15_000, chain?: number): Promise<T> {
  const testnets = flatTestnets()
  const id = chain ?? (body as { chainId?: unknown } | undefined)?.chainId
  const network = typeof id === 'number' ? id : undefined
  if (testnets) heldRefusal(path, body !== undefined, network)
  const response = await fetch(url + path, {
    redirect: 'error', credentials: 'omit', cache: 'no-store', signal: AbortSignal.timeout(timeout),
    ...body === undefined ? {} : { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body) },
  }).catch((e: unknown) => {
    if ((e as Error)?.name === 'TimeoutError') throw new RelaySlowError(path.startsWith('/flat/') || (path === '/transactions' && body !== undefined), e)
    if ((e as Error)?.name === 'TypeError') throw new RelayAwayError(e)
    if (typeof e === 'object' && e !== null) unanswered.add(e)
    throw e
  })
  if (!testnets) {
    const json = await response.json()
    if (!response.ok) throw new RelayError(response.status, `The local relayer refused the request. ${json.error ?? response.status}`, typeof json.code === 'string' ? json.code : undefined, undefined, typeof json.error === 'string' ? json.error : undefined)
    return json
  }
  const json = await response.json().catch(() => undefined)
  if (response.ok && json !== undefined) return json
  const { error, code, ...extra } = json && typeof json === 'object' ? json as Record<string, unknown> : {} as Record<string, unknown>
  const refusal: Refusal = {
    status: response.status, code: typeof code === 'string' ? code : undefined,
    error: typeof error === 'string' ? error : undefined, extra,
  }
  refusal.retryAfter = retryAfterOf(response.headers.get('retry-after'), response.status, refusal.code, extra)
  const retryAt = refusal.retryAfter !== undefined ? Date.now() + refusal.retryAfter * 1000 : undefined
  const failure = new RelayError(response.status, refusalText(refusal, network === undefined ? 'this network' : flatNetworkName(network)), refusal.code, retryAt, refusal.error)
  if (retryAt !== undefined) held.set(holdKey(path, body !== undefined, network), failure)
  throw failure
}

/** What a screen says while an overtaken request waits to be sent again. */
export const ASKS_AGAIN = 'Another transaction changed your wallet first. Asking the relayer again'
/** At most this many times: a setup and a removal have up to four parts, and each time at least one
 * of them is done. */
const REPEATS = 3
const LONGEST_WAIT_MS = 60_000

/** A signed edit is open to anyone who sees it. Sent alone before the relayer's batch, it makes the
 * batch fail, with that edit done (503 `setup_overtaken`). The same request again, with the same
 * signatures, then sends the rest, or answers that nothing is missing. `again` is told each time:
 * the transaction in the answer then has only some of the request's parts, so read the chain. */
async function sending<T>(send: () => Promise<T>, again?: () => void): Promise<T> {
  for (let left = REPEATS; ; left--) {
    try {
      return await send()
    } catch (e) {
      if (!(e instanceof RelayError) || e.code !== 'setup_overtaken' || !again || !left) throw e
      const wait = e.retryAt === undefined ? 0 : e.retryAt - Date.now()
      if (wait > LONGEST_WAIT_MS) throw e
      again()
      // a timer can end a moment early by the clock, and the request would be held back
      if (wait > 0) await new Promise(r => setTimeout(r, wait + 50))
    }
  }
}

/** The relayer's terms for `chain` (GET /): whether it serves it now, and, in testnet mode, its
 * free setups today and what a new Safe's first setup brings (test USDC, test ETH for its fees). A
 * local relayer serves its chain without setup limits. */
export async function flatRelayerTerms(chain: number, url = flatRelayUrl()): Promise<RelayerTerms> {
  if (!url) throw new Error('No relayer is configured.')
  const all = await request<Terms & { mode?: string }>(url, '/', undefined, 15_000, chain)
  const c = Array.isArray(all?.chains) ? all.chains.find(x => x?.chainId === chain) as Record<string, any> | undefined : undefined
  if (!c) return { served: false, reason: 'not listed' }
  if (all.mode !== 'testnet') return { served: true }
  const whole = (n: unknown) => typeof n === 'number' && Number.isSafeInteger(n) && n >= 0 ? n : 0
  const terms: RelayerTerms = { served: c.served === true, ...(typeof c.notServed === 'string' ? { reason: c.notServed } : {}) }
  if (c.freeSetups === true && c.setups && typeof c.setups.resetsAt === 'string')
    terms.setups = { perDay: whole(c.setups.perDay), leftToday: whole(c.setups.leftToday), resetsAt: c.setups.resetsAt }
  // grant: { usdc?, perDay?, leftToday?, eth?: { wei, perDay, leftToday } }, each part only where
  // the relayer gives it
  const amount = (n: unknown) => typeof n === 'string' && /^\d{1,30}$/.test(n) ? BigInt(n) : undefined
  const g = c.grant && typeof c.grant === 'object' ? c.grant : {}
  const e = g.eth && typeof g.eth === 'object' ? g.eth : {}
  const usdc = amount(g.usdc)
  const eth = amount(e.wei)
  if (usdc !== undefined || eth !== undefined) terms.grant = {
    ...usdc !== undefined ? { usdc: { amount: usdc, perDay: whole(g.perDay), leftToday: whole(g.leftToday) } } : {},
    ...eth !== undefined ? { eth: { amount: eth, perDay: whole(e.perDay), leftToday: whole(e.leftToday) } } : {},
  }
  return terms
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
  /** 4 for a payment key of the leanSPHINCS:160-v1 type, whose `device` is the hash of its public
   * key. Left out for a leanSPHINCS-f key. */
  keyType?: 4
  /** The words' own payment key (flat-owner.ts, WORDS_ROW), sent after the device's in the same
   * transaction: its material, and the two proofs of its grant. */
  words?: { device: Hex; grant: Hex; possession: Hex }
}

type TreeSetup = Omit<FlatSetup, 'possession' | 'retire' | 'resumeRetired' | 'keyType' | 'words'> & {
  tree: Hex
  start: number
  configure?: Hex
}

type SetupResult = Pick<FlatSetup, 'chainId' | 'owner' | 'safe' | 'device'> & { txHash: Hex | null }

/** No secret or cached key state crosses this boundary. A null transaction
 * hash means another request already completed the same enrollment. `again`: see `sending`. */
export function sponsorFlat(url: string, setup: TreeSetup, again?: () => void): Promise<Hex | null>
export function sponsorFlat(url: string, setup: FlatSetup, again?: () => void): Promise<Hex | null>
export async function sponsorFlat(url: string, setup: FlatSetup | TreeSetup, again?: () => void) {
  if (url !== flatRelayUrl()) throw new Error('The configured relayer changed.')
  const { chainId, owner, safe, manager, device, deadline, grant } = setup
  const proof = 'tree' in setup
    ? { tree: setup.tree, start: setup.start, configure: setup.configure }
    : { possession: setup.possession, retire: setup.retire, resumeRetired: setup.resumeRetired, keyType: setup.keyType, words: setup.words }
  const result = await sending(() => request<SetupResult>(url, '/flat/setup',
    { chainId, owner, safe, manager, device, deadline, grant, ...proof }, 45_000), again)
  if (result.chainId !== chainId || result.owner !== owner || result.safe !== safe || result.device !== device ||
      (result.txHash !== null && (typeof result.txHash !== 'string' || !/^0x[0-9a-f]{64}$/.test(result.txHash))))
    throw new Error('The relayer returned a different setup.')
  return result.txHash
}

/** A team Safe's payment key for an existing member (POST /flat/grant): the row it goes in, in
 * decimal, the key's material, and the proofs grantTeamKey signed for that row and key. The
 * relayer builds the key's entry itself (scoped to `safe`, transactions only): of leanSphincs-f,
 * or with `keyType` 4 of leanSPHINCS:160-v1, which the member must allow already. */
export interface FlatGrant {
  chainId: number
  owner: Address
  safe: Address
  manager: Hex
  row: string
  device: Hex
  deadline: string
  grant: Hex
  possession: Hex
  keyType?: 4
}

/** Sends a team Safe's key grant through the relayer, sponsored as a setup; or with `device` one
 * more device's key for the wallet's own Safe, in the first row of an empty block (POST
 * /flat/device). A null transaction hash means the row already holds this key. `again`: see `sending`. */
export async function grantFlat(url: string, g: FlatGrant, device?: 'device', again?: () => void): Promise<Hex | null> {
  if (url !== flatRelayUrl()) throw new Error('The configured relayer changed.')
  const { chainId, owner, safe, manager, row, deadline, grant, possession, keyType } = g
  const result = await sending(() => request<Pick<FlatGrant, 'chainId' | 'owner' | 'safe' | 'row' | 'device'> & { txHash: Hex | null }>(url, device ? '/flat/device' : '/flat/grant',
    { chainId, owner, safe, manager, row, device: g.device, deadline, grant, possession, keyType }, 45_000), again)
  if (result.chainId !== chainId || result.owner !== owner || result.safe !== safe || result.row !== row || result.device !== g.device ||
      (result.txHash !== null && (typeof result.txHash !== 'string' || !/^0x[0-9a-f]{64}$/.test(result.txHash))))
    throw new Error('The relayer returned a different grant.')
  return result.txHash
}

/** The end of 1 to 4 keys of one device (POST /flat/remove): their rows in rising order, in decimal,
 * and the manager's proof for clearing each, on the head the one before it leaves. */
interface FlatRemoval {
  chainId: number
  owner: Address
  manager: Hex
  rows: string[]
  deadline: string
  proofs: Hex[]
}

/** Sends the removal of a device's keys through the relayer, in one transaction it pays for. It
 * doesn't count against the day's setups. A null transaction hash means the rows are empty already.
 * `again`: see `sending`. */
export async function removeFlat(url: string, { chainId, owner, manager, rows, deadline, proofs }: FlatRemoval, again?: () => void): Promise<Hex | null> {
  if (url !== flatRelayUrl()) throw new Error('The configured relayer changed.')
  const result = await sending(() => request<Pick<FlatRemoval, 'chainId' | 'owner' | 'rows'> & { txHash: Hex | null }>(url, '/flat/remove',
    { chainId, owner, manager, rows, deadline, proofs }, 45_000), again)
  if (result.chainId !== chainId || result.owner !== owner || !Array.isArray(result.rows) || result.rows.join() !== rows.join() ||
      (result.txHash !== null && (typeof result.txHash !== 'string' || !/^0x[0-9a-f]{64}$/.test(result.txHash))))
    throw new Error('The relayer returned a different removal.')
  return result.txHash
}

/** New recovery words on one network (POST /flat/words): `manager` names the wallet by its first
 * manager key, and `next` is the new one. `words` is the new words' own payment key, whose grant
 * `next` signed under the registration that the change gives it. `grant` and `possession` are left
 * out, both, where `next` manages the wallet already. */
interface FlatWords {
  chainId: number
  owner: Address
  safe: Address
  manager: Hex
  next: Hex
  deadline: string
  grant?: Hex
  possession?: Hex
  words: { device: Hex; grant: Hex; possession: Hex }
}

/** Sends a change of words through the relayer, in one transaction it pays for, which creates the
 * wallet's signer first where it isn't there. The relayer sends only what is missing. A null
 * transaction hash means nothing was. */
export async function wordsFlat(url: string, { chainId, owner, safe, manager, next, deadline, grant, possession, words }: FlatWords): Promise<Hex | null> {
  if (url !== flatRelayUrl()) throw new Error('The configured relayer changed.')
  const result = await sending(() => request<Pick<FlatWords, 'chainId' | 'owner' | 'safe' | 'manager'> & { words: boolean; txHash: Hex | null }>(url, '/flat/words',
    { chainId, owner, safe, manager, next, deadline, grant, possession, words }, 45_000), () => {})
  if (result.chainId !== chainId || result.owner !== owner || result.safe !== safe || result.manager !== next || typeof result.words !== 'boolean' ||
      (result.txHash !== null && (typeof result.txHash !== 'string' || !/^0x[0-9a-f]{64}$/.test(result.txHash))))
    throw new Error('The relayer returned a different change of words.')
  return result.txHash
}

/** The members of the pinned owner contract that took a key, as the relayer's list has them. */
export interface SignersList {
  members: Address[]
  /** the last block read */
  scannedTo: number
  /** the list goes up to the network's latest blocks */
  complete: boolean
}

/** The relayer's list for the key `id` (GET /signers/{chainId}/{id}), or `none` where it keeps none
 * for this network, or doesn't know the request yet. A hint: read each member on chain. */
export async function flatSigners(url: string, chain: number, id: Hex): Promise<SignersList | 'none'> {
  if (url !== flatRelayUrl()) throw new Error('The configured relayer changed.')
  const list = await request<SignersList & { chainId: number; id: Hex }>(url, `/signers/${chain}/${id}`, undefined, 15_000, chain)
    .catch((e: unknown) => { if (e instanceof RelayError && e.status === 404) return; throw e })
  if (!list) return 'none'
  const { members, scannedTo, complete } = list
  if (list.chainId !== chain || list.id !== id || !Array.isArray(members) || members.length > 100 || !Number.isSafeInteger(scannedTo) || typeof complete !== 'boolean')
    throw new Error('The relayer returned a different list of signers.')
  return { members: members.map(m => getAddress(m)), scannedTo, complete }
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

/** The relayer's quote for `tx` from the wallet's Safe; from a team Safe (`team`, its owners and
 * threshold) with no signers named, so the relayer counts the threshold's costliest set
 * (relayer/src/quote.ts, signersFor), this wallet's signer there by the key at `row`. Where the
 * Safe's ETH doesn't cover what `tx` sends and the fee, whether the relayer refuses the quote for it
 * or the quote shows it, refused as LowEth, in the shared Safe's words from a team Safe. */
export async function quoteFlat(chain: number, wallet: Pick<FlatAccount, 'safe' | 'owner' | 'registration' | 'balance' | 'row'>, tx: SafeTx,
  team?: Pick<TeamAccount, 'owners' | 'threshold'>): Promise<FlatQuote | undefined> {
  const url = flatRelayUrl()
  if (!url) return
  const { safe, owner, registration } = wallet
  const terms = await request<Terms & { mode?: string }>(url, '/', undefined, 15_000, chain)
  const receiver = getAddress(terms.feeAccount)
  const here = terms.chains.find(c => c.chainId === chain) as (Terms['chains'][number] & { served?: boolean }) | undefined
  if (receiver === zeroAddress || !here || here.currencies.ETH !== null || (terms.mode === 'testnet' && here.served !== true)) {
    const away = new Error(flatTestnets() ? `The relayer doesn’t take payments on ${flatNetworkName(chain)} right now.` : 'The local relayer does not serve this chain in ETH.')
    unanswered.add(away)
    throw away
  }
  const q = await request<Quote>(url, '/quote', {
    chainId: chain, safe, to: tx.to, value: tx.value.toString(), data: tx.data, operation: tx.operation,
    nonce: tx.nonce.toString(), currency: 'ETH',
    // which of this wallet's keys signs: the key's type sets the gas
    rows: { [owner]: String(wallet.row ?? DEVICE) },
  }).catch((e: unknown) => { throw relayerLowEth(e) ? new LowEth(wallet.balance, tx.value, undefined, !!team) : e })
  const signers = team
    ? q.signers.length === Number(team.threshold) && new Set(q.signers).size === q.signers.length &&
      q.signers.every(s => team.owners.some(o => o.address === s))
    : q.signers.length === 1 && q.signers[0] === owner
  if (q.chainId !== chain || q.safe !== safe || q.currency !== 'ETH' || q.token !== null || q.decimals !== 18 ||
      !signers || q.debt !== '0' || !/^0x[0-9a-f]{64}$/.test(q.safeTxHash))
    throw new Error('The relayer quoted a different account or currency, or added setup debt.')
  const quote = {
    url, chain, safe, registration, hash: q.safeTxHash, receiver,
    safeTxGas: uint(q.safeTx.safeTxGas), baseGas: uint(q.safeTx.baseGas), total: uint(q.total),
  }
  const payment = withFlatRefund(tx, quote)
  if (!matches(payment, q.safeTx) || mostPaid(payment) !== quote.total)
    throw new Error('The relayer changed the payment or misreported the refund.')
  if (tx.value + quote.total > wallet.balance) throw new LowEth(wallet.balance, tx.value, quote.total, !!team)
  return quote
}

export type RelayIdentity = Pick<FlatQuote, 'url' | 'chain' | 'safe' | 'hash' | 'registration'>
type Included = { hash: Hex; payment: bigint }

/** On recovery look up the exact SafeTx first. The caller can find an
 * already mined transaction, or authorize resubmission on a confirmed 404. */
/** What the relayed payment's wait ends with when the relayer has not included it by the deadline. The
 * payment stays pending in the wallet (Home's waiting row), so no screen pins this as an error. */
export const STILL_PENDING = 'The transaction is still pending. Check the Safe before trying again.'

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
      rec = await request<RelayedView>(url, `/transactions/${hash}`, undefined, 15_000, chainId)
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
    if (Date.now() >= deadline) throw new Error(STILL_PENDING)
    await new Promise(resolve => setTimeout(resolve, 500))
    rec = await request<RelayedView>(url, `/transactions/${hash}`, undefined, 15_000, chainId)
  }
}
