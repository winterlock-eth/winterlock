// Discover Safe candidates from services and AddedOwner events, then check on-chain membership.
import { type Address, getAddress, isAddress, isAddressEqual, keccak256, pad, toBytes, toHex } from 'viem'
import { joinedSafes } from './safe-list'
import { type Ctx, ctxFor, safeState } from './chain'
import { type ChainConfig, enabledChains } from './chains'
import { type Hex } from './db'
import { queuesAt } from './queues'
import { relayerUrl } from './relayer'
import { type RpcReason, chainTrouble, reverted, rpcReason } from './rpc-errors'
import { READ_WAIT_MS, SAFE_SERVICE, ServiceError } from './service'
import { SAFE_SERVICE_ID, needService } from './services'
import { isSoloSafe, soloSafe } from './solo'

export const ADDED_OWNER = keccak256(toBytes('AddedOwner(address)'))

/** Blocks per eth_getLogs at first, halved down to MIN_SPAN while the endpoint refuses a range,
 * and at most `requests` requests for one search: per chain, for its default endpoint (chains.ts),
 * as measured on 2026-12-11. A member's own endpoint may take more or less; the halving finds out. */
export interface SearchLimits {
  span: bigint
  requests: number
}
const MIN_SPAN = 500n
/** A chain not named below: Sepolia's. */
const SEARCH_DEFAULT: SearchLimits = { span: 50_000n, requests: 40 }
export const SEARCH: Record<number, SearchLimits> = {
  // 12-second blocks: 40 × 50,000 blocks are about 280 days, where the endpoint keeps them
  11155111: SEARCH_DEFAULT,
  // Initial mainnet ranges. The search halves these on an RPC range refusal.
  1: SEARCH_DEFAULT,
  // about 0.31 seconds a block (measured over a million blocks): 50,000 blocks are about 4.3 hours.
  // The official endpoint takes any range with an address and 30,000 blocks without one (AddedOwner's
  // search), so it starts there: 80 × 30,000 blocks are about 8.6 days
  421614: { span: 30_000n, requests: 80 },
  // about 0.25 seconds a block (4 a second): as Arbitrum Sepolia, 80 × 30,000 blocks are about 6.9 days
  42161: { span: 30_000n, requests: 80 },
  // about 0.2 seconds a block (measured over a million blocks, 2026-12-15); the official endpoint
  // takes at most 201 blocks a request, with or without an address, and answered 80 requests in a
  // row: 80 × 200 blocks are about 53 minutes. Safe's Transaction Service serves Base Sepolia, so
  // Find your Safes asks it there as well
  84532: { span: 200n, requests: 80 },
  // not measured on Base itself: it starts at the limit of Base Sepolia's official endpoint, which
  // is below MIN_SPAN, so a refusal stops the search instead of halving
  8453: { span: 200n, requests: 80 },
}
export const searchLimits = (chainId: number): SearchLimits => SEARCH[chainId] ?? SEARCH_DEFAULT
/** At most this many pages of an owner's list of Safes. */
const MAX_PAGES = 20

/** How an address was found. */
export type How = 'relayer' | 'service' | 'added' | 'own'

/** How an address was found, as the result says it. */
export const HOW: Record<How, string> = {
  relayer: 'listed by the relayer',
  service: 'listed by Safe’s service',
  added: 'it added your Winterlock signer',
  own: 'your Winterlock Wallet',
}

export interface Found {
  safe: Address
  how: How[]
  /** whether getOwners lists the owner at the latest block */
  listed: boolean
  /** why it isn't offered, when it isn't */
  problem?: string
  /** already in this browser's list of Safes */
  have: boolean
  /** the member's own Safe (solo.ts) */
  solo: boolean
  /** read at the latest block, where it is a Safe: its owners, threshold and ETH balance (in wei;
   * undefined if the endpoint didn't answer that read) */
  owners?: Address[]
  threshold?: number
  balance?: bigint
}

/** The blocks a log search covered, from the latest block back. */
export interface Searched {
  from: bigint
  to: bigint
  /** it reached block 0 */
  complete: boolean
  /** why it stopped before block 0: the endpoint's refusal as a known reason (an RpcReason,
   * rpc-errors.ts), or with `capped` the number of requests it made */
  stopped?: string
  /** the seconds between the first and last block searched, from their timestamps; undefined where
   * the endpoint didn't give them, or the search reached block 0 */
  seconds?: number
  /** the endpoint took no range at all */
  refused?: boolean
  /** the search stopped at its own limit of requests, not at the endpoint's refusal */
  capped?: boolean
}

export interface ChainResult {
  chain: ChainConfig
  found: Found[]
  /** why this chain gave no answer */
  error?: string
  /** way (b): the two searches */
  added?: Searched
}

export type Step = (label: string) => void

interface RawLog {
  address: Address
  topics: Hex[]
}

/** A refusal as a known reason: the endpoint's own words go to the developer log only. */
function refusal(e: unknown): RpcReason {
  return rpcReason(e)
}

/** The logs matching `filter`, from the latest block back, in ranges the endpoint takes. */
export async function searchBack(ctx: Ctx, filter: { address?: Address; topics: (Hex | null)[] }, head: bigint): Promise<{ logs: RawLog[]; searched: Searched }> {
  const limits = searchLimits(ctx.chain.id)
  const logs: RawLog[] = []
  let span = limits.span
  let end = head
  let lowest = head + 1n
  let stopped: string | undefined
  for (let n = 0; n < limits.requests; n++) {
    const start = end - span + 1n > 0n ? end - span + 1n : 0n
    try {
      const got = (await ctx.client.request({
        method: 'eth_getLogs',
        params: [{ ...(filter.address ? { address: filter.address } : {}), topics: filter.topics, fromBlock: toHex(start), toBlock: toHex(end) }],
      } as never)) as RawLog[]
      logs.push(...got)
      lowest = start
      stopped = undefined
      if (start === 0n) return { logs, searched: { from: 0n, to: head, complete: true } }
      end = start - 1n
    } catch (e) {
      stopped = refusal(e)
      if (span <= MIN_SPAN) break
      span = span / 2n < MIN_SPAN ? MIN_SPAN : span / 2n
    }
  }
  const capped = stopped === undefined
  stopped ??= `${limits.requests} requests`
  return { logs, searched: { from: lowest, to: head, complete: false, stopped, ...(capped ? { capped: true } : {}), ...(lowest > head ? { refused: true } : {}) } }
}

/** A list of Safes by owner in Safe's service's format (GET /v2/owners/{owner}/safes/, answering
 * `{ count, next, previous, results: [{ address }] }`): Safe's service on a chain, or the relayer's
 * queue there. */
export interface OwnersList {
  /** its API's base URL, without a trailing slash */
  base: string
  /** who answers, in messages */
  name: string
  /** its entry in services.ts, asked before every request */
  service: string
}

/** Safe's service's list on a chain it serves. */
export function serviceList(chain: ChainConfig): OwnersList {
  if (!chain.service) throw new Error(`Safe’s Transaction Service doesn’t serve ${chain.name}.`)
  return { base: chain.service, name: SAFE_SERVICE, service: SAFE_SERVICE_ID }
}

/** The enabled chains Safe's service serves: way (a) asks it on these only. */
export const serviceChains = (): ChainConfig[] => enabledChains().filter((c) => !!c.service)

/** The Safes `list` names for `owner`, page after page along its `next` links (only those on the
 * list's own base). */
export async function serviceSafes(db: IDBDatabase, list: OwnersList, owner: Address): Promise<Address[]> {
  const out: Address[] = []
  let url: string | null = `${list.base}/v2/owners/${getAddress(owner)}/safes/?limit=100`
  for (let page = 0; url && page < MAX_PAGES; page++) {
    // asked before every request: the member may switch it off meanwhile
    await needService(db, list.service)
    const signal = AbortSignal.timeout(READ_WAIT_MS)
    const late = () => new Error(`${list.name} didn’t answer within ${READ_WAIT_MS / 1000} seconds.`)
    let res: Response
    try {
      res = await fetch(url, { headers: { Accept: 'application/json' }, signal })
    } catch (e) {
      throw signal.aborted ? late() : new Error(`${list.name} didn’t answer (${(e as Error).message}).`)
    }
    if (res.status !== 200) throw new ServiceError(`${list.name} answered HTTP ${res.status}.`, res.status)
    const j = (await res.json().catch(() => {
      // a list cut off by the time limit is no answer, never something other than a list
      if (signal.aborted) throw late()
      return null
    })) as { next?: string | null; results?: { address?: unknown }[] } | null
    if (!j || !Array.isArray(j.results)) throw new Error(`${list.name} answered something other than a list of Safes.`)
    for (const r of j.results) if (typeof r?.address === 'string' && isAddress(r.address, { strict: false })) out.push(getAddress(r.address))
    url = typeof j.next === 'string' && j.next.startsWith(`${list.base}/`) ? j.next : null
  }
  return out
}

/** Why ownerSafes can't say 'none' on a chain without Safe's service. */
const NO_SAFE_SERVICE = 'Safe’s Transaction Service doesn’t serve it, so only the relayer’s list was asked there.'

/** A found address's problem when it is a Safe whose getOwners doesn't list the owner now. */
const NOT_LISTED = 'It doesn’t list your Winterlock signer now.'
/** ... when its reads revert or return nothing: a contract, but not a Safe. */
const NOT_A_SAFE = 'It doesn’t answer as a Safe does.'

/** Each address checked at the latest block: a Safe whose getOwners lists the owner. */
async function checked(ctx: Ctx, db: IDBDatabase, owner: Address, found: Map<string, How[]>): Promise<Found[]> {
  const have = await joinedSafes(db)
  const out: Found[] = []
  for (const [k, how] of found) {
    const safe = getAddress(k)
    const solo = isSoloSafe(safe, owner)
    const base = { safe, how, solo, have: have.some((s) => s.chain === ctx.chain.id && isAddressEqual(s.safe, safe)) }
    try {
      const st = await safeState(ctx, safe)
      const listed = st.owners.some((o) => isAddressEqual(o, owner))
      const balance = listed ? await ctx.client.getBalance({ address: safe }).catch(() => undefined) : undefined
      out.push({ ...base, listed, ...(listed ? {} : { problem: NOT_LISTED }), owners: st.owners, threshold: st.threshold, ...(balance === undefined ? {} : { balance }) })
    } catch (e) {
      out.push({ ...base, listed: false, problem: reverted(e) ? NOT_A_SAFE : chainTrouble(e) })
    }
  }
  return out
}

const add = (m: Map<string, How[]>, safe: Address, how: How) => {
  const k = safe.toLowerCase()
  const l = m.get(k) ?? []
  if (!l.includes(how)) l.push(how)
  m.set(k, l)
}

/** The relayer's entry in services.ts: it can't be switched off. */
const RELAYER_SERVICE_ID = 'relayer'

/** The relayer's list on a chain: under its queue's base there, as queues.ts finds it (its terms
 * name it). Null where its terms name no queue on the chain: it doesn't serve that chain. */
export async function relayerList(db: IDBDatabase, chain: ChainConfig): Promise<OwnersList | null> {
  const q = await queuesAt(await relayerUrl(db), chain.id, false)
  return q.relayer ? { base: q.relayer.read.base, name: 'The relayer', service: RELAYER_SERVICE_ID } : null
}

/** Why the relayer gave no list, as the result says it. This module's request is well formed (a
 * checksummed owner, a limit of 100), so a 400 is the relayer's refusal of the chain. */
function relayerTrouble(e: unknown, chain: ChainConfig): string {
  if (e instanceof ServiceError) {
    if (e.status === 404) return 'This relayer doesn’t list Safes by signer.'
    if (e.status === 429) return 'The relayer is busy: try again later.'
    if (e.status === 400) return `The relayer doesn’t serve ${chain.name}.`
  }
  return chainTrouble(e)
}

/** Way (r): the relayer named in Settings, per enabled chain (or per chain of `chains`). */
export async function findByRelayer(env: { db: IDBDatabase }, owner: Address, step: Step, chains: ChainConfig[] = enabledChains()): Promise<ChainResult[]> {
  const out: ChainResult[] = []
  for (const chain of chains) {
    try {
      step(`Asking the relayer for ${chain.name}`)
      const list = await relayerList(env.db, chain)
      if (!list) throw new Error(`The relayer doesn’t serve ${chain.name}.`)
      const safes = await serviceSafes(env.db, list, owner)
      step(`Checking each one on ${chain.name}`)
      const m = new Map<string, How[]>()
      for (const s of safes) add(m, s, 'relayer')
      out.push({ chain, found: await checked(await ctxFor(env.db, chain.id), env.db, owner, m) })
    } catch (e) {
      out.push({ chain, found: [], error: relayerTrouble(e, chain) })
    }
  }
  return out
}

/** Way (a): Safe's service, per enabled chain it serves (or per chain of `chains` it serves).
 * Refused (ServiceOff) while it is switched off. */
export async function findByService(env: { db: IDBDatabase }, owner: Address, step: Step, chains: ChainConfig[] = serviceChains()): Promise<ChainResult[]> {
  await needService(env.db, SAFE_SERVICE_ID)
  const out: ChainResult[] = []
  for (const chain of chains.filter((c) => !!c.service)) {
    try {
      step(`Asking Safe’s Transaction Service for ${chain.name}`)
      const safes = await serviceSafes(env.db, serviceList(chain), owner)
      step(`Checking each one on ${chain.name}`)
      const m = new Map<string, How[]>()
      for (const s of safes) add(m, s, 'service')
      out.push({ chain, found: await checked(await ctxFor(env.db, chain.id), env.db, owner, m) })
    } catch (e) {
      out.push({ chain, found: [], error: chainTrouble(e) })
    }
  }
  return out
}

/** The seconds each search covered, from the timestamps of its first and last block (one getBlock
 * each, the last shared): not for a search that reached block 0 or was refused outright, nor where
 * the endpoint doesn't give a block. */
async function timeCovered(ctx: Ctx, head: bigint, searches: Searched[]) {
  const stamps = new Map<bigint, Promise<number | undefined>>()
  const stamp = (n: bigint) => {
    if (!stamps.has(n)) stamps.set(n, ctx.client.getBlock({ blockNumber: n }).then((b) => Number(b.timestamp), () => undefined))
    return stamps.get(n)!
  }
  for (const s of searches) {
    if (s.complete || s.refused) continue
    const [first, last] = await Promise.all([stamp(s.from), stamp(head)])
    if (first !== undefined && last !== undefined && last >= first) s.seconds = last - first
  }
}

/** Way (b): the chain, over the member's RPC endpoint, per enabled chain (or per chain of `chains`). */
export async function findOnChain(env: { db: IDBDatabase }, owner: Address, step: Step, chains: ChainConfig[] = enabledChains()): Promise<ChainResult[]> {
  const out: ChainResult[] = []
  for (const chain of chains) {
    try {
      const ctx = await ctxFor(env.db, chain.id)
      const head = await ctx.client.getBlockNumber({ cacheTime: 0 })
      const m = new Map<string, How[]>()
      step(`Searching ${chain.name} for the Safes that added your Winterlock signer`)
      const added = await searchBack(ctx, { topics: [ADDED_OWNER, pad(owner, { size: 32 }).toLowerCase() as Hex] }, head)
      for (const l of added.logs) if (l.topics[0]?.toLowerCase() === ADDED_OWNER && l.topics[1]?.toLowerCase() === pad(owner, { size: 32 }).toLowerCase()) add(m, getAddress(l.address), 'added')
      const own = soloSafe(owner)
      const code = await ctx.client.getCode({ address: own })
      if (code && code !== '0x') add(m, own, 'own')
      await timeCovered(ctx, head, [added.searched])
      step(`Checking each one on ${chain.name}`)
      out.push({ chain, found: await checked(ctx, env.db, owner, m), added: added.searched })
    } catch (e) {
      out.push({ chain, found: [], error: chainTrouble(e) })
    }
  }
  return out
}

/** The Safes that list `owner` now, as far as the lists by owner know: for the advice after a
 * device refused to relearn because it had signed for the owner its own words make
 * (screens/relearn.tsx). Ways (r) then (a), each Safe checked at the latest block as above; no
 * chain search, which reaches back only some days on public endpoints.
 *   - 'listed': a Safe lists it (Safe's service isn't asked once the relayer's list names one);
 *   - 'none': Safe's service answered on every enabled chain, and no Safe either list names lists it;
 *   - 'failed', with the reasons: Safe's service didn't answer on a chain, or is switched off, or a
 *     Safe a list names couldn't be read, or an enabled chain has no Safe's service (the L2 test
 *     networks). The relayer's list alone doesn't make 'none': it knows only the Safes it served. */
export type OwnerSafes = { kind: 'listed'; safes: { chain: ChainConfig; safe: Address }[] } | { kind: 'none' } | { kind: 'failed'; why: string[] }

export async function ownerSafes(env: { db: IDBDatabase }, owner: Address, step: Step = () => {}): Promise<OwnerSafes> {
  const listed = (rs: ChainResult[]) => rs.flatMap((r) => r.found.filter((f) => f.listed).map((f) => ({ chain: r.chain, safe: f.safe })))
  const unread = (rs: ChainResult[]) => rs.flatMap((r) => r.found.filter((f) => !f.listed && f.problem !== NOT_LISTED).map((f) => `${r.chain.name}: ${f.safe}: ${f.problem}`))
  const byRelayer = await findByRelayer(env, owner, step)
  let safes = listed(byRelayer)
  if (safes.length) return { kind: 'listed', safes }
  let byService: ChainResult[] = []
  const why: string[] = []
  try {
    byService = await findByService(env, owner, step)
  } catch (e) {
    why.push(chainTrouble(e))
  }
  safes = listed(byService)
  if (safes.length) return { kind: 'listed', safes }
  for (const c of enabledChains()) if (!c.service) why.push(`${c.name}: ${NO_SAFE_SERVICE}`)
  why.push(...byService.filter((r) => r.error).map((r) => `${r.chain.name}: ${r.error}`), ...unread(byRelayer), ...unread(byService))
  return why.length ? { kind: 'failed', why } : { kind: 'none' }
}
