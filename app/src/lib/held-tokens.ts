// The tokens a Safe is known to hold, beyond ETH and the relayer's USDC (#76 point 3, #83): the
// ERC-20 tokens the app already knows on the chain, and their balances read from the chain at the
// chain's configured RPC, as the other balances are. The tokens it knows: those this browser has
// seen the Safe deal with (a transfer it signed, a site's request, a transaction in its queue, the
// tokens an estimate saw move), kept per Safe; the ones it ships with (the chain's WETH,
// lib/balance-changes.ts); those its ERC-7730 registry describes as tokens (lib/erc7730.ts); and
// those the chain prices (lib/prices.ts, PRICED: USDT, USDC, WETH, DAI and WBTC on Ethereum and
// Arbitrum One, USDC and WETH on Base). No other service is asked: a token none of these names isn't listed. The Safe's balance of each, and
// its ETH, are read in as few calls as is safe where the chain has Multicall3 (balancesOf). Only a
// token it holds some of needs its symbol and decimals (labelsOf): a token the chain prices has
// PRICED's, which pins them, and is never asked; another is asked once per browser, and its
// contract's answers kept as given (tokenLabels): what each screen shows is decided where it is
// shown (lib/prices.ts, symbolOf). A token's page, Send's chosen token, a permit's tokens, the
// review's estimate and Activity read labels the same way (labelsWith, with the other reads of that
// moment: an amount, a supply, the balances before). Every batch of reads is split by trust
// (readSafely): Multicall3's aggregate3 makes its calls one after another in one eth_call, so what
// one call changes the calls after it read, and a token a site named may move tokens into the Safe
// from its balanceOf or symbol(). The reads of the contracts the app knows (trustedOn) share one
// call; each other contract's reads have a call of their own. Home lists what sortedHoldings reads,
// the tokens hidden and those that look like spam under folds of their own (lib/hidden-tokens.ts,
// #171); Send reads the same, its ETH and the relayer's USDC in the same calls, and offers Home's
// list, so the two offer the same tokens.
//
// Kept in the settings store:
//   seenTokens:<chain>:<safe in lower case>   the tokens' addresses, the last seen first
//   tokenLabels:<chain>                       each token's symbol and decimals as its contract gave
//                                             them, at most LABELS_MAX, the last read first

import { type Address, type Hex, decodeFunctionResult, encodeFunctionData, getAddress, isAddress, multicall3Abi } from 'viem'
import type { Ctx } from './chain'
import { MULTICALL3 } from './chains'
import { putSetting, setting } from './db'
import { type Registry, registry, registryTokens } from './erc7730'
import { type Original, type Place, type TokenChoice, originals, sortHeld, tokenChoice } from './hidden-tokens'
import { WETH, pricedTokens, symbolOf } from './prices'
import { ERC20_ABI } from './safe'

/** How many tokens a Safe keeps: the last seen. */
export const SEEN_MAX = 20

const keyOf = (chain: number, safe: string) => `seenTokens:${chain}:${safe.toLowerCase()}`

/** `seen` with `add` in front, each once, at most SEEN_MAX. */
export function mergeSeen(seen: Address[], add: Address[], max = SEEN_MAX): Address[] {
  const out: Address[] = []
  for (const a of [...add, ...seen]) {
    if (!isAddress(a, { strict: false })) continue
    const t = getAddress(a)
    if (!out.includes(t)) out.push(t)
  }
  return out.slice(0, max)
}

export async function seenTokens(db: IDBDatabase, chain: number, safe: string): Promise<Address[]> {
  return mergeSeen((await setting<Address[]>(db, keyOf(chain, safe))) ?? [], [])
}

/** Keeps that `safe` dealt with `tokens` (nothing is written when none is new and the order holds). */
export async function noteTokens(db: IDBDatabase, chain: number, safe: string, tokens: Address[]): Promise<void> {
  if (!tokens.length) return
  const before = await seenTokens(db, chain, safe)
  const after = mergeSeen(before, tokens)
  if (after.join() !== before.join()) await putSetting(db, keyOf(chain, safe), after)
}

export interface Held {
  token: Address
  symbol: string
  decimals: number
  balance: bigint
  /** the symbol its contract gives, where it isn't plain text and so isn't shown (`symbol` is then
   * "tokens"): kept for the signs of spam (lib/hidden-tokens.ts) */
  own?: string
}

/** A token's symbol and decimals as its contract gives them, each where it answers: the symbol as
 * given, any text (what a screen shows of it is decided there, lib/prices.ts, symbolOf). */
export interface RawLabel {
  symbol?: string
  decimals?: number
}

/** A token's label as every screen shows it, from what its contract gave (`raw`): the symbol by
 * symbolOf's rule, and `own`, the symbol it gave where that isn't shown, not being plain text. */
export function shownLabel(chain: number, token: Address, raw: RawLabel): { symbol?: string; decimals?: number; own?: string } {
  const symbol = symbolOf(chain, token, raw.symbol)
  return { symbol, decimals: raw.decimals, ...(symbol === undefined && raw.symbol !== undefined ? { own: raw.symbol } : {}) }
}

/** A token's symbol and decimals, each if it answers them, the symbol as every screen shows it, and
 * `own`, the symbol its contract gave where it isn't shown, not being plain text (shownLabel): as
 * Home has it, the label kept in `db` where there is one, else read and kept (labelsOf). */
export async function readLabel(ctx: Ctx, token: Address, db: IDBDatabase | null = null): Promise<{ symbol?: string; decimals?: number; own?: string }> {
  return shownLabel(ctx.chain.id, token, (await labelsOf(db, ctx, [token]))[0])
}

/** A read made with others (labelsWith's `also`, balancesOf): its call in Multicall3's aggregate3
 * and how its answer is read, and how it is read on its own where that call isn't made. Its result
 * is undefined where it fails; a read that `must` answer fails the whole with its error. */
export interface Read<T> {
  target: Address
  callData: Hex
  decode: (data: Hex) => T
  alone: () => Promise<T>
  must?: true
}

/** A read on its own (Read): undefined where it fails, unless it must answer. */
const alone = <T>(r: Read<T>): Promise<T | undefined> => (r.must ? r.alone() : r.alone().catch(() => undefined))

/** A view of an ERC-20 token's (ERC20_ABI), as a read (Read). */
function erc20Read<T>(ctx: Ctx, token: Address, functionName: 'symbol' | 'decimals' | 'balanceOf', args: readonly unknown[] = []): Read<T> {
  return {
    target: token,
    callData: encodeFunctionData({ abi: ERC20_ABI, functionName, args } as never),
    decode: (data) => decodeFunctionResult({ abi: ERC20_ABI, functionName, data } as never) as T,
    alone: () => ctx.client.readContract({ address: token, abi: ERC20_ABI, functionName, args } as never) as Promise<T>,
  }
}

const GET_ETH_BALANCE = encodeFunctionData({ abi: multicall3Abi, functionName: 'getEthBalance', args: [MULTICALL3] }).slice(0, 10)

/** What `account` holds of ETH, as a read (Read): Multicall3's getEthBalance, on its own eth_getBalance. */
function ethRead(ctx: Ctx, account: Address): Read<bigint> {
  return {
    target: MULTICALL3,
    callData: encodeFunctionData({ abi: multicall3Abi, functionName: 'getEthBalance', args: [account] }),
    decode: (data) => decodeFunctionResult({ abi: multicall3Abi, functionName: 'getEthBalance', data }),
    alone: () => ctx.client.getBalance({ address: account }),
  }
}

/** The contracts on `chain` whose reads may share a call (readSafely), by address in lower case:
 * the chain's WETH, the tokens it prices (lib/prices.ts, PRICED), the tokens the ERC-7730 registry
 * describes (all of them, not only those read, knownTokensIn) and the relayer's USDC (`usdc`); with
 * them, Multicall3's getEthBalance (readSafely). None of them changes state when read. Any other
 * contract may: a token this browser has seen, or one a site's transaction or permit names. */
export async function trustedOn(chain: number, usdc: Address | null = null): Promise<Set<string>> {
  const reg = await registry().catch(() => null)
  const known = [...(WETH[chain] ? [WETH[chain]] : []), ...pricedTokens(chain).flatMap((p) => (p.token ? [p.token] : [])), ...(reg ? registryTokens(reg, chain) : []), ...(usdc ? [usdc] : [])]
  return new Set(known.map((t) => t.toLowerCase()))
}

/** Each of `reads`' results, in their order (undefined where one fails; a read that must answer
 * throws its error), in as few calls as is safe. Multicall3's aggregate3 makes its calls one after
 * another with CALL in one eth_call, so a call that changes state (a token whose balanceOf or
 * symbol() moves another token into the Safe) changes what every later call in it reads. So: the
 * reads of the contracts in `trusted` (trustedOn; Multicall3's only for getEthBalance) in one
 * aggregate3, and the reads of each other contract in an aggregate3 of their own (a token's label
 * and its balance together: it can say anything of itself anyway), never with another contract's.
 * A call of one read is that read on its own. Where the chain has no Multicall3, or a call fails,
 * that call's reads one by one. `batched`, per read: it was answered in an aggregate3, so a call of
 * it that failed is its contract's own failure. */
async function readSafely(ctx: Ctx, trusted: Set<string>, reads: Read<unknown>[]): Promise<{ results: unknown[]; batched: boolean[] }> {
  const groups = new Map<string, number[]>()
  reads.forEach((r, i) => {
    const t = r.target.toLowerCase()
    const key = (t === MULTICALL3.toLowerCase() ? r.callData.startsWith(GET_ETH_BALANCE) : trusted.has(t)) ? 'trusted' : t
    groups.set(key, [...(groups.get(key) ?? []), i])
  })
  const results: unknown[] = reads.map(() => undefined)
  const batched = reads.map(() => false)
  await Promise.all(
    [...groups.values()].map(async (each) => {
      const got = await aggregate(ctx, each.map((i) => reads[i]))
      if (got) each.forEach((i, j) => ((results[i] = got[j]), (batched[i] = true)))
      else (await Promise.all(each.map((i) => alone(reads[i])))).forEach((r, j) => (results[each[j]] = r))
    }),
  )
  return { results, batched }
}

/** `reads` in one Multicall3 aggregate3, each allowed to fail on its own unless it must answer:
 * their results in their order, undefined where one failed or gave no answer of its type (an
 * address without code answers nothing). Null where the chain has no Multicall3, there is only one
 * read, or the call fails or a read that must answer gave nothing: then they are read one by one. */
async function aggregate(ctx: Ctx, reads: Read<unknown>[]): Promise<unknown[] | null> {
  if (!ctx.chain.multicall3 || reads.length < 2) return null
  try {
    const out = await ctx.client.readContract({
      address: MULTICALL3,
      abi: multicall3Abi,
      functionName: 'aggregate3',
      args: [reads.map((r) => ({ target: r.target, allowFailure: !r.must, callData: r.callData }))],
    })
    if (out.length !== reads.length) return null
    const results = reads.map((r, i) => {
      try {
        return out[i].success ? r.decode(out[i].returnData) : undefined
      } catch {
        return undefined
      }
    })
    // one that must answer and gave nothing of the type: read on its own, for its error
    return reads.some((r, i) => r.must && results[i] === undefined) ? null : results
  } catch {
    return null
  }
}

/** How many tokens' labels a chain keeps in this browser: the last read. */
export const LABELS_MAX = 200
/** A symbol longer than this isn't kept, its token read again each time: no symbol shown is over 16
 * characters (symbolOf), a spam token's sentence fits, and what is kept stays small. */
export const LABEL_SYMBOL_MAX = 256

const labelsKey = (chain: number) => `tokenLabels:${chain}`

/** A label kept: the token's address in lower case, its symbol as its contract gave it (none where
 * it gave none) and its decimals. */
interface KeptLabel {
  token: string
  symbol?: string
  decimals: number
}

/** The labels this browser keeps for `chain`, by address in lower case; none where they can't be read. */
export async function keptLabels(db: IDBDatabase, chain: number): Promise<Map<string, RawLabel>> {
  const kept = (await setting<KeptLabel[]>(db, labelsKey(chain)).catch(() => undefined)) ?? []
  return new Map(kept.map((k) => [k.token, { ...(k.symbol !== undefined ? { symbol: k.symbol } : {}), decimals: k.decimals }]))
}

/** Keeps the labels `read` on `chain`, the last read first, each token once, at most `max`: only those
 * with decimals (an ERC-20 token's), and a symbol of at most LABEL_SYMBOL_MAX characters or none. */
export async function keepLabels(db: IDBDatabase, chain: number, read: { token: Address; label: RawLabel }[], max = LABELS_MAX): Promise<void> {
  const add: KeptLabel[] = read.flatMap(({ token, label: l }) =>
    l.decimals !== undefined && (l.symbol === undefined || l.symbol.length <= LABEL_SYMBOL_MAX) ? [{ token: token.toLowerCase(), ...(l.symbol !== undefined ? { symbol: l.symbol } : {}), decimals: l.decimals }] : [],
  )
  if (!add.length) return
  const before = (await setting<KeptLabel[]>(db, labelsKey(chain))) ?? []
  const out: KeptLabel[] = []
  for (const k of [...add, ...before]) if (!out.some((o) => o.token === k.token)) out.push(k)
  await putSetting(db, labelsKey(chain), out.slice(0, max))
}

/** The symbol and decimals of each of `tokens` on ctx's chain, in their order, as their contracts
 * give them: a token the chain prices has PRICED's decimals, pinned there, and no symbol of its own
 * (symbolOf shows PRICED's), without a read; another, the label this browser keeps (`db`; null:
 * none kept); the rest read (readSafely: the trusted tokens' in one call, each other's in its own)
 * and kept: what a token answered in an aggregate3, where it gave decimals; read one by one, only
 * where it gave both, as a symbol that failed then may only have been the endpoint's. */
export async function labelsOf(db: IDBDatabase | null, ctx: Ctx, tokens: Address[]): Promise<RawLabel[]> {
  return (await labelsWith(db, ctx, tokens)).labels
}

/** labelsOf, with `also` (Read) read with the labels not kept (readSafely: each contract's reads
 * in the call of the trusted contracts, or in its own): their results in their order, undefined
 * where one failed. */
export async function labelsWith<T = never>(db: IDBDatabase | null, ctx: Ctx, tokens: Address[], also: Read<T>[] = []): Promise<{ labels: RawLabel[]; also: (T | undefined)[] }> {
  const chain = ctx.chain.id
  const priced = new Map(pricedTokens(chain).flatMap((p) => (p.token ? [[p.token.toLowerCase(), { decimals: p.decimals }]] : [])))
  const kept = db ? await keptLabels(db, chain) : new Map<string, RawLabel>()
  const known = (t: Address) => priced.get(t.toLowerCase()) ?? kept.get(t.toLowerCase())
  const asked = [...new Set(tokens.filter((t) => !known(t)).map((t) => getAddress(t)))]
  if (!asked.length && !also.length) return { labels: tokens.map((t) => known(t) ?? {}), also: [] }
  const reads: Read<unknown>[] = [...asked.flatMap((t) => [erc20Read<string>(ctx, t, 'symbol'), erc20Read<number>(ctx, t, 'decimals')]), ...also]
  const { results, batched } = await readSafely(ctx, await trustedOn(chain), reads)
  const labels = asked.map((_, i): RawLabel => {
    const [s, d] = [results[2 * i], results[2 * i + 1]]
    return { ...(typeof s === 'string' ? { symbol: s } : {}), ...(d !== undefined ? { decimals: Number(d) } : {}) }
  })
  const read = new Map(asked.map((t, i) => [t.toLowerCase(), labels[i]]))
  if (db)
    await keepLabels(
      db,
      chain,
      asked.map((token, i) => ({ token, label: labels[i] })).filter(({ label }, i) => batched[2 * i] || label.symbol !== undefined),
    ).catch(() => {})
  return { labels: tokens.map((t) => known(t) ?? read.get(t.toLowerCase()) ?? {}), also: results.slice(asked.length * 2) as (T | undefined)[] }
}

/** What `account` holds now: its ETH (null where it couldn't be read) and its balance of each of
 * `tokens`, in their order, 0 where a token doesn't answer balanceOf. Read as is safe (readSafely):
 * the ETH (Multicall3's getEthBalance) and the trusted tokens' balances (trustedOn, `usdc` the
 * relayer's) in one Multicall3 aggregate3, each other token's in a read of its own. Where the chain
 * has no Multicall3, or that read fails, a read for the ETH and one for each token. `also`: other
 * reads of the same moment (Read), read with them as safely, their results in their order (`also`,
 * where any were asked). */
export async function balancesOf(ctx: Ctx, account: Address, tokens: Address[], usdc: Address | null = null, also: Read<unknown>[] = []): Promise<{ eth: bigint | null; tokens: bigint[]; also?: unknown[] }> {
  const reads = [ethRead(ctx, account), ...tokens.map((t) => erc20Read<bigint>(ctx, t, 'balanceOf', [account])), ...also]
  const { results } = await readSafely(ctx, await trustedOn(ctx.chain.id, usdc), reads as Read<unknown>[])
  const [eth, ...each] = results.slice(0, tokens.length + 1) as (bigint | undefined)[]
  return { eth: eth ?? null, tokens: each.map((b) => b ?? 0n), ...(also.length ? { also: results.slice(tokens.length + 1) } : {}) }
}

/** What `safe` holds of each of `tokens`, read now: only the tokens it holds some of, that answer
 * as ERC-20 tokens, in the order given. `skip`: tokens shown elsewhere already (the relayer's USDC).
 * Only a token it holds some of needs its symbol and decimals (labelsOf, none kept: read each time). */
export async function heldTokens(ctx: Ctx, safe: Address, tokens: Address[], skip: (Address | null | undefined)[] = []): Promise<Held[]> {
  return (await holdings(null, ctx, safe, tokens, skip, null)).held
}

/** heldTokens, the labels kept in `db` (labelsOf), and the Safe's ETH and its balance of `usdc`, a
 * token shown on its own and not listed, read with the balances (balancesOf: in the call of the
 * tokens the app knows, `usdc` among them), as `also` is. */
async function holdings(
  db: IDBDatabase | null,
  ctx: Ctx,
  safe: Address,
  tokens: Address[],
  skip: (Address | null | undefined)[],
  usdc: Address | null,
  also: Read<unknown>[] = [],
): Promise<{ eth: bigint | null; held: Held[]; usdc?: bigint; also: unknown[] }> {
  const asked = tokens.filter((t) => ![...skip, usdc].some((s) => s && s.toLowerCase() === t.toLowerCase()))
  const { eth, tokens: balances, also: read } = await balancesOf(ctx, safe, usdc ? [...asked, usdc] : asked, usdc, also)
  const some = asked.flatMap((token, i) => (balances[i] > 0n ? [{ token, balance: balances[i] }] : []))
  const labels = await labelsOf(db, ctx, some.map((h) => h.token))
  const held = some.flatMap(({ token, balance }, i): Held[] => {
    const info = shownLabel(ctx.chain.id, token, labels[i])
    // the token's symbol as every screen shows it (shownLabel); no decimals: not an ERC-20 token
    return info.decimals !== undefined ? [{ token, symbol: info.symbol ?? 'tokens', decimals: info.decimals, balance, ...(info.own !== undefined ? { own: info.own } : {}) }] : []
  })
  return { eth, held, ...(usdc ? { usdc: balances[asked.length] } : {}), also: read ?? [] }
}

/** How many of the registry's tokens on a chain are read. Each is a balanceOf whenever a wallet's
 * screen or send form opens: one more call in Multicall3's aggregate3 (balancesOf), or a read of
 * its own at the member's RPC on a chain without it, so a registry that grows to list many tokens on
 * one chain mustn't grow that with it, against a public endpoint's limits (Sepolia's lists 5,
 * 2026-12-12). */
export const REGISTRY_TOKENS_MAX = 30

/** The tokens the app knows on `chain` without having seen them, in `reg` (the ERC-7730 registry,
 * or null): the one it ships with (the chain's WETH), then at most REGISTRY_TOKENS_MAX of those the
 * registry describes as tokens, then those the chain prices (lib/prices.ts), each once. */
export function knownTokensIn(reg: Registry | null, chain: number): Address[] {
  const priced = pricedTokens(chain).flatMap((t) => (t.token ? [t.token] : []))
  return mergeSeen([], [...(WETH[chain] ? [WETH[chain]] : []), ...(reg ? registryTokens(reg, chain).slice(0, REGISTRY_TOKENS_MAX) : []), ...priced], Infinity)
}

/** knownTokensIn, with the bundled registry. */
export async function knownTokens(chain: number): Promise<Address[]> {
  return knownTokensIn(await registry().catch(() => null), chain)
}

/** The tokens on `chain` that `reg` (the ERC-7730 registry, or null) names with a ticker, its
 * descriptor's metadata.token (uniBTC and WCT on the mainnets), as originals a spam token's symbol
 * may copy (lib/hidden-tokens.ts). Each is a symbol only: nothing is read. */
export function registryTickers(reg: Registry | null, chain: number): { token: Address; symbol: string }[] {
  if (!reg) return []
  return registryTokens(reg, chain).flatMap((token) => {
    const ticker = reg.descriptors[reg.calldata[`${chain}:${token.toLowerCase()}`]]?.metadata.token?.ticker
    return ticker ? [{ token, symbol: ticker }] : []
  })
}

/** What the app knows on `chain` without a read, with the bundled registry: its tokens
 * (knownTokensIn), and the originals a token's symbol may copy there (lib/hidden-tokens.ts,
 * originals), the relayer's USDC (`usdc`) and the registry's tickers among them. */
export async function knownOn(chain: number, usdc: Address | null = null): Promise<{ known: Address[]; originals: Original[] }> {
  const reg = await registry().catch(() => null)
  return { known: knownTokensIn(reg, chain), originals: originals(chain, usdc, registryTickers(reg, chain)) }
}

/** What `safe` is known to hold, by where Home lists it (lib/hidden-tokens.ts), and the member's
 * choice of tokens to hide and show; `eth`, its ETH, read with the tokens (balancesOf; null
 * where it couldn't be read; Home shows the ETH it reads with the Safe's state, lib/safe-view.ts,
 * safeView); `usdc`, its balance of the relayer's USDC where it was asked (0 where it couldn't
 * be read); `also`, the results of the other reads made with them (sortedHoldings). */
export type Sorted = Record<Place, Held[]> & { choice: TokenChoice; eth?: bigint | null; usdc?: bigint; also?: unknown[] }

/** The tokens `safe` is known to hold now, those seen here first, then those the app knows on the
 * chain (knownOn), read from the chain, by where Home lists them: in its list, hidden, or under
 * "Other tokens" (lib/hidden-tokens.ts, sortHeld). `usdc`: the relayer's USDC, which Home shows on
 * its own, not listed, its balance read with the tokens the app knows; its symbol is an original,
 * as the registry's tickers are (knownOn). `also`: other reads of the same moment (Home's of a Safe
 * on another network, lib/account-networks.ts), read with the balances (balancesOf). */
export async function sortedHoldings(db: IDBDatabase, ctx: Ctx, safe: Address, skip: (Address | null | undefined)[] = [], usdc: Address | null = null, also: Read<unknown>[] = []): Promise<Sorted> {
  const [seen, { known, originals }, choice] = await Promise.all([seenTokens(db, ctx.chain.id, safe), knownOn(ctx.chain.id, usdc), tokenChoice(db, ctx.chain.id, safe)])
  const { eth, held, ...rest } = await holdings(db, ctx, safe, mergeSeen(known, seen, Infinity), skip, usdc, also)
  return { ...sortHeld(ctx.chain.id, held, known, choice, originals), choice, eth, ...rest }
}

/** The tokens in Home's list (sortedHoldings), as Send offers them: none hidden, none that looks
 * like spam unless the member showed it. `usdc`: the relayer's USDC, as sortedHoldings takes it. */
export async function knownHoldings(db: IDBDatabase, ctx: Ctx, safe: Address, skip: (Address | null | undefined)[] = [], usdc: Address | null = null): Promise<Held[]> {
  return (await sortedHoldings(db, ctx, safe, skip, usdc)).main
}
