// The tokens a Safe is known to hold, beyond ETH and the relayer's USDC (#76 point 3, #83): the
// ERC-20 tokens the app already knows on the chain, and their balances read from the chain at the
// chain's configured RPC, as the other balances are. The tokens it knows: those this browser has
// seen the Safe deal with (a transfer it signed, a site's request, a transaction in its queue, the
// tokens an estimate saw move), kept per Safe; the ones it ships with (the chain's WETH,
// lib/balance-changes.ts); those its ERC-7730 registry describes as tokens (lib/erc7730.ts); and
// those the chain prices (lib/prices.ts, PRICED: on a mainnet USDT, USDC, WETH, DAI and WBTC). No
// other service is asked: a token none of these names isn't listed. Each is asked for the Safe's
// balance; only one it holds some of is asked for its symbol and decimals. Home lists what
// sortedHoldings reads, the tokens hidden and those that look like spam under folds of their own
// (lib/hidden-tokens.ts, #171); Send offers Home's list (knownHoldings), so the two offer the same
// tokens.
//
// Kept in the settings store:
//   seenTokens:<chain>:<safe in lower case>   the tokens' addresses, the last seen first

import { type Address, getAddress, isAddress } from 'viem'
import type { Ctx } from './chain'
import { putSetting, setting } from './db'
import { WETH } from './balance-changes'
import { type Registry, registry, registryTokens } from './erc7730'
import { type Place, type TokenChoice, sortHeld, tokenChoice } from './hidden-tokens'
import { pricedTokens, symbolOf } from './prices'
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

/** A token's symbol and decimals, each if it answers them, the symbol as every screen shows it
 * (lib/balance-changes.ts, tokenLabel: the same two reads), and `own`, the symbol its contract gave
 * where it isn't shown, not being plain text (lib/prices.ts, symbolOf). */
export async function readLabel(ctx: Ctx, token: Address): Promise<{ symbol?: string; decimals?: number; own?: string }> {
  const [own, decimals] = await Promise.all([
    ctx.client.readContract({ address: token, abi: ERC20_ABI, functionName: 'symbol' }).catch(() => undefined),
    ctx.client.readContract({ address: token, abi: ERC20_ABI, functionName: 'decimals' }).catch(() => undefined),
  ])
  const symbol = symbolOf(ctx.chain.id, token, own)
  return { symbol, decimals: decimals === undefined ? undefined : Number(decimals), ...(symbol === undefined && typeof own === 'string' ? { own } : {}) }
}

/** What `safe` holds of each of `tokens`, read now: only the tokens it holds some of, that answer
 * as ERC-20 tokens, in the order given. `skip`: tokens shown elsewhere already (the relayer's USDC).
 * Only a token it holds some of is asked for its symbol and decimals. */
export async function heldTokens(ctx: Ctx, safe: Address, tokens: Address[], skip: (Address | null | undefined)[] = []): Promise<Held[]> {
  const asked = tokens.filter((t) => !skip.some((s) => s && s.toLowerCase() === t.toLowerCase()))
  const balances = await Promise.all(asked.map((token) => ctx.client.readContract({ address: token, abi: ERC20_ABI, functionName: 'balanceOf', args: [safe] }).catch(() => 0n)))
  const out = await Promise.all(
    asked.map(async (token, i): Promise<Held | null> => {
      const balance = balances[i]
      if (!(balance > 0n)) return null
      const info = await readLabel(ctx, token)
      // the token's symbol as every screen shows it (readLabel); no decimals: not an ERC-20 token
      return info.decimals !== undefined ? { token, symbol: info.symbol ?? 'tokens', decimals: info.decimals, balance, ...(info.own !== undefined ? { own: info.own } : {}) } : null
    }),
  )
  return out.filter((h): h is Held => h !== null)
}

/** How many of the registry's tokens on a chain are read. Each costs a balanceOf at the member's RPC
 * whenever a wallet's screen or send form opens, so a registry that grows to list many tokens on
 * one chain mustn't grow that with it, against a public endpoint's rate limit (Sepolia's lists 5,
 * 2026-12-12). The chains' configs name no Multicall3 to read them in one call. */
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

/** What `safe` is known to hold, by where Home lists it (lib/hidden-tokens.ts), and the member's
 * choice of tokens to hide and show. */
export type Sorted = Record<Place, Held[]> & { choice: TokenChoice }

/** The tokens `safe` is known to hold now, those seen here first, then those the app knows on the
 * chain (knownTokens), read from the chain, by where Home lists them: in its list, hidden, or
 * under "Other tokens" (lib/hidden-tokens.ts, sortHeld). */
export async function sortedHoldings(db: IDBDatabase, ctx: Ctx, safe: Address, skip: (Address | null | undefined)[] = []): Promise<Sorted> {
  const [seen, known, choice] = await Promise.all([seenTokens(db, ctx.chain.id, safe), knownTokens(ctx.chain.id), tokenChoice(db, ctx.chain.id, safe)])
  const held = await heldTokens(ctx, safe, mergeSeen(known, seen, Infinity), skip)
  return { ...sortHeld(ctx.chain.id, held, known, choice), choice }
}

/** The tokens in Home's list (sortedHoldings), as Send offers them: none hidden, none that looks
 * like spam unless the member showed it. */
export async function knownHoldings(db: IDBDatabase, ctx: Ctx, safe: Address, skip: (Address | null | undefined)[] = []): Promise<Held[]> {
  return (await sortedHoldings(db, ctx, safe, skip)).main
}
