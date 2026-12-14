// The tokens a Safe is known to hold, beyond ETH and the relayer's USDC (#76 point 3, #83): the
// ERC-20 tokens the app already knows on the chain, and their balances read from the chain at the
// chain's configured RPC, as the other balances are. The tokens it knows: those this browser has
// seen the Safe deal with (a transfer it signed, a site's request, a transaction in its queue, the
// tokens an estimate saw move), kept per Safe; the ones it ships with (the chain's WETH,
// lib/balance-changes.ts); those its ERC-7730 registry describes as tokens (lib/erc7730.ts); and
// those the chain prices (lib/prices.ts, PRICED: on a mainnet USDT, USDC, WETH, DAI and WBTC). No
// other service is asked: a token none of these names isn't listed. The Safe's balance of each, and
// its ETH, are read in one call where the chain has Multicall3 (balancesOf); only a token it holds
// some of is asked for its symbol and decimals. Home lists what
// sortedHoldings reads, the tokens hidden and those that look like spam under folds of their own
// (lib/hidden-tokens.ts, #171); Send offers Home's list (knownHoldings), so the two offer the same
// tokens.
//
// Kept in the settings store:
//   seenTokens:<chain>:<safe in lower case>   the tokens' addresses, the last seen first

import { type Address, decodeFunctionResult, encodeFunctionData, getAddress, isAddress, multicall3Abi } from 'viem'
import type { Ctx } from './chain'
import { MULTICALL3 } from './chains'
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

/** What `account` holds now: its ETH (null where it couldn't be read) and its balance of each of
 * `tokens`, in their order, 0 where a token doesn't answer balanceOf. One read where the chain has
 * Multicall3: its aggregate3, with getEthBalance and each token's balanceOf, each token's allowed
 * to fail on its own. Where the chain hasn't, or that read fails, a read for the ETH and one for
 * each token, as before. */
export async function balancesOf(ctx: Ctx, account: Address, tokens: Address[]): Promise<{ eth: bigint | null; tokens: bigint[] }> {
  const balanceOf = encodeFunctionData({ abi: ERC20_ABI, functionName: 'balanceOf', args: [account] })
  if (ctx.chain.multicall3) {
    try {
      const [eth, ...each] = await ctx.client.readContract({
        address: MULTICALL3,
        abi: multicall3Abi,
        functionName: 'aggregate3',
        args: [
          [
            { target: MULTICALL3, allowFailure: false, callData: encodeFunctionData({ abi: multicall3Abi, functionName: 'getEthBalance', args: [account] }) },
            ...tokens.map((target) => ({ target, allowFailure: true, callData: balanceOf })),
          ],
        ],
      })
      if (each.length !== tokens.length) throw new Error('aggregate3 gave another number of results')
      // a call that failed, or gave no balance (an address without code answers nothing), is 0
      const balance = (r: { success: boolean; returnData: `0x${string}` }) => {
        try {
          return r.success ? decodeFunctionResult({ abi: ERC20_ABI, functionName: 'balanceOf', data: r.returnData }) : 0n
        } catch {
          return 0n
        }
      }
      return { eth: decodeFunctionResult({ abi: multicall3Abi, functionName: 'getEthBalance', data: eth.returnData }), tokens: each.map(balance) }
    } catch {
      /* read one by one */
    }
  }
  const [eth, ...each] = await Promise.all([
    ctx.client.getBalance({ address: account }).catch(() => null),
    ...tokens.map((token) => ctx.client.readContract({ address: token, abi: ERC20_ABI, functionName: 'balanceOf', args: [account] }).catch(() => 0n)),
  ])
  return { eth, tokens: each }
}

/** What `safe` holds of each of `tokens`, read now: only the tokens it holds some of, that answer
 * as ERC-20 tokens, in the order given. `skip`: tokens shown elsewhere already (the relayer's USDC).
 * Only a token it holds some of is asked for its symbol and decimals. */
export async function heldTokens(ctx: Ctx, safe: Address, tokens: Address[], skip: (Address | null | undefined)[] = []): Promise<Held[]> {
  return (await holdings(ctx, safe, tokens, skip)).held
}

/** heldTokens, and the Safe's ETH, read in the same call (balancesOf). */
async function holdings(ctx: Ctx, safe: Address, tokens: Address[], skip: (Address | null | undefined)[]): Promise<{ eth: bigint | null; held: Held[] }> {
  const asked = tokens.filter((t) => !skip.some((s) => s && s.toLowerCase() === t.toLowerCase()))
  const { eth, tokens: balances } = await balancesOf(ctx, safe, asked)
  const out = await Promise.all(
    asked.map(async (token, i): Promise<Held | null> => {
      const balance = balances[i]
      if (!(balance > 0n)) return null
      const info = await readLabel(ctx, token)
      // the token's symbol as every screen shows it (readLabel); no decimals: not an ERC-20 token
      return info.decimals !== undefined ? { token, symbol: info.symbol ?? 'tokens', decimals: info.decimals, balance, ...(info.own !== undefined ? { own: info.own } : {}) } : null
    }),
  )
  return { eth, held: out.filter((h): h is Held => h !== null) }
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

/** What `safe` is known to hold, by where Home lists it (lib/hidden-tokens.ts), and the member's
 * choice of tokens to hide and show; `eth`, its ETH, read in the same call as the tokens (null
 * where it couldn't be read; Home shows the ETH it reads with the Safe's state, lib/admin-flows.ts,
 * adminSafeView). */
export type Sorted = Record<Place, Held[]> & { choice: TokenChoice; eth?: bigint | null }

/** The tokens `safe` is known to hold now, those seen here first, then those the app knows on the
 * chain (knownTokens), read from the chain, by where Home lists them: in its list, hidden, or
 * under "Other tokens" (lib/hidden-tokens.ts, sortHeld). */
export async function sortedHoldings(db: IDBDatabase, ctx: Ctx, safe: Address, skip: (Address | null | undefined)[] = []): Promise<Sorted> {
  const [seen, known, choice] = await Promise.all([seenTokens(db, ctx.chain.id, safe), knownTokens(ctx.chain.id), tokenChoice(db, ctx.chain.id, safe)])
  const { eth, held } = await holdings(ctx, safe, mergeSeen(known, seen, Infinity), skip)
  return { ...sortHeld(ctx.chain.id, held, known, choice), choice, eth }
}

/** The tokens in Home's list (sortedHoldings), as Send offers them: none hidden, none that looks
 * like spam unless the member showed it. */
export async function knownHoldings(db: IDBDatabase, ctx: Ctx, safe: Address, skip: (Address | null | undefined)[] = []): Promise<Held[]> {
  return (await sortedHoldings(db, ctx, safe, skip)).main
}
