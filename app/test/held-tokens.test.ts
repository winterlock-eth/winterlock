// The tokens a Safe is known to hold (lib/held-tokens.ts, #76 point 3, #83): the ones seen here,
// kept per Safe, the last seen first, those the app ships with, its registry's and those the chain
// prices (#143), and read from the chain, only those it holds some of; each token under one symbol
// on every screen (#154).

import { IDBFactory } from 'fake-indexeddb'
import { type Address, type PublicClient, createPublicClient, custom, decodeFunctionData, encodeFunctionResult, getAddress, toHex } from 'viem'
import { describe, expect, it } from 'vitest'
import type { Ctx } from '../src/lib/chain'
import { chainById } from '../src/lib/chains'
import { openDb } from '../src/lib/db'
import { REGISTRY_TOKENS_MAX, SEEN_MAX, heldTokens, knownHoldings, knownTokens, knownTokensIn, mergeSeen, noteTokens } from '../src/lib/held-tokens'
import type { Registry } from '../src/lib/erc7730'
import { PRICED, symbolOf } from '../src/lib/prices'
import { tokenLabel } from '../src/lib/balance-changes'
import { tokenInfo } from '../src/lib/flows'
import { ERC20_ABI } from '../src/lib/safe'

const SAFE = getAddress('0x68521c87Cb9B4F5F59316568a0A8b6B14fF46c0B')
const A = getAddress('0x47550C2cC0512C1735C87c339d3D135dd8308cEb')
const B = getAddress('0xfFf9976782d46CC05630D1f6eBAb18b2324d6B14')
const C = getAddress('0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238')
const token = (i: number) => getAddress(`0x${i.toString(16).padStart(40, '0')}`)
/** Ethereum's priced tokens (lib/prices.ts), by symbol. */
const ON_1 = Object.fromEntries(PRICED[1].flatMap((t) => (t.token ? [[t.symbol, t.token]] : []))) as Record<'USDT' | 'USDC' | 'WETH' | 'DAI' | 'WBTC', Address>

/** A ctx on `chain` whose tokens answer as `tokens` gives them, by address in lower case (anything
 * else reverts), and the calls asked of them. */
function chainOf(chain: number, tokens: Record<string, { symbol?: string; decimals?: number; balance: bigint }>) {
  const asked: { to: string; fn: string }[] = []
  const request = async ({ method, params }: { method: string; params?: any }) => {
    if (method === 'eth_chainId') return toHex(chain)
    if (method !== 'eth_call') throw new Error(`no ${method}`)
    const { to, data } = params[0] as { to: Address; data: `0x${string}` }
    const t = tokens[to.toLowerCase()]
    const d = decodeFunctionData({ abi: ERC20_ABI, data })
    asked.push({ to: to.toLowerCase(), fn: d.functionName })
    if (!t) throw Object.assign(new Error('execution reverted'), { code: 3, data: '0x' })
    const v = { symbol: t.symbol, decimals: t.decimals, balanceOf: t.balance }[d.functionName as 'symbol']
    return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName as 'symbol', result: v as never })
  }
  const ctx: Ctx = { chain: chainById(chain), rpcUrl: 'https://rpc.example', client: createPublicClient({ transport: custom({ request }, { retryCount: 0 }) }) as PublicClient }
  return { ctx, asked }
}

describe('the tokens seen', () => {
  it('keeps each once, the last seen first, in checksummed form, and drops what isn’t an address', () => {
    expect(mergeSeen([A, B], [B.toLowerCase() as Address])).toEqual([B, A])
    expect(mergeSeen([], [C, 'nonsense' as Address, C])).toEqual([C])
  })

  it(`keeps at most ${SEEN_MAX}: the oldest go`, () => {
    const many = Array.from({ length: SEEN_MAX + 5 }, (_, i) => token(i + 1))
    const kept = mergeSeen([], many)
    expect(kept).toHaveLength(SEEN_MAX)
    expect(kept[0]).toBe(token(1))
    expect(mergeSeen(kept, [token(99)])[0]).toBe(token(99))
    expect(mergeSeen(kept, [token(99)])).toHaveLength(SEEN_MAX)
  })
})

describe('the tokens the app knows without having seen them', () => {
  it('are the chain’s WETH first, then the tokens its registry describes, each once: not its other contracts', async () => {
    const sepolia = await knownTokens(11155111)
    expect(sepolia[0]).toBe(B)
    // LBTC (transfer, approve) and tBTC (approveAndCall) are tokens to the registry
    expect(sepolia).toContain(getAddress('0x731efa688f3679688cf60a3993b8658138953ed6'))
    expect(sepolia).toContain(getAddress('0x517f2982701695d4e52f1ecfbef3ba31df470161'))
    // Permit2's approve isn't a token's, and Safe's singleton isn't one
    expect(sepolia).not.toContain(getAddress('0x000000000022d473030f116ddee9f6b43ac78ba3'))
    expect(sepolia).not.toContain(getAddress('0x41675c099f32341bf84bfc5382af534df5c7461a'))
    expect(new Set(sepolia).size).toBe(sepolia.length)
    expect(sepolia.length).toBeLessThan(10)
    // a chain without a WETH entry or registry tokens: none
    expect(await knownTokens(999999)).toEqual([])
    expect((await knownTokens(1))[0]).toBe('0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2')
  })

  it(`reads at most ${REGISTRY_TOKENS_MAX} of a registry's tokens on a chain, after its WETH`, () => {
    const erc20 = { metadata: {}, display: { formats: { 'transfer(address to, uint256 amount)': {} } } }
    const many = Array.from({ length: REGISTRY_TOKENS_MAX + 15 }, (_, i) => token(i + 1))
    const reg = {
      source: '',
      commit: '',
      license: '',
      chains: [11155111],
      calldata: Object.fromEntries(many.map((t) => [`11155111:${t.toLowerCase()}`, 0])),
      eip712: {},
      descriptors: [erc20],
    } as unknown as Registry
    const known = knownTokensIn(reg, 11155111)
    expect(known).toHaveLength(REGISTRY_TOKENS_MAX + 1)
    expect(known[0]).toBe(B)
    expect(known.slice(1)).toEqual(many.slice(0, REGISTRY_TOKENS_MAX))
    // no registry: the WETH alone
    expect(knownTokensIn(null, 11155111)).toEqual([B])
  })

  it('end with the tokens the chain prices (#143), after the registry’s, each once: WETH stays first', () => {
    expect(knownTokensIn(null, 1)).toEqual([ON_1.WETH, ON_1.USDT, ON_1.USDC, ON_1.DAI, ON_1.WBTC])
    const erc20 = { metadata: {}, display: { formats: { 'transfer(address to, uint256 amount)': {} } } }
    const reg = { source: '', commit: '', license: '', chains: [1], calldata: { [`1:${A.toLowerCase()}`]: 0, [`1:${ON_1.DAI.toLowerCase()}`]: 0 }, eip712: {}, descriptors: [erc20] } as unknown as Registry
    // DAI where the registry names it, once
    expect(knownTokensIn(reg, 1)).toEqual([ON_1.WETH, A, ON_1.DAI, ON_1.USDT, ON_1.USDC, ON_1.WBTC])
    const [, usdt, usdc, weth, dai, wbtc] = PRICED[42161].map((t) => t.token)
    expect(knownTokensIn(null, 42161)).toEqual([weth, usdt, usdc, dai, wbtc])
    // Base prices USDC and WETH only
    const [, baseUsdc, baseWeth] = PRICED[8453].map((t) => t.token)
    expect(knownTokensIn(null, 8453)).toEqual([baseWeth, baseUsdc])
  })
})

describe('what the Safe holds of them, read from the chain', () => {
  it('lists the tokens it holds some of, with their own symbols, and leaves out the rest and what is shown elsewhere', async () => {
    const tokens: Record<string, { symbol?: string; decimals?: number; balance: bigint }> = {
      [A.toLowerCase()]: { symbol: 'TST', decimals: 6, balance: 100_000_000n },
      [B.toLowerCase()]: { symbol: 'WETH', decimals: 18, balance: 0n },
      [C.toLowerCase()]: { symbol: 'USDC', decimals: 6, balance: 5n },
      [token(7).toLowerCase()]: { symbol: '‮evil', decimals: 18, balance: 1n },
    }
    const { ctx, asked } = chainOf(11155111, tokens)
    const held = await heldTokens(ctx, SAFE, [A, B, C, token(7), token(8)], [C])
    // only a token it holds some of is asked for its symbol and decimals
    const labelled = asked.filter((x) => x.fn !== 'balanceOf').map((x) => x.to)
    expect(new Set(labelled)).toEqual(new Set([A.toLowerCase(), token(7).toLowerCase()]))
    expect(asked.filter((x) => x.fn === 'balanceOf').map((x) => x.to)).not.toContain(C.toLowerCase())
    expect(held).toEqual([
      { token: A, symbol: 'TST', decimals: 6, balance: 100_000_000n },
      // a symbol that isn't plain text isn't shown
      { token: token(7), symbol: 'tokens', decimals: 18, balance: 1n },
    ])
  })
})

describe('what Home and Send list on a mainnet (#143)', () => {
  it('a priced token sent from outside, never seen here, with its contract’s symbol and decimals; not one held at 0, nor the relayer’s USDC', async () => {
    const db = await openDb(new IDBFactory())
    const { ctx, asked } = chainOf(1, {
      [A.toLowerCase()]: { symbol: 'TST', decimals: 6, balance: 7n },
      [ON_1.USDT.toLowerCase()]: { symbol: 'USDT', decimals: 6, balance: 250_000000n },
      [ON_1.USDC.toLowerCase()]: { symbol: 'USDC', decimals: 6, balance: 9n },
      [ON_1.WETH.toLowerCase()]: { symbol: 'WETH', decimals: 18, balance: 0n },
      [ON_1.DAI.toLowerCase()]: { symbol: 'DAI', decimals: 18, balance: 0n },
      [ON_1.WBTC.toLowerCase()]: { symbol: 'WBTC', decimals: 8, balance: 3n },
    })
    await noteTokens(db, 1, SAFE, [A])
    // as Send reads them, the relayer's USDC beside them shown on its own
    const held = await knownHoldings(db, ctx, SAFE, [ON_1.USDC])
    expect(held).toEqual([
      { token: A, symbol: 'TST', decimals: 6, balance: 7n },
      { token: ON_1.USDT, symbol: 'USDT', decimals: 6, balance: 250_000000n },
      { token: ON_1.WBTC, symbol: 'WBTC', decimals: 8, balance: 3n },
    ])
    expect(asked.filter((x) => x.to === ON_1.USDC.toLowerCase())).toEqual([])
    // the symbol and decimals asked of the token's contract, only where it holds some
    const labelled = new Set(asked.filter((x) => x.fn !== 'balanceOf').map((x) => x.to))
    expect(labelled).toEqual(new Set([A, ON_1.USDT, ON_1.WBTC].map((t) => t.toLowerCase())))
  })

  it('a test network reads no price list’s tokens', async () => {
    const db = await openDb(new IDBFactory())
    const { ctx, asked } = chainOf(11155111, {})
    expect(await knownHoldings(db, ctx, SAFE)).toEqual([])
    expect(new Set(asked.map((x) => x.to))).toEqual(new Set(await knownTokens(11155111).then((t) => t.map((x) => x.toLowerCase()))))
  })
})

describe('one symbol for a token on every screen (#154)', () => {
  /** Arbitrum One's priced tokens (lib/prices.ts), by symbol. */
  const ON_42161 = Object.fromEntries(PRICED[42161].flatMap((t) => (t.token ? [[t.symbol, t.token]] : []))) as Record<'USDT' | 'USDC', Address>
  const ODD = token(9)

  it('Arbitrum One’s USDT answers “USD₮0”: Home, Send’s list, its amount unit and its token line all say USDT', async () => {
    expect(getAddress(ON_42161.USDT)).toBe(getAddress('0xFd086bC7CD5C481DCC9C85ebE478A1C0b69FCbB9'))
    const { ctx } = chainOf(42161, {
      [ON_42161.USDT.toLowerCase()]: { symbol: 'USD₮0', decimals: 6, balance: 25_000000n },
      [ON_42161.USDC.toLowerCase()]: { symbol: 'USDC', decimals: 6, balance: 0n },
      [ODD.toLowerCase()]: { symbol: 'USD₮0', decimals: 6, balance: 3n },
    })
    // Home and Send's What list (knownHoldings reads through heldTokens)
    expect(await heldTokens(ctx, SAFE, [ON_42161.USDT, ON_42161.USDC, ODD])).toEqual([
      { token: ON_42161.USDT, symbol: 'USDT', decimals: 6, balance: 25_000000n },
      // a token the chain doesn't price keeps the guard: its symbol isn't plain text
      { token: ODD, symbol: 'tokens', decimals: 6, balance: 3n },
    ])
    // Send's amount unit and "Token contract" line, a transaction's amounts (tokenInfo)
    expect(await tokenInfo(ctx, ON_42161.USDT)).toEqual({ symbol: 'USDT', decimals: 6 })
    // a token the chain doesn't price keeps its own symbol there, as the review shows it (#137)
    expect(await tokenInfo(ctx, ODD)).toEqual({ symbol: 'USD₮0', decimals: 6 })
    // the review's balance changes and Activity, read from the chain (tokenLabel)
    expect(await tokenLabel(ctx, ON_42161.USDT)).toEqual({ symbol: 'USDT', decimals: 6 })
    expect(await tokenLabel(ctx, ODD)).toEqual({ symbol: undefined, decimals: 6 })
  })

  it('a priced token keeps its contract’s own symbol where that is plain text; elsewhere the address is no priced token', () => {
    expect(symbolOf(42161, ON_42161.USDT, 'USDT0')).toBe('USDT0')
    expect(symbolOf(42161, getAddress(ON_42161.USDT), 'USD₮0')).toBe('USDT')
    expect(symbolOf(42161, ON_42161.USDT, undefined)).toBe('USDT')
    // the same address on a chain that doesn't price it, and ETH's place in PRICED (no contract)
    expect(symbolOf(11155111, ON_42161.USDT, 'USD₮0')).toBeUndefined()
    expect(symbolOf(42161, ODD, 'ETH\u200b')).toBeUndefined()
    expect(symbolOf(42161, ODD, 'x'.repeat(17))).toBeUndefined()
  })

  it('a token that doesn’t answer decimals() has no amount to show', async () => {
    const { ctx } = chainOf(42161, { [ODD.toLowerCase()]: { symbol: 'ODD', balance: 0n } })
    await expect(tokenInfo(ctx, ODD)).rejects.toThrow(/decimals/)
  })
})
