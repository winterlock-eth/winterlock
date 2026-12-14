// The tokens a Safe is known to hold (lib/held-tokens.ts, #76 point 3, #83): the ones seen here,
// kept per Safe, the last seen first, those the app ships with, its registry's and those the chain
// prices (#143), and read from the chain, only those it holds some of; each token under one symbol
// on every screen (#154); the balances, ETH's too, in one call per network where it has Multicall3
// (#195).

import { IDBFactory } from 'fake-indexeddb'
import { type Address, type PublicClient, createPublicClient, custom, decodeFunctionData, encodeFunctionResult, getAddress, parseEther, parseUnits, toHex } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { type Ctx, ctxFor } from '../src/lib/chain'
import { MULTICALL3, chainById } from '../src/lib/chains'
import { openDb, putSetting } from '../src/lib/db'
import { REGISTRY_TOKENS_MAX, SEEN_MAX, balancesOf, heldTokens, knownHoldings, knownTokens, knownTokensIn, mergeSeen, noteTokens, sortedHoldings } from '../src/lib/held-tokens'
import type { Registry } from '../src/lib/erc7730'
import { PRICED, symbolOf } from '../src/lib/prices'
import { tokenLabel } from '../src/lib/balance-changes'
import { tokenInfo } from '../src/lib/flows'
import { ERC20_ABI } from '../src/lib/safe'
import { FROST, USDC, USDT, WALLET, WETH as PLAY_WETH, standIns } from '../src/play/world'
import { type CallHandler, ChainStandIn, revert, stubNetwork } from './chain-stand-in'
import { freshDb } from './helpers'

afterEach(() => vi.unstubAllGlobals())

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
    for (const chain of [10, 42161]) {
      const [, usdt, usdc, weth, dai, wbtc] = PRICED[chain].map((t) => t.token)
      expect(knownTokensIn(null, chain)).toEqual([weth, usdt, usdc, dai, wbtc])
    }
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
      // a symbol that isn't plain text isn't shown; it is kept for the signs of spam (#171)
      { token: token(7), symbol: 'tokens', decimals: 18, balance: 1n, own: '‮evil' },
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
      { token: ODD, symbol: 'tokens', decimals: 6, balance: 3n, own: 'USD₮0' },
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

describe('one read per network for the balances (#195)', () => {
  /** An ERC-20 token's reads, with its balance; any other call reverts. */
  const erc20 =
    (balance: bigint, symbol: string, decimals: number): CallHandler =>
    (data) => {
      const d = decodeFunctionData({ abi: ERC20_ABI, data })
      const result = ({ balanceOf: balance, symbol, decimals } as Record<string, unknown>)[d.functionName]
      if (result === undefined) throw revert()
      return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result } as never)
    }
  /** The tokens of an account with 5 known tokens: it holds the first, third and fifth. */
  const FIVE = [token(11), token(12), token(13), token(14), token(15)]
  const HELD = [
    { token: FIVE[0], symbol: 'ONE', decimals: 18, balance: parseEther('2') },
    { token: FIVE[2], symbol: 'THREE', decimals: 6, balance: parseUnits('250', 6) },
    { token: FIVE[4], symbol: 'FIVE', decimals: 8, balance: 3n },
  ]
  /** A chain (Sepolia, as the play page's) where SAFE holds 1.5 ETH and HELD of FIVE. */
  function fiveTokens(o: { canonical?: boolean } = {}) {
    const chain = new ChainStandIn(o)
    chain.setBalance(SAFE, parseEther('1.5'))
    FIVE.forEach((t, i) => {
      const h = HELD.find((x) => x.token === t)
      chain.setContract(t, erc20(h?.balance ?? 0n, h?.symbol ?? `T${i}`, h?.decimals ?? 18))
    })
    return chain
  }
  /** The chain's reads of balances: each eth_call (to whom) and eth_getBalance. */
  const reads = (chain: ChainStandIn) => chain.asked.flatMap((a) => (a.method === 'eth_getBalance' ? ['eth_getBalance'] : a.method === 'eth_call' ? [`eth_call ${getAddress(a.params[0].to)}`] : []))
  /** The chain's config with no Multicall3 (a chain added without it). */
  const without = (ctx: Ctx): Ctx => ({ ...ctx, chain: { ...ctx.chain, multicall3: undefined } })

  it('names Multicall3 on every network the app knows', () => {
    for (const id of [11155111, 421614, 11155420, 1, 10, 42161]) expect(chainById(id).multicall3).toBe(true)
  })

  it('reads the ETH and every token’s balance in one call, in their order, the same as one by one', async () => {
    const chain = fiveTokens()
    const got = await balancesOf(chain.ctx(), SAFE, FIVE)
    expect(got).toEqual({ eth: parseEther('1.5'), tokens: [parseEther('2'), 0n, parseUnits('250', 6), 0n, 3n] })
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`])
    // the reads one by one give the same
    const apart = fiveTokens()
    expect(await balancesOf(without(apart.ctx()), SAFE, FIVE)).toEqual(got)
    expect(reads(apart)).toEqual(['eth_getBalance', ...FIVE.map((t) => `eth_call ${t}`)])
    // what Home lists: the same tokens, in the same order, the labels of those held only
    const batched = fiveTokens()
    expect(await heldTokens(batched.ctx(), SAFE, FIVE)).toEqual(HELD)
    expect(await heldTokens(without(fiveTokens().ctx()), SAFE, FIVE)).toEqual(HELD)
    expect(reads(batched)).toEqual([`eth_call ${MULTICALL3}`, ...HELD.flatMap((h) => [`eth_call ${h.token}`, `eth_call ${h.token}`])])
  })

  it('one token that fails doesn’t fail the others: it counts as 0 and isn’t listed', async () => {
    const chain = fiveTokens()
    // one reverts, one has no code, one answers something that isn't a balance
    chain.setContract(FIVE[0], () => {
      throw revert()
    })
    chain.setContract(FIVE[3], () => '0x01')
    const nothing = token(16)
    const got = await balancesOf(chain.ctx(), SAFE, [...FIVE, nothing])
    expect(got).toEqual({ eth: parseEther('1.5'), tokens: [0n, 0n, parseUnits('250', 6), 0n, 3n, 0n] })
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`])
    expect(await heldTokens(chain.ctx(), SAFE, [...FIVE, nothing])).toEqual(HELD.slice(1))
  })

  it('reads one by one where the chain has no Multicall3, or its call fails: the same results', async () => {
    const want = { eth: parseEther('1.5'), tokens: [parseEther('2'), 0n, parseUnits('250', 6), 0n, 3n] }
    // the config names none: not asked
    const unnamed = fiveTokens()
    expect(await balancesOf(without(unnamed.ctx()), SAFE, FIVE)).toEqual(want)
    expect(reads(unnamed)).not.toContain(`eth_call ${MULTICALL3}`)
    // nothing at its address (an RPC of another chain's copy, say): asked once, then one by one
    const none = fiveTokens({ canonical: false })
    expect(await balancesOf(none.ctx(), SAFE, FIVE)).toEqual(want)
    expect(reads(none)).toEqual([`eth_call ${MULTICALL3}`, 'eth_getBalance', ...FIVE.map((t) => `eth_call ${t}`)])
    // the call fails at the RPC
    const failing = fiveTokens()
    failing.fail('eth_call', 'too much', (p) => getAddress(p[0].to) === MULTICALL3)
    expect(await balancesOf(failing.ctx(), SAFE, FIVE)).toEqual(want)
    expect(await heldTokens(failing.ctx(), SAFE, FIVE)).toEqual(HELD)
    // one by one, an ETH that can't be read is null, a token's balance 0
    const down = fiveTokens({ canonical: false })
    down.fail('eth_getBalance')
    down.fail('eth_call', 'down', (p) => getAddress(p[0].to) === FIVE[2])
    expect(await balancesOf(down.ctx(), SAFE, FIVE)).toEqual({ eth: null, tokens: [parseEther('2'), 0n, 0n, 0n, 3n] })
  })

  it('a refresh for an account with 5 known tokens, through the app’s own client: 1 read where there were 6', async () => {
    const chain = fiveTokens()
    stubNetwork(chain)
    const { db } = await freshDb()
    await putSetting(db, `rpc:${chain.id}`, chain.rpcUrl)
    const ctx = await ctxFor(db, chain.id)
    const count = async (c: Ctx) => {
      chain.asked.length = 0
      const got = await balancesOf(c, SAFE, FIVE)
      expect(got.eth).toBe(parseEther('1.5'))
      return reads(chain).length
    }
    // before: the ETH and each token on its own
    expect(await count(without(ctx))).toBe(6)
    // now: one aggregate3
    expect(await count(ctx)).toBe(1)
    // Home's read (sortedHoldings): one call for the balances, ETH's with them, then each held
    // token's symbol and decimals
    chain.asked.length = 0
    const s = await sortedHoldings(db, ctx, SAFE)
    expect(s.eth).toBe(parseEther('1.5'))
    expect(reads(chain).filter((r) => r === `eth_call ${MULTICALL3}`)).toHaveLength(1)
    expect(reads(chain)).not.toContain('eth_getBalance')
  })

  it('the play page’s chain answers it: the wallet’s ETH and tokens in one call', async () => {
    const w = standIns()
    const ctx = w.chain.ctx()
    w.chain.asked.length = 0
    expect(await balancesOf(ctx, WALLET, [USDC, PLAY_WETH, USDT, FROST])).toEqual({ eth: parseEther('0.3'), tokens: [parseUnits('120', 6), parseEther('0.05'), 0n, 0n] })
    expect(reads(w.chain)).toEqual([`eth_call ${MULTICALL3}`])
  })
})
