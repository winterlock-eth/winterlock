// The tokens a Safe is known to hold (lib/held-tokens.ts, #76 point 3, #83): the ones seen here,
// kept per Safe, the last seen first, those the app ships with, its registry's and those the chain
// prices (#143), and read from the chain, only those it holds some of; each token under one symbol
// on every screen (#154); the balances, ETH's too, in one call per network where it has Multicall3
// (#195).

import { IDBFactory } from 'fake-indexeddb'
import { type Address, type Hex, type PublicClient, createPublicClient, custom, decodeFunctionData, encodeFunctionData, encodeFunctionResult, getAddress, multicall3Abi, pad, parseAbi, parseEther, parseUnits, stringToHex, toHex } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { type Ctx, ctxFor } from '../src/lib/chain'
import { MULTICALL3, chainById } from '../src/lib/chains'
import { openDb, putSetting, setting } from '../src/lib/db'
import {
  LABELS_MAX,
  LABEL_SYMBOL_MAX,
  REGISTRY_TOKENS_MAX,
  SEEN_MAX,
  balancesOf,
  heldTokens,
  keepLabels,
  keptLabels,
  knownHoldings,
  knownTokens,
  knownTokensIn,
  labelsOf,
  labelsWith,
  mergeSeen,
  noteTokens,
  readLabel,
  sortedHoldings,
} from '../src/lib/held-tokens'
import type { Registry } from '../src/lib/erc7730'
import { PRICED, symbolOf } from '../src/lib/prices'
import { balanceRead, estimate, supplyRead, tokenLabels } from '../src/lib/balance-changes'
import { tokenInfo, tokenInfos } from '../src/lib/flows'
import { ERC20_ABI, safeTx } from '../src/lib/safe'
import { readPermit } from '../src/screens/approvals'
import { readToken } from '../src/screens/token'
import { FROST, USDC, USDT, WALLET, WETH as PLAY_WETH, standIns } from '../src/play/world'
import { type CallHandler, ChainStandIn, hostileToken, revert, stubNetwork } from './chain-stand-in'
import { freshDb } from './helpers'

afterEach(() => vi.unstubAllGlobals())

const SAFE = getAddress('0x68521c87Cb9B4F5F59316568a0A8b6B14fF46c0B')
const A = getAddress('0x47550C2cC0512C1735C87c339d3D135dd8308cEb')
const B = getAddress('0xfFf9976782d46CC05630D1f6eBAb18b2324d6B14')
const C = getAddress('0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238')
const token = (i: number) => getAddress(`0x${i.toString(16).padStart(40, '0')}`)
/** The tokens the app knows on Sepolia without having seen them, but its WETH: the registry's 5
 * (knownTokens). Their reads share one call; a token it has only seen has a call of its own (#195). */
const SEPOLIA_KNOWN = ['0x3325428adB409c239E88ca472F50b0efe00E98B4', '0xfF6cF0Ca6d7a30a60539AcD4bB20B3df84EA0644', '0x02D9876A21AF7545f8632C3af76eC90b5ad4b66D', '0x731eFa688F3679688cf60A3993b8658138953ED6', '0x517f2982701695D4E52f1ECFBEf3ba31Df470161'] as Address[]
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
      // a symbol that isn't plain text isn't shown; it is kept for the signs of spam (#171)
      { token: token(7), symbol: 'tokens', decimals: 18, balance: 1n, own: '‮evil' },
    ])
  })
})

describe('what Home and Send list on a mainnet (#143)', () => {
  it('a priced token sent from outside, never seen here, with the symbol and decimals PRICED pins, its contract not asked; not one held at 0, nor the relayer’s USDC', async () => {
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
    // the symbol and decimals asked of the token's contract, only where it holds some and the chain
    // doesn't price it (#195)
    const labelled = new Set(asked.filter((x) => x.fn !== 'balanceOf').map((x) => x.to))
    expect(labelled).toEqual(new Set([A.toLowerCase()]))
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
    // the review's balance changes and Activity, read from the chain (tokenLabels)
    expect(await tokenLabels(null, ctx, [ON_42161.USDT, ODD])).toEqual([
      { symbol: 'USDT', decimals: 6 },
      { symbol: undefined, decimals: 6 },
    ])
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
  /** The tokens of an account with 5 known tokens (the registry's on Sepolia): it holds the first,
   * third and fifth. */
  const FIVE = SEPOLIA_KNOWN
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

  it('names Multicall3 on every network the app knows', async () => {
    for (const id of [11155111, 421614, 84532, 1, 42161, 8453]) expect(chainById(id).multicall3).toBe(true)
    expect(await knownTokens(11155111)).toEqual([PLAY_WETH, ...SEPOLIA_KNOWN])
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
    // what Home lists: the same tokens, in the same order, the labels of those held only, in a
    // second call; one by one, two reads for each
    const batched = fiveTokens()
    expect(await heldTokens(batched.ctx(), SAFE, FIVE)).toEqual(HELD)
    expect(reads(batched)).toEqual([`eth_call ${MULTICALL3}`, `eth_call ${MULTICALL3}`])
    const apart2 = fiveTokens()
    expect(await heldTokens(without(apart2.ctx()), SAFE, FIVE)).toEqual(HELD)
    expect(reads(apart2)).toEqual(['eth_getBalance', ...FIVE.map((t) => `eth_call ${t}`), ...HELD.flatMap((h) => [`eth_call ${h.token}`, `eth_call ${h.token}`])])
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
    // the one the app doesn't know: a read of its own
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`, `eth_call ${nothing}`])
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
    // Home's read (sortedHoldings): one call for the balances, ETH's with them, then one for the
    // held tokens' symbols and decimals
    chain.asked.length = 0
    const s = await sortedHoldings(db, ctx, SAFE)
    expect(s.eth).toBe(parseEther('1.5'))
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`, `eth_call ${MULTICALL3}`])
  })

  it('the play page’s chain answers it: the wallet’s ETH, WETH and the relayer’s USDC in one call, each token it has only seen in a read of its own', async () => {
    const w = standIns()
    const ctx = w.chain.ctx()
    w.chain.asked.length = 0
    expect(await balancesOf(ctx, WALLET, [USDC, PLAY_WETH, USDT, FROST], USDC)).toEqual({ eth: parseEther('0.3'), tokens: [parseUnits('120', 6), parseEther('0.05'), 0n, 0n] })
    expect(reads(w.chain)).toEqual([`eth_call ${MULTICALL3}`, `eth_call ${USDT}`, `eth_call ${FROST}`])
  })
})

describe('a token’s label read once per browser (#195)', () => {
  /** An ERC-20 token's reads, with its balance; any other call reverts. */
  const erc20 =
    (balance: bigint, symbol: string, decimals: number): CallHandler =>
    (data) => {
      const d = decodeFunctionData({ abi: ERC20_ABI, data })
      const result = ({ balanceOf: balance, symbol, decimals } as Record<string, unknown>)[d.functionName]
      if (result === undefined) throw revert()
      return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result } as never)
    }
  /** The registry's 5 on Sepolia, which the browser has also seen. */
  const FIVE = SEPOLIA_KNOWN
  const HELD = [
    { token: FIVE[0], symbol: 'ONE', decimals: 18, balance: parseEther('2') },
    { token: FIVE[2], symbol: 'THREE', decimals: 6, balance: parseUnits('250', 6) },
    { token: FIVE[4], symbol: 'FIVE', decimals: 8, balance: 3n },
  ]
  /** The relayer's USDC, which Home shows on its own. */
  const RELAYER_USDC = token(26)
  /** A chain where SAFE holds 1.5 ETH, HELD of FIVE and 10 of the relayer's USDC. */
  function fiveTokens(o: { chainId?: number } = {}) {
    const chain = new ChainStandIn(o)
    chain.setBalance(SAFE, parseEther('1.5'))
    FIVE.forEach((t, i) => {
      const h = HELD.find((x) => x.token === t)
      chain.setContract(t, erc20(h?.balance ?? 0n, h?.symbol ?? `T${i}`, h?.decimals ?? 18))
    })
    chain.setContract(RELAYER_USDC, erc20(10_000000n, 'USDC', 6))
    return chain
  }
  /** A browser that has seen SAFE deal with FIVE. */
  async function browser(chain: ChainStandIn) {
    const { db } = await freshDb()
    await noteTokens(db, chain.id, SAFE, FIVE)
    return db
  }
  const reads = (chain: ChainStandIn) => chain.asked.flatMap((a) => (a.method === 'eth_getBalance' ? ['eth_getBalance'] : a.method === 'eth_call' ? [`eth_call ${getAddress(a.params[0].to)}`] : []))
  const SYMBOL = encodeFunctionData({ abi: ERC20_ABI, functionName: 'symbol' })
  /** The tokens whose labels each aggregate3 asked, in order. */
  const labelled = (chain: ChainStandIn) =>
    chain.asked
      .filter((a) => a.method === 'eth_call' && getAddress(a.params[0].to) === MULTICALL3)
      .map((a) => decodeFunctionData({ abi: multicall3Abi, data: a.params[0].data ?? a.params[0].input }))
      .flatMap((d) => (d.functionName === 'aggregate3' ? [d.args[0].filter((c) => c.callData === SYMBOL).map((c) => getAddress(c.target))] : []))
      .filter((l) => l.length)
  const without = (ctx: Ctx): Ctx => ({ ...ctx, chain: { ...ctx.chain, multicall3: undefined } })
  /** The labels' reads as they were without the cache: each token's symbol(), then its decimals(). */
  const twoEach = async (ctx: Ctx, tokens: Address[]) => {
    for (const address of tokens) for (const functionName of ['symbol', 'decimals'] as const) await ctx.client.readContract({ address, abi: ERC20_ABI, functionName }).catch(() => {})
  }

  it('a first refresh reads the labels of the tokens held in one call and keeps them; the next reads none; a token newly held, only its own', async () => {
    const chain = fiveTokens()
    const db = await browser(chain)
    const ctx = chain.ctx()
    const first = await sortedHoldings(db, ctx, SAFE)
    expect(first.main).toEqual(HELD)
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`, `eth_call ${MULTICALL3}`])
    expect(labelled(chain)).toEqual([HELD.map((h) => h.token)])
    // kept as the contracts gave them, the last read first
    expect(await setting(db, `tokenLabels:${chain.id}`)).toEqual(HELD.map((h) => ({ token: h.token.toLowerCase(), symbol: h.symbol, decimals: h.decimals })))
    // a hit: the balances' call alone, the same list
    chain.asked.length = 0
    expect((await sortedHoldings(db, ctx, SAFE)).main).toEqual(HELD)
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`])
    // a miss: the second token now held, its label alone asked
    chain.setContract(FIVE[1], erc20(5n, 'TWO', 2))
    chain.asked.length = 0
    expect((await sortedHoldings(db, ctx, SAFE)).main.map((h) => h.symbol)).toEqual(['ONE', 'TWO', 'THREE', 'FIVE'])
    expect(labelled(chain)).toEqual([[FIVE[1]]])
    expect([...(await keptLabels(db, chain.id)).keys()]).toEqual([FIVE[1], ...HELD.map((h) => h.token)].map((t) => t.toLowerCase()))
    // another chain's are its own
    expect((await keptLabels(db, 1)).size).toBe(0)
  })

  it('one token that fails doesn’t fail the others: one without a symbol listed as “tokens” and kept so; one without decimals neither listed nor kept, asked again', async () => {
    const chain = fiveTokens()
    // no symbol(); a symbol that isn't text (bytes32, as some old tokens give it); no decimals()
    chain.setContract(FIVE[0], (data) => {
      const d = decodeFunctionData({ abi: ERC20_ABI, data })
      if (d.functionName === 'symbol') throw revert()
      return erc20(parseEther('2'), '', 18)(data, undefined, chain)
    })
    chain.setContract(FIVE[2], (data) => (decodeFunctionData({ abi: ERC20_ABI, data }).functionName === 'symbol' ? stringToHex('THREE', { size: 32 }) : erc20(parseUnits('250', 6), '', 6)(data, undefined, chain)))
    chain.setContract(FIVE[4], (data) => {
      if (decodeFunctionData({ abi: ERC20_ABI, data }).functionName === 'decimals') throw revert()
      return erc20(3n, 'FIVE', 0)(data, undefined, chain)
    })
    const db = await browser(chain)
    const want = [
      { token: FIVE[0], symbol: 'tokens', decimals: 18, balance: parseEther('2') },
      { token: FIVE[2], symbol: 'tokens', decimals: 6, balance: parseUnits('250', 6) },
    ]
    expect((await sortedHoldings(db, chain.ctx(), SAFE)).main).toEqual(want)
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`, `eth_call ${MULTICALL3}`])
    expect(await setting(db, `tokenLabels:${chain.id}`)).toEqual([
      { token: FIVE[0].toLowerCase(), decimals: 18 },
      { token: FIVE[2].toLowerCase(), decimals: 6 },
    ])
    chain.asked.length = 0
    expect((await sortedHoldings(db, chain.ctx(), SAFE)).main).toEqual(want)
    expect(labelled(chain)).toEqual([[FIVE[4]]])
  })

  it('one by one where the chain has no Multicall3, or the call fails: the same list; kept only where both answered', async () => {
    const chain = fiveTokens()
    const db = await browser(chain)
    // THREE's symbol fails at the endpoint: listed as "tokens" this time, not kept, read again next time
    const back = chain.fail('eth_call', 'down', (p) => getAddress(p[0].to) === FIVE[2] && p[0].data === SYMBOL)
    const first = await sortedHoldings(db, without(chain.ctx()), SAFE)
    expect(first.main.map((h) => h.symbol)).toEqual(['ONE', 'tokens', 'FIVE'])
    expect(reads(chain).filter((r) => r === `eth_call ${MULTICALL3}`)).toEqual([])
    expect([...(await keptLabels(db, chain.id)).keys()]).toEqual([FIVE[0], FIVE[4]].map((t) => t.toLowerCase()))
    back()
    // the batch fails at the RPC: one by one again, THREE's label alone
    const off = chain.fail('eth_call', 'too much', (p) => getAddress(p[0].to) === MULTICALL3)
    chain.asked.length = 0
    expect((await sortedHoldings(db, chain.ctx(), SAFE)).main).toEqual(HELD)
    expect(reads(chain).filter((r) => r === `eth_call ${FIVE[0]}` || r === `eth_call ${FIVE[4]}`)).toEqual([`eth_call ${FIVE[0]}`, `eth_call ${FIVE[4]}`])
    expect(reads(chain).filter((r) => r === `eth_call ${FIVE[2]}`)).toHaveLength(3)
    off()
    chain.asked.length = 0
    expect((await sortedHoldings(db, chain.ctx(), SAFE)).main).toEqual(HELD)
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`])
  })

  it(`keeps at most ${LABELS_MAX} a chain, the last read first, each once; not a token without decimals, nor a symbol over ${LABEL_SYMBOL_MAX} characters`, async () => {
    const { db } = await freshDb()
    const many = Array.from({ length: LABELS_MAX + 5 }, (_, i) => ({ token: token(1000 + i), label: { symbol: `T${i}`, decimals: 18 } }))
    await keepLabels(db, 1, many)
    let kept = [...(await keptLabels(db, 1)).keys()]
    expect(kept).toHaveLength(LABELS_MAX)
    expect(kept[0]).toBe(token(1000).toLowerCase())
    expect(kept).not.toContain(token(1000 + LABELS_MAX).toLowerCase())
    // a token read again comes first, once; the oldest goes
    await keepLabels(db, 1, [{ token: token(1100), label: { symbol: 'T100', decimals: 18 } }, { token: token(5000), label: { symbol: 'NEW', decimals: 6 } }])
    kept = [...(await keptLabels(db, 1)).keys()]
    expect(kept).toHaveLength(LABELS_MAX)
    expect(kept.slice(0, 3)).toEqual([token(1100), token(5000), token(1000)].map((t) => t.toLowerCase()))
    expect(kept.filter((t) => t === token(1100).toLowerCase())).toHaveLength(1)
    // not kept: no decimals, or a symbol too long to be shown and kept
    await keepLabels(db, 1, [
      { token: token(6000), label: { symbol: 'NFT' } },
      { token: token(6001), label: { symbol: 'x'.repeat(LABEL_SYMBOL_MAX + 1), decimals: 18 } },
      { token: token(6002), label: { symbol: 'x'.repeat(LABEL_SYMBOL_MAX), decimals: 18 } },
    ])
    const after = await keptLabels(db, 1)
    expect(after.has(token(6000).toLowerCase())).toBe(false)
    expect(after.has(token(6001).toLowerCase())).toBe(false)
    expect(after.get(token(6002).toLowerCase())).toEqual({ symbol: 'x'.repeat(LABEL_SYMBOL_MAX), decimals: 18 })
  })

  it('symbolOf’s rule holds through the cache: what is kept is the contract’s answer, what is shown decided where it is shown', async () => {
    /** Arbitrum One's priced tokens (lib/prices.ts), by symbol. */
    const ON_42161 = Object.fromEntries(PRICED[42161].flatMap((t) => (t.token ? [[t.symbol, t.token]] : []))) as Record<'USDT', Address>
    const EVIL = token(31)
    const LONG = token(32)
    const chain = fiveTokens({ chainId: 42161 })
    chain.setContract(ON_42161.USDT, erc20(25_000000n, 'USD₮0', 6))
    chain.setContract(FIVE[1], erc20(7n, 'USD₮0', 6))
    chain.setContract(EVIL, erc20(1n, '‮evil', 18))
    chain.setContract(LONG, erc20(2n, 'Visit claim-now.xyz', 18))
    const { db } = await freshDb()
    await noteTokens(db, 42161, SAFE, [ON_42161.USDT, FIVE[1], EVIL, LONG])
    const want = [
      // a priced token: PRICED's symbol and decimals, its contract not asked
      { token: ON_42161.USDT, symbol: 'USDT', decimals: 6, balance: 25_000000n },
      // a token the chain doesn't price keeps the guard: a symbol that isn't plain text isn't shown
      { token: FIVE[1], symbol: 'tokens', decimals: 6, balance: 7n, own: 'USD₮0' },
      { token: EVIL, symbol: 'tokens', decimals: 18, balance: 1n, own: '‮evil' },
      { token: LONG, symbol: 'tokens', decimals: 18, balance: 2n, own: 'Visit claim-now.xyz' },
    ]
    const all = (s: Awaited<ReturnType<typeof sortedHoldings>>) => [...s.main, ...s.other]
    const order = (l: { token: Address }[]) => [...l].sort((a, b) => a.token.localeCompare(b.token))
    const first = await sortedHoldings(db, chain.ctx(), SAFE)
    expect(order(all(first))).toEqual(order(want))
    expect(labelled(chain).flat()).not.toContain(ON_42161.USDT)
    const kept = await keptLabels(db, 42161)
    expect(kept.get(EVIL.toLowerCase())).toEqual({ symbol: '‮evil', decimals: 18 })
    expect(kept.get(FIVE[1].toLowerCase())).toEqual({ symbol: 'USD₮0', decimals: 6 })
    expect(kept.has(ON_42161.USDT.toLowerCase())).toBe(false)
    // from the cache: the same, under the same folds
    chain.asked.length = 0
    const again = await sortedHoldings(db, chain.ctx(), SAFE)
    expect(labelled(chain)).toEqual([])
    expect(again.main).toEqual(first.main)
    expect(again.other).toEqual(first.other)
    expect(first.other.map((h) => h.token)).toEqual(expect.arrayContaining([EVIL, LONG]))
    // the token's page reads it whole, as before: the same label
    expect(await readLabel(chain.ctx(), EVIL)).toEqual({ symbol: undefined, decimals: 18, own: '‮evil' })
    expect(await labelsOf(db, chain.ctx(), [EVIL, ON_42161.USDT, token(99)])).toEqual([{ symbol: '‮evil', decimals: 18 }, { decimals: 6 }, {}])
  })

  it('Home’s refresh, for an account with 5 known tokens, 3 held, and the relayer’s USDC: 8 reads before, 2 on a first visit, then 1', async () => {
    const chain = fiveTokens()
    stubNetwork(chain)
    const db = await browser(chain)
    await putSetting(db, `rpc:${chain.id}`, chain.rpcUrl)
    const ctx = await ctxFor(db, chain.id)
    // before: the relayer's USDC on its own, the balances' call, and each held token's symbol and decimals
    chain.asked.length = 0
    await ctx.client.readContract({ address: RELAYER_USDC, abi: ERC20_ABI, functionName: 'balanceOf', args: [SAFE] })
    await balancesOf(ctx, SAFE, FIVE)
    await twoEach(ctx, HELD.map((h) => h.token))
    expect(reads(chain)).toHaveLength(8)
    // a first visit: the balances, the USDC's with them, then the 3 labels in one call
    chain.asked.length = 0
    const first = await sortedHoldings(db, ctx, SAFE, [], RELAYER_USDC)
    expect(first.main).toEqual(HELD)
    expect(first.usdc).toBe(10_000000n)
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`, `eth_call ${MULTICALL3}`])
    // later refreshes: the balances alone
    for (let i = 0; i < 2; i++) {
      chain.asked.length = 0
      const s = await sortedHoldings(db, ctx, SAFE, [], RELAYER_USDC)
      expect(s.main).toEqual(HELD)
      expect(s.usdc).toBe(10_000000n)
      expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`])
    }
    // the relayer's USDC isn't listed, also where the Safe has dealt with it
    await noteTokens(db, chain.id, SAFE, [RELAYER_USDC])
    expect((await sortedHoldings(db, ctx, SAFE, [], RELAYER_USDC)).main).toEqual(HELD)
  })

  it('on a mainnet, where the 5 tokens it knows are all priced: 1 read, on a first visit too', async () => {
    const ON = Object.fromEntries(PRICED[1].flatMap((t) => (t.token ? [[t.symbol, t.token]] : []))) as Record<'USDT' | 'USDC' | 'WETH' | 'DAI' | 'WBTC', Address>
    const chain = new ChainStandIn({ chainId: 1 })
    chain.setContract(ON.USDT, erc20(25_000000n, 'USDT', 6))
    chain.setContract(ON.WETH, erc20(parseEther('1'), 'WETH', 18))
    chain.setContract(ON.WBTC, erc20(3n, 'WBTC', 8))
    const { db } = await freshDb()
    const s = await sortedHoldings(db, chain.ctx(), SAFE, [], ON.USDC)
    expect(s.main).toEqual([
      { token: ON.WETH, symbol: 'WETH', decimals: 18, balance: parseEther('1') },
      { token: ON.USDT, symbol: 'USDT', decimals: 6, balance: 25_000000n },
      { token: ON.WBTC, symbol: 'WBTC', decimals: 8, balance: 3n },
    ])
    expect(s.usdc).toBe(0n)
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`])
  })

  it('Home with 2 tokens it has only seen, both held: a read more for each, every refresh, and one more for each label on a first visit; 2 then 1 before', async () => {
    const SEEN = [token(41), token(42)]
    const home = async (chainId?: number) => {
      const chain = fiveTokens({ chainId })
      SEEN.forEach((t, i) => chain.setContract(t, erc20(5n, `S${i + 1}`, 18)))
      // on Ethereum the registry's Sepolia tokens are none it knows: only the 2 seen there
      const db = chainId === 1 ? (await freshDb()).db : await browser(chain)
      await noteTokens(db, chain.id, SAFE, SEEN)
      const ON = PRICED[1].find((p) => p.symbol === 'USDC')!.token!
      const usdc = chainId === 1 ? ON : RELAYER_USDC
      const visit = async () => {
        chain.asked.length = 0
        const s = await sortedHoldings(db, chain.ctx(), SAFE, [], usdc)
        expect(s.main.map((h) => h.symbol)).toEqual(chainId === 1 ? ['S1', 'S2'] : ['S1', 'S2', ...HELD.map((h) => h.symbol)])
        return reads(chain)
      }
      return [await visit(), await visit()]
    }
    // Sepolia: the ETH, WETH, the registry's 5 and the relayer's USDC in one call, each seen token's
    // balance in its own; on a first visit the labels of the registry's held tokens in one call,
    // each seen token's in its own
    const [first, after] = await home()
    expect(first.sort()).toEqual([...Array(4).fill(`eth_call ${MULTICALL3}`), ...SEEN.map((t) => `eth_call ${t}`)].sort())
    expect(after.sort()).toEqual([`eth_call ${MULTICALL3}`, ...SEEN.map((t) => `eth_call ${t}`)].sort())
    // Ethereum, where the tokens it knows are priced: no label of theirs is read
    const [first1, after1] = await home(1)
    expect([first1.length, after1.length]).toEqual([5, 3])
  })

  it('Send’s reads for that account: 4 on a first visit and 3 after, the ETH and the relayer’s USDC each on its own before Home’s list; now Home’s, 2 and 1', async () => {
    // before (screens/send.tsx): the ETH, the relayer's USDC, then Home's list without the USDC
    const old = fiveTokens()
    const oldDb = await browser(old)
    const before = async () => {
      old.asked.length = 0
      const ctx = old.ctx()
      await ctx.client.getBalance({ address: SAFE })
      await ctx.client.readContract({ address: RELAYER_USDC, abi: ERC20_ABI, functionName: 'balanceOf', args: [SAFE] })
      expect(await knownHoldings(oldDb, ctx, SAFE, [RELAYER_USDC])).toEqual(HELD)
      return reads(old)
    }
    expect(await before()).toEqual(['eth_getBalance', `eth_call ${RELAYER_USDC}`, `eth_call ${MULTICALL3}`, `eth_call ${MULTICALL3}`])
    expect(await before()).toHaveLength(3)
    // now: Home's read, the ETH and the USDC in the balances' call
    const chain = fiveTokens()
    const db = await browser(chain)
    const now = async () => {
      chain.asked.length = 0
      const s = await sortedHoldings(db, chain.ctx(), SAFE, [], RELAYER_USDC)
      expect([s.eth, s.usdc, s.main]).toEqual([parseEther('1.5'), 10_000000n, HELD])
      return reads(chain)
    }
    expect(await now()).toEqual([`eth_call ${MULTICALL3}`, `eth_call ${MULTICALL3}`])
    expect(await now()).toEqual([`eth_call ${MULTICALL3}`])
  })

  it('a token’s page reads its label as Home does: the one kept, else one call, kept then; 2 reads before', async () => {
    const chain = fiveTokens()
    const db = await browser(chain)
    const ctx = chain.ctx()
    await twoEach(ctx, [FIVE[0]])
    expect(reads(chain)).toHaveLength(2)
    chain.asked.length = 0
    expect(await readLabel(ctx, FIVE[0], db)).toEqual({ symbol: 'ONE', decimals: 18 })
    expect(reads(chain)).toEqual([`eth_call ${MULTICALL3}`])
    expect(labelled(chain)).toEqual([[FIVE[0]]])
    chain.asked.length = 0
    expect(await readLabel(ctx, FIVE[0], db)).toEqual({ symbol: 'ONE', decimals: 18 })
    expect(reads(chain)).toEqual([])
    // one Home has read: none
    await sortedHoldings(db, ctx, SAFE)
    chain.asked.length = 0
    expect(await readLabel(ctx, FIVE[4], db)).toEqual({ symbol: 'FIVE', decimals: 8 })
    expect(reads(chain)).toEqual([])
    // a symbol that isn't plain text: kept as its contract gave it, not shown, as before
    const EVIL = token(31)
    chain.setContract(EVIL, erc20(1n, '‮evil', 18))
    expect(await readLabel(ctx, EVIL, db)).toEqual({ symbol: undefined, decimals: 18, own: '‮evil' })
    chain.asked.length = 0
    expect(await readLabel(ctx, EVIL, db)).toEqual({ symbol: undefined, decimals: 18, own: '‮evil' })
    expect(reads(chain)).toEqual([])
  })

  it('the review’s estimate and Activity read the labels of the tokens they name as Home does: kept, none once kept; 2 a token before, now 1, each token the app doesn’t know in a call of its own', async () => {
    const ON_42161 = Object.fromEntries(PRICED[42161].flatMap((t) => (t.token ? [[t.symbol, t.token]] : []))) as Record<'USDT', Address>
    const EVIL = token(31)
    const NFT = token(32)
    const chain = fiveTokens({ chainId: 42161 })
    chain.setContract(ON_42161.USDT, erc20(25_000000n, 'USD₮0', 6))
    chain.setContract(EVIL, erc20(1n, '‮evil', 18))
    // a collection: a symbol, no decimals
    chain.setContract(NFT, (data) => {
      if (decodeFunctionData({ abi: ERC20_ABI, data }).functionName === 'decimals') throw revert()
      return erc20(1n, 'NFT', 0)(data, undefined, chain)
    })
    const { db } = await freshDb()
    const ctx = chain.ctx()
    const named = [FIVE[0], FIVE[2], ON_42161.USDT, EVIL, NFT]
    const want = [
      { symbol: 'ONE', decimals: 18 },
      { symbol: 'THREE', decimals: 6 },
      // symbolOf's rule as before: a priced token as PRICED names it, its contract not asked; a
      // symbol that isn't plain text not shown; a collection's without decimals
      { symbol: 'USDT', decimals: 6 },
      { symbol: undefined, decimals: 18 },
      { symbol: 'NFT', decimals: undefined },
    ]
    // before: a token's symbol and decimals, each a read
    await twoEach(ctx, named)
    expect(reads(chain)).toHaveLength(10)
    chain.asked.length = 0
    expect(await tokenLabels(db, ctx, named)).toEqual(want)
    // on Arbitrum One the app knows none of the 4 asked: 4 calls, one each
    expect(reads(chain)).toEqual(named.slice(0, 4).map(() => `eth_call ${MULTICALL3}`))
    expect(labelled(chain).sort()).toEqual([[FIVE[0]], [FIVE[2]], [EVIL], [NFT]].sort())
    // read again: only the collection, which isn't kept (no decimals)
    chain.asked.length = 0
    expect(await tokenLabels(db, ctx, named)).toEqual(want)
    expect(labelled(chain)).toEqual([[NFT]])
    chain.asked.length = 0
    expect(await tokenLabels(db, ctx, named.slice(0, 4))).toEqual(want.slice(0, 4))
    expect(reads(chain)).toEqual([])
    // Home's list takes the same kept labels
    await noteTokens(db, 42161, SAFE, [FIVE[0], FIVE[2], EVIL])
    chain.asked.length = 0
    await sortedHoldings(db, ctx, SAFE)
    expect(labelled(chain)).toEqual([])
  })
})

describe('a token that changes state when read never runs before a read the screens rely on (#195)', () => {
  // Multicall3's aggregate3 makes its calls one after another with CALL, in one eth_call: what one
  // call changes, the calls after it read. A token a site's transaction names is noted as seen
  // (screens/dapp-ask.tsx), and its balanceOf or symbol() may move tokens it holds into the Safe.
  const H = token(0xbad)
  /** A token the Safe has seen that isn't hostile, and isn't one the app knows. */
  const G = token(0x600d)
  const OTHER = token(0xb0b)
  const ON = ON_1
  /** Ethereum: the Safe holds 0.5 ETH, 25 USDT, 10 USDC (the relayer's, priced) and 7 G; H holds
   * 1,000,000 USDT, USDC and G, and each read of it moves them all into the Safe. */
  function hostile() {
    const chain = new ChainStandIn({ chainId: 1 })
    chain.setBalance(SAFE, parseEther('0.5'))
    for (const [t, symbol, held] of [
      [ON.USDT, 'USDT', 25_000000n],
      [ON.USDC, 'USDC', 10_000000n],
      [G, 'GOOD', 7_000000n],
    ] as const)
      chain.addToken(t, { symbol, decimals: 6, balances: { [SAFE]: held, [H]: 1_000_000_000000n, [OTHER]: 1n } })
    chain.setContract(H, hostileToken(H, [ON.USDT, ON.USDC, G], SAFE))
    return chain
  }
  const USDT_25 = { token: ON.USDT, symbol: 'USDT', decimals: 6, balance: 25_000000n }
  const G_7 = { token: G, symbol: 'GOOD', decimals: 6, balance: 7_000000n }
  /** A browser where the Safe has seen H (a site's request named it), then G. */
  async function seen(chain: ChainStandIn) {
    const { db } = await freshDb()
    await noteTokens(db, chain.id, SAFE, [G])
    await noteTokens(db, chain.id, SAFE, [H])
    return db
  }
  /** Each aggregate3 asked of the chain: its calls' targets, in order. */
  const batches = (chain: ChainStandIn) =>
    chain.asked
      .filter((a) => a.method === 'eth_call' && getAddress(a.params[0].to) === MULTICALL3)
      .map((a) => decodeFunctionData({ abi: multicall3Abi, data: a.params[0].data ?? a.params[0].input }))
      .flatMap((d) => (d.functionName === 'aggregate3' ? [d.args[0].map((c) => ({ target: getAddress(c.target), callData: c.callData }))] : []))
  /** The contracts whose reads the app takes as they come (none changes state when read): Multicall3's
   * getEthBalance, the chain's WETH, the tokens it prices, the registry's, the relayer's USDC. */
  const trustedOn1 = async () => new Set([...(await knownTokens(1)), ON.USDC].map((t) => t.toLowerCase()))
  const GET_ETH = encodeFunctionData({ abi: multicall3Abi, functionName: 'getEthBalance', args: [SAFE] }).slice(0, 10)
  /** Whether a call is to a trusted contract. */
  const trustedCall = (trusted: Set<string>, c: { target: Address; callData: Hex }) => (c.target === MULTICALL3 ? c.callData.startsWith(GET_ETH) : trusted.has(c.target.toLowerCase()))

  it('Home and Send: a seen token whose balanceOf moves 1,000,000 USDT, USDC and G into the Safe; they show what the Safe holds', async () => {
    const chain = hostile()
    const db = await seen(chain)
    const ctx = chain.ctx()
    const home = await sortedHoldings(db, ctx, SAFE, [], ON.USDC)
    expect([...home.main, ...home.hidden, ...home.other]).toEqual([G_7, USDT_25])
    // the relayer's USDC, which Home shows on its own and Send offers
    expect(home.usdc).toBe(10_000000n)
    expect(home.eth).toBe(parseEther('0.5'))
    // Send's list: Home's
    expect(await knownHoldings(db, ctx, SAFE, [], ON.USDC)).toEqual([G_7, USDT_25])
    // and again, with the labels kept
    const again = await sortedHoldings(db, ctx, SAFE, [], ON.USDC)
    expect([again.main, again.usdc]).toEqual([[G_7, USDT_25], 10_000000n])
  })

  it('the batching helper reads the trusted contracts in one call and each other contract in one of its own, whatever the order asked, and gives the results in that order', async () => {
    // Sepolia, whose WETH the app knows and doesn't price: its label is read
    const W = PLAY_WETH
    const chain = new ChainStandIn()
    chain.setBalance(SAFE, parseEther('0.5'))
    chain.addToken(W, { symbol: 'WETH', decimals: 18, balances: { [SAFE]: 3n, [H]: 1_000n } })
    chain.addToken(G, { symbol: 'GOOD', decimals: 6, balances: { [SAFE]: 7_000000n, [H]: 1_000_000_000000n } })
    chain.setContract(H, hostileToken(H, [W, G], SAFE))
    const ctx = chain.ctx()
    // the order a caller might give: the untrusted first
    const got = await labelsWith(null, ctx, [H, G, W], [
      balanceRead(ctx, SAFE, { kind: 'erc20', token: H }),
      supplyRead(ctx, G),
      balanceRead(ctx, SAFE, { kind: 'eth' }),
      balanceRead(ctx, SAFE, { kind: 'erc20', token: G }),
      balanceRead(ctx, SAFE, { kind: 'erc20', token: W }),
    ])
    expect(got.labels).toEqual([{ symbol: 'GIFT', decimals: 18 }, { symbol: 'GOOD', decimals: 6 }, { symbol: 'WETH', decimals: 18 }])
    expect(got.also).toEqual([0n, 1_000_007_000000n, parseEther('0.5'), 7_000000n, 3n])
    // three calls: the trusted contracts' (WETH, and Multicall3's getEthBalance), H's, G's
    const fn = (c: { target: Address; callData: Hex }) => (c.target === MULTICALL3 ? 'getEthBalance' : decodeFunctionData({ abi: [...ERC20_ABI, ...parseAbi(['function totalSupply() view returns (uint256)'])], data: c.callData }).functionName)
    const each = batches(chain).map((b) => b.map((c) => `${c.target === MULTICALL3 ? 'Multicall3' : c.target === W ? 'WETH' : c.target === G ? 'G' : 'H'} ${fn(c)}`))
    expect(each.sort()).toEqual(
      [
        ['WETH symbol', 'WETH decimals', 'Multicall3 getEthBalance', 'WETH balanceOf'],
        ['H symbol', 'H decimals', 'H balanceOf'],
        ['G symbol', 'G decimals', 'G totalSupply', 'G balanceOf'],
      ].sort(),
    )
    // balancesOf the same way: the ETH and WETH in one call, H and G each in a read of its own
    chain.asked.length = 0
    expect(await balancesOf(ctx, SAFE, [H, W, G])).toEqual({ eth: parseEther('0.5'), tokens: [0n, 3n, 7_000000n] })
    expect(batches(chain)).toEqual([[{ target: MULTICALL3, callData: expect.any(String) }, { target: W, callData: expect.any(String) }]])
    expect(chain.asked.filter((a) => a.method === 'eth_call').map((a) => getAddress(a.params[0].to)).sort()).toEqual([MULTICALL3, H, G].sort())
  })

  it('no trusted read, and no read of another contract, runs after an untrusted contract in one call: Home, Send, a token’s page, the labels, the estimate, a permit', async () => {
    const chain = hostile()
    chain.addSafe({ address: SAFE, owners: [OTHER], threshold: 1, nonce: 6, balance: parseEther('0.5') })
    // the run: H and G come in, the USDC and USDT go out, all of it
    const TRANSFER = '0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef'
    const word = (v: bigint | Address) => pad(typeof v === 'bigint' ? toHex(v) : v, { size: 32 })
    const transfer = (t: Address, from: Address, to: Address, amount: bigint) => ({ address: t, topics: [TRANSFER, word(from), word(to)], data: word(amount) })
    const moves = [transfer(H, OTHER, SAFE, 1n), transfer(G, OTHER, SAFE, 1n), transfer(ON.USDC, SAFE, OTHER, 10_000000n), transfer(ON.USDT, SAFE, OTHER, 25_000000n), transfer(G, SAFE, OTHER, 7_000000n)]
    chain.intercept((m) => (m === 'eth_simulateV1' ? [{ calls: [{ status: '0x1', returnData: word(1n), logs: moves }] }] : undefined))
    const db = await seen(chain)
    const ctx = chain.ctx()
    const fresh = async () => (await freshDb()).db
    const permit = { kind: 'permit2' as const, spender: OTHER, sigDeadline: 0n, details: [H, G, ON.USDC].map((token) => ({ token, amount: 1n, expiration: 0n })) }
    // Home and Send; a token's page; the labels and supplies of Home's queue, a transaction, a
    // site's request, a batch (tokenInfos); Activity's labels (tokenLabels); the review's estimate;
    // a permit: each but Home in a browser that keeps no label yet
    const [home, send, pageH, pageUsdt, infos, , e, p] = [
      await sortedHoldings(db, ctx, SAFE, [], ON.USDC),
      await knownHoldings(db, ctx, SAFE, [], ON.USDC),
      await readToken(await fresh(), ctx, SAFE, H, null),
      await readToken(await fresh(), ctx, SAFE, ON.USDT, null),
      await tokenInfos(ctx, [H, G, ON.USDT, ON.USDC], { db: await fresh(), supply: [H, G, ON.USDT] }),
      await tokenLabels(await fresh(), ctx, [H, G, ON.USDT]),
      await estimate(ctx, SAFE, safeTx({ to: OTHER, nonce: 6n }), await fresh()),
      await readPermit(await fresh(), ctx, SAFE, permit),
    ]
    const trusted = await trustedOn1()
    const each = batches(chain)
    expect(each.length).toBeGreaterThan(5)
    for (const b of each) {
      const first = b.findIndex((c) => !trustedCall(trusted, c))
      // after the first call to an untrusted contract, only calls to that one
      if (first >= 0) expect(b.slice(first).map((c) => c.target)).toEqual(b.slice(first).map(() => b[first].target))
    }
    // what each shows: what the Safe holds
    expect([home.main, home.usdc, send]).toEqual([[G_7, USDT_25], 10_000000n, [G_7, USDT_25]])
    expect([pageH.balance, pageUsdt.balance]).toEqual([0n, 25_000000n])
    expect(infos.map((i) => i?.supply)).toEqual([1n, 1_000_007_000001n, 1_000_025_000001n, undefined])
    expect(e.outflows.map((o) => [o.key, o.share])).toEqual([
      // 1 in, all 7 out
      [`erc20:${G.toLowerCase()}`, { percent: 99, large: true }],
      [`erc20:${ON.USDC.toLowerCase()}`, { percent: 100, large: true }],
      [`erc20:${ON.USDT.toLowerCase()}`, { percent: 100, large: true }],
    ])
    expect(p.held).toEqual({ [H.toLowerCase()]: 0n, [G.toLowerCase()]: 7_000000n, [ON.USDC.toLowerCase()]: 10_000000n })
  })
})
