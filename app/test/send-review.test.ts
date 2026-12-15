// Send and the signed receipt share an exact amount and its unit (#137); Send's chosen token is
// read as Home keeps its label (#195).
import { type Hex, decodeFunctionData, encodeFunctionResult, getAddress, multicall3Abi, parseAbi } from 'viem'
import { describe, expect, it } from 'vitest'
import { transferCall } from '../src/lib/admin-flows'
import type { Ctx } from '../src/lib/chain'
import { MULTICALL3 } from '../src/lib/chains'
import { tokenInfo, tokenInfos } from '../src/lib/flows'
import { PRICED } from '../src/lib/prices'
import { ERC20_ABI, exactUnits } from '../src/lib/safe'
import { hintFor, reviewTransfer } from '../src/screens/send'
import { type CallHandler, ChainStandIn, revert } from './chain-stand-in'
import { freshDb } from './helpers'

const to = getAddress('0x0000000000000000000000000000000000000001')
const usdc = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')

describe('the Send review', () => {
  it('uses the same six decimals for the input, token call and summary, even if the form label later changes', () => {
    const info = { symbol: 'USDC', decimals: 6 }
    const review = reviewTransfer(to, '1,200', usdc, info)
    info.symbol = 'WETH'
    info.decimals = 18
    expect(exactUnits(review.amount, review.decimals)).toBe('1,200')
    expect(review.unit).toBe('USDC')
    const call = transferCall(review)
    expect(call.to).toBe(usdc)
    expect(call.value).toBe(0n)
    expect(decodeFunctionData({ abi: ERC20_ABI, data: call.data })).toMatchObject({ functionName: 'transfer', args: [to, 1_200_000_000n] })
  })

  it('ignores a previous token or network while a new label loads', () => {
    const label = { chain: 11155111, text: usdc, info: { symbol: 'USDC', decimals: 6 } }
    expect(hintFor(label, 11155111, usdc)).toEqual(label.info)
    expect(hintFor(label, 11155111, to)).toBeNull()
    expect(hintFor(label, 1, usdc)).toBeNull()
    expect(hintFor(null, 11155111, usdc)).toBeNull()
  })

  it('keeps the review closed without token decimals, even if a symbol is known', () => {
    for (const info of [null, { symbol: 'USDC' }, { decimals: -1 }, { decimals: 1.5 }, { decimals: 256 }]) {
      expect(() => reviewTransfer(to, '1200', usdc, info)).toThrow(/decimals.*Review/)
    }
  })

  it('keeps zero-decimal tokens identifiable by contract even with no symbol or a symbol claiming ETH', () => {
    for (const symbol of [undefined, '', ' ETH ', 'E\u200bTH']) {
      expect(reviewTransfer(to, '5', usdc, { decimals: 0, symbol })).toEqual({ to, token: usdc, amount: 5n, decimals: 0, unit: 'tokens' })
    }
  })

  it('keeps printable token symbols beyond ASCII', () => {
    expect(reviewTransfer(to, '2', usdc, { decimals: 6, symbol: 'USD₮0' }).unit).toBe('USD₮0')
  })

  it('reserves the ETH unit and its scale for native transfers', () => {
    expect(reviewTransfer(to, '0.01', null, { symbol: 'USDC', decimals: 6 })).toEqual({ to, amount: 10_000_000_000_000_000n, decimals: 18, unit: 'ETH' })
  })
})

describe('Send’s chosen token, read as Home keeps its label (#195)', () => {
  const SUPPLY = parseAbi(['function totalSupply() view returns (uint256)'])
  const ABI = [...ERC20_ABI, ...SUPPLY]
  /** A token's reads: its symbol (none where `symbol` is undefined), decimals and totalSupply(). */
  const tokenAt =
    (symbol: string | undefined, decimals: number | undefined): CallHandler =>
    (data) => {
      const d = decodeFunctionData({ abi: ABI, data })
      const result = ({ symbol, decimals, totalSupply: 10n ** 12n, balanceOf: 0n } as Record<string, unknown>)[d.functionName]
      if (result === undefined) throw revert()
      return encodeFunctionResult({ abi: ABI, functionName: d.functionName, result } as never)
    }
  /** The chain's reads of contracts, each as `<function>` or `aggregate3(<functions>)`. */
  const reads = (chain: ChainStandIn) =>
    chain.asked
      .filter((a) => a.method === 'eth_call')
      .map((a) => {
        const data = a.params[0].data as Hex
        if (getAddress(a.params[0].to) !== MULTICALL3) return decodeFunctionData({ abi: ABI, data }).functionName
        const calls = decodeFunctionData({ abi: multicall3Abi, data }).args[0] as readonly { callData: Hex }[]
        return `aggregate3(${calls.map((c) => decodeFunctionData({ abi: ABI, data: c.callData }).functionName).join(', ')})`
      })
  /** The chain's config with no Multicall3 (a chain added without it). */
  const without = (ctx: Ctx): Ctx => ({ ...ctx, chain: { ...ctx.chain, multicall3: undefined } })

  it('the relayer’s USDC on Sepolia: its symbol and decimals in one read the first time and kept, none after, where there were 3 each time; no supply', async () => {
    const chain = new ChainStandIn()
    chain.setContract(usdc, tokenAt('USDC', 6))
    const { db } = await freshDb()
    expect(await tokenInfo(chain.ctx(), usdc, { db })).toEqual({ symbol: 'USDC', decimals: 6 })
    expect(reads(chain)).toEqual(['aggregate3(symbol, decimals)'])
    chain.asked.length = 0
    expect(await tokenInfo(chain.ctx(), usdc, { db })).toEqual({ symbol: 'USDC', decimals: 6 })
    expect(reads(chain)).toEqual([])
  })

  it('USDC on Ethereum, which the chain prices: no read at all, its symbol and decimals pinned (PRICED)', async () => {
    const chain = new ChainStandIn({ chainId: 1 })
    const USDC_1 = PRICED[1].find((t) => t.symbol === 'USDC')!.token!
    chain.setContract(USDC_1, tokenAt('USDC', 6))
    const { db } = await freshDb()
    expect(await tokenInfo(chain.ctx(), USDC_1, { db })).toEqual({ symbol: 'USDC', decimals: 6 })
    expect(reads(chain)).toEqual([])
  })

  it('keeps its display rule: an unpriced token’s own symbol beyond ASCII, read or kept; a priced token’s pinned; “tokens” where it answers none', async () => {
    const ODD = getAddress('0x00000000000000000000000000000000000000d1')
    const NONE = getAddress('0x00000000000000000000000000000000000000d2')
    const chain = new ChainStandIn({ chainId: 42161 })
    chain.setContract(ODD, tokenAt('USD₮0', 6))
    chain.setContract(NONE, tokenAt(undefined, 18))
    const USDT_42161 = PRICED[42161].find((t) => t.symbol === 'USDT')!.token!
    chain.setContract(USDT_42161, tokenAt('USD₮0', 6))
    const { db } = await freshDb()
    for (let i = 0; i < 2; i++) {
      // the second time from the labels kept
      expect(await tokenInfo(chain.ctx(), ODD, { db })).toEqual({ symbol: 'USD₮0', decimals: 6 })
      expect(await tokenInfo(chain.ctx(), NONE, { db })).toEqual({ symbol: 'tokens', decimals: 18 })
      expect(await tokenInfo(chain.ctx(), USDT_42161, { db })).toEqual({ symbol: 'USDT', decimals: 6 })
    }
    // the review shows that symbol as its unit, as the rule above says
    expect(reviewTransfer(to, '2', ODD, await tokenInfo(chain.ctx(), ODD, { db })).unit).toBe('USD₮0')
    // without decimals, no amount to show
    const NFT = getAddress('0x00000000000000000000000000000000000000d3')
    chain.setContract(NFT, tokenAt('NFT', undefined))
    await expect(tokenInfo(chain.ctx(), NFT, { db })).rejects.toThrow(/decimals/)
  })

  it('reads the supply only where it is asked (an allowance’s token), in the same call as a label not kept, alone once kept', async () => {
    const T = getAddress('0x00000000000000000000000000000000000000d4')
    const chain = new ChainStandIn()
    chain.setContract(T, tokenAt('TKN', 18))
    const { db } = await freshDb()
    expect(await tokenInfo(chain.ctx(), T, { db, supply: true })).toEqual({ symbol: 'TKN', decimals: 18, supply: 10n ** 12n })
    expect(reads(chain)).toEqual(['aggregate3(symbol, decimals, totalSupply)'])
    chain.asked.length = 0
    expect(await tokenInfo(chain.ctx(), T, { db, supply: true })).toEqual({ symbol: 'TKN', decimals: 18, supply: 10n ** 12n })
    expect(reads(chain)).toEqual(['totalSupply'])
  })

  it('a screen’s tokens (a transaction’s, a queue’s): each the app doesn’t know in a call of its own (#195), the supply only of those whose allowances it weighs', async () => {
    const [A, B, C] = [getAddress('0x00000000000000000000000000000000000000e1'), getAddress('0x00000000000000000000000000000000000000e2'), getAddress('0x00000000000000000000000000000000000000e3')]
    const chain = new ChainStandIn()
    chain.setContract(A, tokenAt('AAA', 6))
    chain.setContract(B, tokenAt('BBB', 18))
    chain.setContract(C, tokenAt('CCC', undefined))
    const { db } = await freshDb()
    expect(await tokenInfos(chain.ctx(), [A, B, C], { db, supply: [B] })).toEqual([{ symbol: 'AAA', decimals: 6 }, { symbol: 'BBB', decimals: 18, supply: 10n ** 12n }, null])
    // 3 reads each before; none of the 3 is one the app knows, so none shares a call with another
    expect(reads(chain)).toEqual(['aggregate3(symbol, decimals)', 'aggregate3(symbol, decimals, totalSupply)', 'aggregate3(symbol, decimals)'])
    chain.asked.length = 0
    expect(await tokenInfos(chain.ctx(), [A, B], { db, supply: [B] })).toEqual([{ symbol: 'AAA', decimals: 6 }, { symbol: 'BBB', decimals: 18, supply: 10n ** 12n }])
    expect(reads(chain)).toEqual(['totalSupply'])
  })

  it('without Multicall3, or where its call fails: one by one, kept where both answered, then none', async () => {
    const chain = new ChainStandIn()
    chain.setContract(usdc, tokenAt('USDC', 6))
    const { db } = await freshDb()
    expect(await tokenInfo(without(chain.ctx()), usdc, { db, supply: true })).toEqual({ symbol: 'USDC', decimals: 6, supply: 10n ** 12n })
    expect(reads(chain).sort()).toEqual(['decimals', 'symbol', 'totalSupply'])
    chain.asked.length = 0
    expect(await tokenInfo(without(chain.ctx()), usdc, { db })).toEqual({ symbol: 'USDC', decimals: 6 })
    expect(reads(chain)).toEqual([])
    const failing = new ChainStandIn()
    failing.setContract(usdc, tokenAt('USDC', 6))
    failing.fail('eth_call', 'too much', (p) => getAddress(p[0].to) === MULTICALL3)
    expect(await tokenInfo(failing.ctx(), usdc)).toEqual({ symbol: 'USDC', decimals: 6 })
  })
})
