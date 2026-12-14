// Send and the signed receipt share an exact amount and its unit (#137).
import { decodeFunctionData, getAddress } from 'viem'
import { describe, expect, it } from 'vitest'
import { transferCall } from '../src/lib/admin-flows'
import { ERC20_ABI, exactUnits } from '../src/lib/safe'
import { hintFor, reviewTransfer } from '../src/screens/send'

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
