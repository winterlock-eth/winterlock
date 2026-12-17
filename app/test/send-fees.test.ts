// Send's fee options (lib/send-fees.ts): the most paid for each choice, the words the review shows,
// sending when gas is low, a check box of its own, on Ethereum alone, as the build names the
// network; and the play page's stand-in options (play/catalog-fees.ts), made from the review's one
// fee.

import { getAddress } from 'viem'
import { afterEach, describe, expect, it } from 'vitest'
import { NETWORKS_STAND_IN } from '../src/lib/account-networks'
import { NORMAL, type SendFees, choiceWords, etaWords, feeFor, lowGasOn, tipGwei, waitWords, windowWords } from '../src/lib/send-fees'
import type { SendReview } from '../src/lib/send-port'
import { catalogFees } from '../src/play/catalog-fees'

const FEES: SendFees = {
  speeds: { low: { total: 60n, wait: 300 }, normal: { total: 100n, wait: 60 }, high: { total: 150n, wait: 15 } },
  tip: { gwei: 0.1, total: 20n, most: 4 },
  lowGas: { days: 7, gwei: 4, from: 3, to: 6, inHours: 6, total: 40n },
}

afterEach(() => {
  NETWORKS_STAND_IN.splice(0)
})

describe('the fee options', () => {
  it('the most paid: the speed’s, each tip step on it; when gas is low the window’s, whatever the speed and tip', () => {
    expect(NORMAL).toEqual({ speed: 'normal', tips: 0, lowGas: false })
    expect(feeFor(FEES, NORMAL)).toBe(100n)
    expect(feeFor(FEES, { speed: 'high', tips: 0, lowGas: false })).toBe(150n)
    expect(feeFor(FEES, { speed: 'low', tips: 3, lowGas: false })).toBe(120n)
    expect(feeFor(FEES, { speed: 'high', tips: 3, lowGas: true })).toBe(40n)
    // no window: the speed and tip again
    expect(feeFor({ ...FEES, lowGas: null }, { speed: 'normal', tips: 0, lowGas: true })).toBe(100n)
  })

  it('in words: the waits, the window, the estimate and the choice', () => {
    expect([15, 60, 300, 7200].map(waitWords)).toEqual(['about 15 s', 'about 1 min', 'about 5 min', 'about 2 h'])
    expect(windowWords(FEES.lowGas!)).toBe('Over the last 7 days, usually under 4 gwei around 03:00–06:00 UTC.')
    expect(windowWords({ ...FEES.lowGas!, from: 22, to: 25 })).toBe('Over the last 7 days, usually under 4 gwei around 22:00–01:00 UTC.')
    expect(etaWords(FEES.lowGas!)).toBe('Likely goes out in about 6 hours.')
    expect(etaWords({ ...FEES.lowGas!, inHours: 1 })).toBe('Likely goes out in about 1 hour.')
    // 0.1 gwei three times, never 0.30000000000000004
    expect(tipGwei(FEES, 3)).toBe(0.3)
    expect(choiceWords(FEES, NORMAL)).toBe('Normal')
    expect(choiceWords(FEES, { speed: 'high', tips: 3, lowGas: false })).toBe('High, +0.3 gwei tip')
    expect(choiceWords(FEES, { speed: 'high', tips: 3, lowGas: true })).toBe('When gas is low')
  })

  it('when gas is low: Ethereum only, as the build names the network', () => {
    expect(lowGasOn(1)).toBe(true)
    expect([42161, 8453, 10, 11155111, 84532].some(lowGasOn)).toBe(false)
    // the play page's chain standing in for Ethereum, and for Arbitrum One
    NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: 11155111, as: 1 }, { chain: 31337, as: 42161 })
    expect(lowGasOn(11155111)).toBe(true)
    expect(lowGasOn(31337)).toBe(false)
  })
})

describe('the play page’s stand-in options', () => {
  const review = (total: bigint | null): SendReview => ({
    to: getAddress('0xb0b0000000000000000000000000000000000002'),
    amount: 10n ** 16n,
    decimals: 18,
    unit: 'ETH',
    nonce: 3,
    fee: total === null ? null : { total, coin: 'ETH', receiver: getAddress('0xfee0000000000000000000000000000000000003') },
    less: false,
    check: null,
    listed: [],
  })

  it('Normal the review’s own fee; Low, High, the tip and the low-gas window shares of it; the window on Ethereum alone', async () => {
    const eth = (await catalogFees(1, review(1000n)))!
    expect(eth.speeds).toEqual({ low: { total: 600n, wait: 300 }, normal: { total: 1000n, wait: 60 }, high: { total: 1500n, wait: 15 } })
    expect(eth.tip).toEqual({ gwei: 0.5, total: 200n, most: 4 })
    expect(eth.lowGas).toEqual({ days: 7, gwei: 4, from: 3, to: 6, inHours: 6, total: 400n })
    const arb = (await catalogFees(42161, review(1000n)))!
    expect(arb.lowGas).toBeNull()
    expect(arb.speeds.normal).toEqual({ total: 1000n, wait: 10 })
    expect(await catalogFees(1, review(null))).toBeNull()
  })
})
