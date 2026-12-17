// Send's Max (lib/send-max.ts): all of the balance, the relayer's fee out of it where the coin sent
// pays it, as the relayer's quote chooses its coin ("USDC first", else ETH, else refused).
import { getAddress, zeroAddress } from 'viem'
import { describe, expect, it } from 'vitest'
import { Refused } from '../src/lib/keylog'
import { RelayerError } from '../src/lib/relayer'
import { type FeeCoin, type Priced, TEXTS, quoteAll } from '../src/lib/send-max'
import { type SafeTx, mostPaid } from '../src/lib/safe'

const to = getAddress('0x0000000000000000000000000000000000000b0b')
const usdc = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
type T = { to: typeof to; amount: bigint; token?: typeof usdc }

/** A quote whose most paid is `fee`, in `currency`. */
const priced = (fee: bigint, currency: FeeCoin): Priced & { amount?: bigint } => ({
  tx: { to, value: 0n, data: '0x', operation: 0, safeTxGas: 0n, baseGas: fee, gasPrice: 1n, gasToken: zeroAddress, refundReceiver: zeroAddress, nonce: 0n } as SafeTx,
  quote: { currency },
})

/** The relayer's choice of coin: USDC where the Safe holds enough for the fee and what it sends,
 * else ETH where that holds, else refused; `fees` the fee of each ask in turn, in the coin chosen. */
function relayer(held: { eth: bigint; usdc: bigint }, fees: { ETH: bigint[]; USDC: bigint[] }) {
  const asked: { amount: bigint; currency?: FeeCoin }[] = []
  const ask = async (t: T, currency?: FeeCoin) => {
    asked.push({ amount: t.amount, ...(currency ? { currency } : {}) })
    const out = { eth: t.token ? 0n : t.amount, usdc: t.token ? t.amount : 0n }
    const fee = (c: FeeCoin) => fees[c][Math.min(asked.length - 1, fees[c].length - 1)]
    const enough = (c: FeeCoin) => (c === 'USDC' ? held.usdc >= out.usdc + fee('USDC') : held.eth >= out.eth + fee('ETH'))
    const coin = currency ?? (enough('USDC') ? 'USDC' : 'ETH')
    if (!enough(coin)) throw new RelayerError(`The relayer: the Safe holds too little ${currency ?? 'USDC or ETH'} to pay for this transaction and what it sends`, 400)
    return priced(fee(coin), coin)
  }
  return { ask, asked }
}

describe('Max', () => {
  it('sends a token the fee isn’t paid in whole, in one quote', async () => {
    const r = relayer({ eth: 10n ** 18n, usdc: 0n }, { ETH: [5n], USDC: [5n] })
    const got = await quoteAll({ to, amount: 1500n, token: getAddress('0x00000000000000000000000000000000000f2057') }, 1500n, null, r.ask)
    expect([got.transfer.amount, got.less, r.asked]).toEqual([1500n, false, [{ amount: 1500n }]])
  })

  it('sends all the ETH where the Safe’s USDC pays the fee', async () => {
    const r = relayer({ eth: 1000n, usdc: 2_000000n }, { ETH: [40n], USDC: [540000n] })
    const got = await quoteAll({ to, amount: 1000n }, 1000n, 'ETH', r.ask)
    expect([got.transfer.amount, got.less, got.quoted.quote.currency, r.asked.length]).toEqual([1000n, false, 'USDC', 1])
  })

  it('takes the fee out of the ETH where the Safe holds no USDC: the smallest amount gives the fee, then the rest is quoted in ETH', async () => {
    const r = relayer({ eth: 1000n, usdc: 0n }, { ETH: [40n], USDC: [540000n] })
    const got = await quoteAll({ to, amount: 1000n }, 1000n, 'ETH', r.ask)
    expect(got.transfer.amount).toBe(960n)
    expect(got.less).toBe(true)
    expect(got.transfer.amount + mostPaid(got.quoted.tx)).toBeLessThanOrEqual(1000n)
    expect(r.asked).toEqual([{ amount: 1000n }, { amount: 1n, currency: 'ETH' }, { amount: 960n, currency: 'ETH' }])
  })

  it('asks once more where the fee rose between the two, and gives up where it rises again', async () => {
    // the relayer refuses the balance less a fee that has since risen
    const once = relayer({ eth: 1000n, usdc: 0n }, { ETH: [40n, 40n, 45n, 45n, 45n], USDC: [9n] })
    const got = await quoteAll({ to, amount: 1000n }, 1000n, 'ETH', once.ask)
    expect([got.transfer.amount, mostPaid(got.quoted.tx)]).toEqual([955n, 45n])
    expect(once.asked.map((a) => a.amount)).toEqual([1000n, 1n, 960n, 1n, 955n])
    const twice = relayer({ eth: 1000n, usdc: 0n }, { ETH: [40n, 40n, 45n, 45n, 50n], USDC: [9n] })
    await expect(quoteAll({ to, amount: 1000n }, 1000n, 'ETH', twice.ask)).rejects.toThrow(TEXTS.moved)
    // a relayer that quotes past the balance, as the play page's stand-in does: asked again too
    let n = 0
    const past = async (_t: T, currency?: FeeCoin) => priced([40n, 40n, 45n, 45n, 45n][n++], currency ?? 'ETH')
    expect((await quoteAll({ to, amount: 1000n }, 1000n, 'ETH', past)).transfer.amount).toBe(955n)
  })

  it('takes the fee out of the relayer’s USDC where the Safe holds no ETH, and says so where the balance doesn’t cover it', async () => {
    const r = relayer({ eth: 0n, usdc: 10_000000n }, { ETH: [40n], USDC: [540000n] })
    const got = await quoteAll({ to, amount: 10_000000n, token: usdc }, 10_000000n, 'USDC', r.ask)
    expect([got.transfer.amount, got.less, got.quoted.quote.currency]).toEqual([9_460000n, true, 'USDC'])
    const dust = relayer({ eth: 0n, usdc: 300000n }, { ETH: [40n], USDC: [540000n] })
    await expect(quoteAll({ to, amount: 300000n, token: usdc }, 300000n, 'USDC', dust.ask)).rejects.toThrow('too little USDC')
  })

  it('keeps transport failures and rejected quote checks visible without changing the amount', async () => {
    for (const error of [new Error('offline'), new Refused('changed transaction'), new RelayerError('The relayer: unsupported token', 400)]) {
      for (const failAt of [1, 3]) {
        let calls = 0
        const ask = async () => {
          if (++calls === failAt) throw error
          return priced(40n, 'ETH')
        }
        await expect(quoteAll({ to, amount: 1000n }, 1000n, 'ETH', ask)).rejects.toBe(error)
        expect(calls).toBe(failAt)
      }
    }
  })

  it('refuses where the balance is no more than the fee', async () => {
    const ask = async (t: T, currency?: FeeCoin) => (t.amount === 1n && currency ? priced(1000n, currency) : Promise.reject(new RelayerError('The relayer: the Safe holds too little ETH to pay for this transaction and what it sends', 400)))
    await expect(quoteAll({ to, amount: 1000n }, 1000n, 'ETH', ask)).rejects.toThrow(TEXTS.noRoom('ETH'))
  })
})
