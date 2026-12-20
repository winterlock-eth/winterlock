// All of a balance, as Send's Max sends it (the share slider's last stop, screens/send.tsx). The
// relayer takes its fee in its USDC where the Safe holds enough of it for the fee and what the
// transaction sends, else in ETH where that holds, and refuses the quote where neither does (the
// relayer's quote.ts: "USDC first"). So all of the Safe's ETH, or all of the relayer's USDC, is
// quoted whole first: where the Safe holds enough of the other coin, the fee comes out of that and
// the whole balance goes. Where the relayer refuses it, or takes the fee in the coin sent, the fee
// comes out of the amount: the smallest amount, quoted in that coin, gives the fee; the balance
// less the fee is quoted in that coin; and both once more where the fee rose between the two (the
// gas price moved), which the relayer refuses or quotes past the balance. Any other token goes
// whole: the relayer never takes its fee in it.

import { isLowBalanceRefusal } from './flat-relay'
import type { Transfer } from './flows'
import { Refused } from './keylog'
import { RelayerError } from './relayer'
import { type SafeTx, mostPaid } from './safe'

/** The coins the relayer takes its fee in. */
export type FeeCoin = 'ETH' | 'USDC'

/** What a quote gives that this reads: the SafeTx with its refund, and the coin it pays in. */
export interface Priced {
  tx: SafeTx
  quote: { currency: FeeCoin }
}

// Only a declined balance check justifies changing the amount. Preserve transport,
// validation and account errors for the review screen. The relayer currently sends text.
function insufficientBalance(e: unknown): boolean {
  if (!(e instanceof RelayerError) || e.status < 400 || e.status >= 500) return false
  const said = /^The relayer: (.*)$/i.exec(e.message)?.[1]
  return !!said && isLowBalanceRefusal(said)
}

/** A transfer of all of `balance`, as `t` asks it, quoted through `ask` (in `currency` where it
 * names one); `coin`: the fee's coin the transfer sends, null for any other token. The transfer
 * as quoted, its quote, and `less`: the fee came out of the amount. */
export async function quoteAll<T extends Transfer, Q extends Priced>(t: T, balance: bigint, coin: FeeCoin | null, ask: (t: T, currency?: FeeCoin) => Promise<Q>): Promise<{ transfer: T; quoted: Q; less: boolean }> {
  if (!coin) return { transfer: t, quoted: await ask(t), less: false }
  try {
    const q = await ask(t)
    if (q.quote.currency !== coin || t.amount + mostPaid(q.tx) <= balance) return { transfer: t, quoted: q, less: false }
  } catch (e) {
    if (!insufficientBalance(e)) throw e
  }
  for (let i = 0; i < 2; i++) {
    const fee = mostPaid((await ask({ ...t, amount: 1n }, coin)).tx)
    const amount = balance - fee
    if (amount <= 0n) throw new Refused(TEXTS.noRoom(coin))
    try {
      const q = await ask({ ...t, amount }, coin)
      if (amount + mostPaid(q.tx) <= balance) return { transfer: { ...t, amount }, quoted: q, less: true }
    } catch (e) {
      if (!insufficientBalance(e)) throw e
    }
  }
  throw new Refused(TEXTS.moved)
}

export const TEXTS = {
  /** the balance doesn't cover the relayer's fee */
  noRoom: (coin: FeeCoin) => `The ${coin} here doesn’t cover the relayer’s fee for sending it.`,
  /** the fee rose twice while it was asked */
  moved: 'The relayer’s fee changed while it was asked. Choose Review again.',
}
