// Stand-in fee options for Send on the play page (lib/send-fees.ts, SendPort.fees), a design
// option: the relayer quotes one fee and no speeds yet, so every value here is a stand-in made from
// that quote, never a quote. Normal is the review's own fee; Low and High, the tip's step and the
// fee when gas is low are shares of it; the waits are rough, longer on Ethereum than on a network
// with quicker blocks; sending when gas is low is Ethereum's alone.

import { shownAs } from '../lib/account-networks'
import type { SendFees } from '../lib/send-fees'
import type { SendReview } from '../lib/send-port'

/** Stand-in waits, in seconds, Low, Normal and High. */
const WAITS = { ethereum: [300, 60, 15], quicker: [60, 10, 3] }

/** The stand-in fee options for `review` on `chain`; none for a review with no fee. */
export async function catalogFees(chain: number, review: SendReview): Promise<SendFees | null> {
  if (!review.fee) return null
  const fee = review.fee.total
  const share = (tenths: bigint) => (fee * tenths) / 10n
  const ethereum = shownAs(chain) === 1
  const [low, normal, high] = ethereum ? WAITS.ethereum : WAITS.quicker
  return {
    speeds: { low: { total: share(6n), wait: low }, normal: { total: fee, wait: normal }, high: { total: share(15n), wait: high } },
    tip: { gwei: 0.5, total: share(2n), most: 4 },
    lowGas: ethereum ? { total: share(4n) } : null,
  }
}
