// What a site's transaction did, in one word for the submitting strip once the wallet has verified
// its receipt (lib/submit-strip.ts, screens/submit-strip.tsx): only what the wallet knows from two
// sources that agree, what the call is and what its receipt's logs show moved. The call is the app's
// own decoding (safe.ts, decode), or the bundled ERC-7730 description bound to that contract on that
// chain (erc7730.ts); never a function's name from a selector list, nor the site's words, nor how the
// moves look alone. Anything else, or in doubt, is "done".
//   sent     a plain transfer of ETH, or of a token whose Transfer to the recipient the receipt has
//   swapped  a call described as a swap, not one to another chain, and one asset left the Safe and
//            another came in. ETH that comes in leaves no log, so a swap into ETH is "done"
//   staked   a call described as staking, and something left the Safe
// The relayer's fee, paid out of the Safe in the same transaction, never counts as what left.

import { type Address, isAddressEqual } from 'viem'
import { WETH, type Log, movesOf, transfersOf } from './balance-changes'
import { registry } from './erc7730'
import { parts } from './readable'
import { type SafeTx, decode } from './safe'

export type DoneWord = 'sent' | 'swapped' | 'staked' | 'done'

const SWAP = /\bswap\b/i
/** what the registry calls a swap, or names after one, that isn't one done here */
const NOT_SWAP = /bridge|cross-chain|signer|adapter|variable/i
const STAKE = /^stake\b/i

/** The word for `tx`, executed from `safe` on `chain` with success, its receipt's `logs`. */
export async function doneWord(chain: number, safe: Address, tx: SafeTx, logs: Log[]): Promise<DoneWord> {
  if (tx.operation !== 0) return 'done'
  const same = (a: string, b: string) => isAddressEqual(a as Address, b as Address)
  const transfers = transfersOf(logs, null, WETH[chain])
  const { decoded: d } = decode(tx, safe)
  if (d.kind === 'eth') return d.value > 0n && !same(d.to, safe) ? 'sent' : 'done'
  if (d.kind === 'erc20')
    return !same(d.to, safe) && transfers.some((t) => t.asset.kind === 'erc20' && same(t.asset.token, d.token) && same(t.from, safe) && same(t.to, d.to) && t.amount > 0n) ? 'sent' : 'done'
  if (d.kind !== 'raw') return 'done'
  const [call] = parts(await registry(), {}, chain, safe, tx)
  if (!call || !('reading' in call.result) || call.result.reading.warnings.length) return 'done'
  const { intent } = call.result.reading
  const moves = movesOf(safe, transfers.filter((t) => !same(t.to, tx.refundReceiver)))
  const left = tx.value > 0n || moves.some((m) => m.out > m.in)
  if (SWAP.test(intent) && !NOT_SWAP.test(intent)) return left && moves.some((m) => m.in > m.out) ? 'swapped' : 'done'
  return STAKE.test(intent) && left ? 'staked' : 'done'
}
