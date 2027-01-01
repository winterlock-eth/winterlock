// What Send's screens read and do, through one port: the list of what can be sent, a token's
// balance, the review and the signature. Each host Send runs in gives its own: the wallet's own
// payment path, and the play page's catalog, which never signs. The screens end with the recipient,
// the exact amount as typed and the token; the host turns them into its review and signs it.

import type { Address } from 'viem'
import type { Step, Transfer } from './flows'
import type { Quotes } from './prices'
import type { OwnAccounts, RecipientCheck } from './recipients'
import type { FeeChoice, SendFees } from './send-fees'
import type { FeeCoin } from './send-max'
import type { Hit } from './warning-lists'

/** A row of Send's list: a token the account holds on `chain` (null: ETH), its balance null while
 * it is read. */
export type ListRow = { chain: number; token: Address | null; symbol: string; decimals: number; balance: bigint | null }

/** What the form hands the host at Review: the recipient, the amount as typed (exact, never parsed
 * here), the token (null: ETH), `max` where the slider's last stop set the whole balance and nothing
 * changed it since, and the balance the form showed. */
export interface SendAsk {
  to: Address
  amount: string
  token: Address | null
  max: boolean
  balance: bigint | null
  /** for the person's own account to send in place of a relayer (lib/own-send.ts): the host asks
   * no relayer, and its review has no fee */
  own?: boolean
}

/** The review the host gives back: the transfer as it will be signed, in the token's own units. */
export interface SendReview extends Transfer {
  decimals: number
  unit: string
  nonce: number
  /** the most the account pays for sending it, in `coin`, and who is paid; null where there is no fee */
  fee: { total: bigint; coin: FeeCoin; receiver: Address } | null
  /** Max, less the fee: the amount is the balance less what the fee takes of it */
  less: boolean
  /** the recipient checks (lib/recipients.ts, checkRecipient); null where they couldn't run, and
   * `checkAway` says why */
  check: RecipientCheck | null
  checkAway?: string
  /** the warning lists' entries that name the recipient or the token */
  listed: Hit[]
  /** which key signs it, in the host's words, under the review's Details; none where the host
   * doesn't say */
  key?: string
  /** false where the hold only signs it, and others' signatures must follow before it is sent (a
   * team Safe's proposal under its threshold); the hold signs and sends it where unsaid */
  sends?: boolean
  /** for the person's own account to send (SendAsk.own): no relayer sends it and the account pays no
   * fee; the hold only signs it */
  own?: boolean
}

/** Where Send's screens lead, as the host routes them. */
export interface SendPaths {
  /** the account's Home, where the list's way back leads */
  home: string
  /** Send's list, where the form's way back leads unless the host gives another */
  list: string
  /** the form on `token` (null: ETH) on `chain`, as a row of the list or "Another token" picks it */
  pick(chain: number, token: Address | null): string
}

export interface SendPort {
  /** the network sent on, and the account sent from */
  chain: number
  safe: Address
  /** the network of the Home that Send goes back to */
  homeChain: number
  /** the network's name, as the list and the review show it */
  network: string
  /** whether the list offers "Another token" */
  canOther: boolean
  /** where the screens lead */
  paths: SendPaths
  /** what the account holds that can be sent: the list shows every row, in this order */
  rows(): Promise<ListRow[]>
  /** for the token `t` (null: ETH), its symbol and decimals where they are known, and what the
   * account holds of it, null where that couldn't be read */
  token(t: Address | null): Promise<{ label: { symbol?: string; decimals?: number }; balance: bigint | null }>
  /** the prices for the dollar values; null where there are none (a test network) */
  quotes(): Promise<Quotes | null>
  /** the person's own accounts: the address book's rows and names (screens/recipients.tsx,
   * OwnAccountsContext), and whether an address is their Winterlock Wallet (lib/recipients.ts,
   * isOwnWallet) */
  own: OwnAccounts
  /** the review of what the form holds; throws with the words to show where the host refuses it */
  review(ask: SendAsk, step: Step): Promise<SendReview>
  /** whether the person's own account can send in a relayer's place (SendAsk.own): with no
   * argument, whether the host offers that at all; with what its review threw, whether that
   * refusal is one the own account gets around (the relayer refused, or didn't answer). None where
   * the host has no such way. */
  ownAfter?(refusal?: unknown): boolean
  /** the fee options for a review with a fee (lib/send-fees.ts): its speeds, a tip in steps and,
   * where the network has one, the low-gas window; none, or null, where the host gives none, and
   * the review shows no options. The review shows the choice; what is signed stays the review. */
  fees?(review: SendReview): Promise<SendFees | null>
  /** signs and sends the review; none where the host can't sign. `choice`: what the fee options
   * were set to, where the host gave them */
  sign?(review: SendReview, step: Step, choice?: FeeChoice): Promise<void>
}
