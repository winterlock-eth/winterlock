// The flat wallet's reviews before signing. A transfer sends ETH to an address without code, or
// a listed token to its recipient (flat-tokens.ts). A call, or a site's token payment, is reviewed
// here for site requests (flat-dapps.ts); its parameters come from the caller. No user-supplied gas
// terms.
import { type Address, type Hex, getAddress } from 'viem'
import { type FlatAccount, type Local, checkPhoneVote } from './flat-owner'
import {
  type FlatIntent, checkIntentLive, checkIntentTarget, checkTransferTarget, checkedIntent, intentTx, parseRecipient,
} from './flat-intent'
import { quoteFlat, withFlatRefund } from './flat-relay'
import type { FlatToken } from './flat-tokens'
import { checkKnownAddress } from './recipient-book'
import { parseUnits } from './safe'

export { checkTransferTarget }

/** The reviewed one-time key for the wallet's nonce, if it signs there. */
function treeAt(wallet: FlatAccount) {
  if (wallet.cosigner || wallet.held) throw new Error('This transfer requires a single-owner Safe without a held payment.')
  const { tree, nonce } = wallet
  if (tree && nonce < BigInt(tree.start)) throw new Error('The one-time key starts after this nonce.')
  return tree && nonce < BigInt(tree.start + 2) ? tree : undefined
}

/** ETH without a token, else the token's amount in its units, at the displayed Safe nonce. */
export function transferIntent(wallet: FlatAccount, input: string, amount: string, token?: FlatToken) {
  const to = parseRecipient(wallet, input)
  const decimals = token?.decimals ?? 18
  const unit = token?.symbol ?? 'ETH'
  const fraction = decimals ? `(\\.\\d{1,${decimals}})?` : ''
  if (!new RegExp(`^\\d{1,60}${fraction}$`).test(amount.trim()))
    throw new Error(decimals
      ? `Enter a ${unit} amount with a decimal point if needed and up to ${decimals} decimal places.`
      : `Enter a whole ${unit} amount.`)
  const value = parseUnits(amount, decimals)
  if (value <= 0n || (!token && value > wallet.balance)) throw new Error('Enter a positive amount within your Safe balance.')
  if (token && to === getAddress(token.address)) throw new Error('Choose a recipient other than the token contract.')
  const tree = treeAt(wallet)
  const { nonce } = wallet
  const intent: FlatIntent = token ? { kind: 'erc20', nonce, token, to, amount: value } : { kind: 'eth', nonce, to, value }
  return { intent, tx: intentTx(intent, wallet.safe), tree }
}

/** Recipient or target checks, the live checks, the relayer's quote, then the address book and
 * look-alikes of whoever receives the value or the call. Where a phone signs, what it would refuse is
 * refused here, before its code shows. `own`: for the person's own account to send (flat-owner.ts,
 * signOwnPayment): no relayer is asked, and the review has no quote. */
async function review(db: IDBDatabase, local: Local, wallet: FlatAccount, intent: FlatIntent, tree: FlatAccount['tree'], site?: string, own = false) {
  const tx = intentTx(intent, wallet.safe)
  await checkIntentTarget(db, local, wallet, intent)
  await checkIntentLive(local, wallet, intent)
  const to = intent.kind === 'cancel' ? wallet.safe : intent.to
  const [quote, { known, similar }] = await Promise.all([
    own ? undefined : quoteFlat(local.chain, wallet, tx), checkKnownAddress(db, [wallet.safe, wallet.owner], to),
  ])
  if (quote) await checkIntentTarget(db, local, wallet, intent, quote.receiver)
  await checkPhoneVote(db, local.chain, wallet, quote ? withFlatRefund(tx, quote) : tx, site)
  return { wallet, intent, tx, tree, quote, known, similar }
}

export async function reviewTransfer(db: IDBDatabase, local: Local, wallet: FlatAccount, to: string, amount: string, token?: FlatToken, own = false) {
  const { intent, tree } = transferIntent(wallet, to, amount, token)
  return review(db, local, wallet, intent, tree, undefined, own)
}

export type TransferReview = Awaited<ReturnType<typeof reviewTransfer>>

/** A contract call from the Safe, operation 0, for a site request. The result is the explicit
 * reviewed object to sign: pass its intent, quote, tree and wallet to flatPayment. */
export async function reviewCall(db: IDBDatabase, local: Local, wallet: FlatAccount, call: { to: Address; value: bigint; data: Hex }, site?: string) {
  const tree = treeAt(wallet)
  const intent = checkedIntent(local.chain, wallet, { kind: 'call', nonce: wallet.nonce, ...call })
  if (intent.kind !== 'call' || intent.value > wallet.balance) throw new Error('The call’s value is more than your Safe balance.')
  return review(db, local, wallet, intent, tree, site)
}

export type CallReview = Awaited<ReturnType<typeof reviewCall>>

/** A site's transfer(address,uint256) on a listed token (flat-site-tx.ts, siteIntent): the same
 * review as the wallet's own token payment. */
export async function reviewTokenCall(db: IDBDatabase, local: Local, wallet: FlatAccount, token: FlatToken, to: Address, amount: bigint, site?: string) {
  const tree = treeAt(wallet)
  const intent = checkedIntent(local.chain, wallet, { kind: 'erc20', nonce: wallet.nonce, token, to, amount })
  return review(db, local, wallet, intent, tree, site)
}
