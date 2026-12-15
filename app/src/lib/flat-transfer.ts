// The ordinary local wallet sends ETH to addresses without code. No site
// parameters, arbitrary calldata, token approvals or user-supplied gas terms.
import { type Address, getAddress, isAddress, zeroAddress } from 'viem'
import type { FlatAccount, Local } from './flat-owner'
import { quoteFlat } from './flat-relay'
import { addressBook, lookAlike, sentTo } from './recipient-book'
import { parseUnits, safeTx } from './safe'
import { listHits } from './warning-lists'

function recipient(wallet: FlatAccount, input: string) {
  const raw = input.trim()
  if (!isAddress(raw)) throw new Error('Enter a complete Ethereum address with a valid checksum or in lower case.')
  const to = getAddress(raw)
  if (to === zeroAddress || to === wallet.safe || to === wallet.owner)
    throw new Error('Choose a recipient other than the zero address, this Safe or its owner.')
  return to
}

export function transferIntent(wallet: FlatAccount, input: string, amount: string) {
  const to = recipient(wallet, input)
  if (!/^\d{1,60}(\.\d{1,18})?$/.test(amount.trim()))
    throw new Error('Enter an ETH amount with a decimal point if needed and up to 18 decimal places.')
  const value = parseUnits(amount, 18)
  if (value <= 0n || value > wallet.balance) throw new Error('Enter a positive amount within your Safe balance.')
  if (wallet.cosigner || wallet.held) throw new Error('This transfer requires a single-owner Safe without a held payment.')
  const { tree, nonce } = wallet
  if (tree && nonce < BigInt(tree.start)) throw new Error('The one-time key starts after this nonce.')
  return { tx: safeTx({ to, value, nonce }), tree: tree && nonce < BigInt(tree.start + 2) ? tree : undefined }
}

// Check again under the signing lock and before resubmitting saved bytes.
export async function checkTransferTarget(db: IDBDatabase, local: Local, wallet: FlatAccount, to: Address, receiver?: Address) {
  recipient(wallet, to)
  const [code, hits] = await Promise.all([
    local.client.getCode({ address: to }),
    listHits(db, { addresses: receiver && receiver !== zeroAddress ? [to, receiver] : [to] }),
  ])
  if (code && code !== '0x') throw new Error('This local wallet only sends ETH to addresses without code.')
  if (hits.length) throw new Error(`${hits[0].value} is on the ${hits[0].list.name} warning list. Check the recipient and fee address.`)
}

export async function reviewTransfer(db: IDBDatabase, local: Local, wallet: FlatAccount, to: string, amount: string) {
  const { tx, tree } = transferIntent(wallet, to, amount)
  await checkTransferTarget(db, local, wallet, tx.to)
  const [quote, book, sent] = await Promise.all([
    quoteFlat(local.chain, wallet, tx), addressBook(db), sentTo(db),
  ])
  if (quote) await checkTransferTarget(db, local, wallet, tx.to, quote.receiver)
  const addresses = new Set([wallet.safe, wallet.owner, ...book.map(e => e.address), ...sent.map(e => e.address)])
  const known = addresses.has(tx.to)
  const similar = known ? [] : [...addresses].filter(a => lookAlike(tx.to, a))
  return { wallet, tx, tree, quote, known, similar }
}

export type TransferReview = Awaited<ReturnType<typeof reviewTransfer>>
