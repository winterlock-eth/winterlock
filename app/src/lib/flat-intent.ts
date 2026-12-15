// Typed intents for the flat signing path. Each kind fixes its Safe transaction's shape, its
// checks before signing and its rule for the outcome. Never a delegatecall; gas terms come only
// from a reviewed relayer quote (flat-relay.ts).
//   eth     a direct ETH payment to an address without code
//   erc20   exactly transfer(address,uint256) on a listed token (flat-tokens.ts), value 0
//   call    value and calldata, operation 0, to any target but the Safe and what controls it
//   cancel  the zero-value self-call at a pending nonce
import {
  type Address, type Hex, type TransactionReceipt, encodeFunctionData, getAddress, isAddress, isHex,
  parseAbi, parseEventLogs, toHex, zeroAddress,
} from 'viem'
import type { FlatAccount, Local } from './flat-owner'
import { type FlatToken, listedToken } from './flat-tokens'
import { ERC20_ABI, MAX_UINT256, SAFE_ABI, type SafeTx, cancelTx, safeTx } from './safe'
import { MODULES_ABI, SENTINEL, SLOTS, slotAddress } from './safe-settings'
import { listHits } from './warning-lists'

export type FlatIntent =
  | { kind: 'eth'; nonce: bigint; to: Address; value: bigint }
  | { kind: 'erc20'; nonce: bigint; token: FlatToken; to: Address; amount: bigint }
  | { kind: 'call'; nonce: bigint; to: Address; value: bigint; data: Hex }
  | { kind: 'cancel'; nonce: bigint }

/** An intent in a sealed record (JSON). Its nonce is the record's Safe transaction's. */
export type StoredIntent =
  | { kind: 'eth'; to: Address; value: string }
  | { kind: 'erc20'; token: FlatToken; to: Address; amount: string }
  | { kind: 'call'; to: Address; value: string; data: Hex }
  | { kind: 'cancel' }

type Wallet = Pick<FlatAccount, 'safe' | 'owner'>

const TRANSFER_EVENT = parseAbi(['event Transfer(address indexed from, address indexed to, uint256 value)'])
const NOT_TYPED = 'Only a direct local ETH payment or a cancellation can be signed from a bare Safe transaction.'

/** The Safe transaction of an intent, without relayer terms. */
export function intentTx(intent: FlatIntent, safe: Address): SafeTx {
  const { nonce } = intent
  switch (intent.kind) {
    case 'eth': return safeTx({ to: intent.to, value: intent.value, nonce })
    case 'erc20': return safeTx({
      to: intent.token.address, nonce,
      data: encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [intent.to, intent.amount] }),
    })
    case 'call': return safeTx({ to: intent.to, value: intent.value, data: intent.data, nonce })
    case 'cancel': return cancelTx(safe, nonce)
  }
}

/** A bare Safe transaction is an ETH payment, or the self-call that cancels. Anything else needs
 * its kind spelled out. */
export function bareIntent(tx: SafeTx, safe: Address): FlatIntent {
  if (tx.data !== '0x' || tx.operation || tx.safeTxGas || tx.baseGas || tx.gasPrice || tx.gasToken !== zeroAddress ||
      tx.refundReceiver !== zeroAddress) throw new Error(NOT_TYPED)
  const to = getAddress(tx.to)
  return to === safe && tx.value === 0n ? { kind: 'cancel', nonce: tx.nonce } : { kind: 'eth', nonce: tx.nonce, to, value: tx.value }
}

export function storeIntent(intent: FlatIntent): StoredIntent {
  switch (intent.kind) {
    case 'eth': return { kind: 'eth', to: intent.to, value: String(intent.value) }
    case 'erc20': return { kind: 'erc20', token: { ...intent.token }, to: intent.to, amount: String(intent.amount) }
    case 'call': return { kind: 'call', to: intent.to, value: String(intent.value), data: intent.data }
    case 'cancel': return { kind: 'cancel' }
  }
}

const uint = (s: string) => {
  if (!/^\d{1,78}$/.test(s) || BigInt(s) > MAX_UINT256) throw new Error('Damaged saved intent.')
  return BigInt(s)
}

/** The intent of a saved approval, checked against its signed Safe transaction. A record from
 * before typed intents holds a bare ETH payment or a cancellation. */
export function loadIntent(stored: StoredIntent | undefined, tx: SafeTx, safe: Address): FlatIntent {
  const base = { ...tx, safeTxGas: 0n, baseGas: 0n, gasPrice: 0n, gasToken: zeroAddress, refundReceiver: zeroAddress }
  if (!stored) return bareIntent(base, safe)
  const { nonce } = tx
  const intent: FlatIntent =
    stored.kind === 'eth' ? { kind: 'eth', nonce, to: getAddress(stored.to), value: uint(stored.value) }
      : stored.kind === 'erc20' ? { kind: 'erc20', nonce, token: { ...stored.token, address: getAddress(stored.token.address) }, to: getAddress(stored.to), amount: uint(stored.amount) }
        : stored.kind === 'call' ? { kind: 'call', nonce, to: getAddress(stored.to), value: uint(stored.value), data: stored.data }
          : stored.kind === 'cancel' ? { kind: 'cancel', nonce }
            : (() => { throw new Error('Unknown saved intent.') })()
  const expected = intentTx(intent, safe)
  if (expected.to !== getAddress(tx.to) || expected.value !== tx.value || expected.data.toLowerCase() !== tx.data.toLowerCase() ||
      expected.operation !== tx.operation) throw new Error('The saved intent does not match its signed transaction.')
  return intent
}

/** The address the intent pays or calls: what the address book and look-alike checks compare. */
export function payee(intent: FlatIntent): Address | undefined {
  return intent.kind === 'cancel' ? undefined : intent.to
}

const address = (a: string) => {
  if (typeof a !== 'string' || !isAddress(a, { strict: false })) throw new Error('Invalid address in the intent.')
  return getAddress(a)
}

/** Checks that need no network. Returns the intent with checksummed addresses and the token
 * exactly as listed. The kind fixes everything else in the Safe transaction. */
export function checkedIntent(chain: number, wallet: Wallet, intent: FlatIntent): FlatIntent {
  const { safe, owner } = wallet
  const { nonce } = intent
  if (typeof nonce !== 'bigint' || nonce < 0n) throw new Error('Invalid Safe nonce.')
  const amount = (v: unknown) => typeof v === 'bigint' && v >= 0n && v <= MAX_UINT256
  switch (intent.kind) {
    case 'eth': {
      const to = address(intent.to)
      if (to === zeroAddress || to === safe || to === owner || !amount(intent.value) || intent.value === 0n)
        throw new Error('Only a direct local ETH payment with optional relayer terms is supported.')
      return { kind: 'eth', nonce, to, value: intent.value }
    }
    case 'erc20': {
      const token = listedToken(chain, address(intent.token.address))
      if (!token || token.symbol !== intent.token.symbol || token.decimals !== intent.token.decimals)
        throw new Error('This token is not on the wallet’s list for this network.')
      const to = address(intent.to)
      if (to === zeroAddress || to === safe || to === owner || to === token.address)
        throw new Error('Choose a recipient other than the zero address, this Safe, its owner or the token.')
      if (!amount(intent.amount) || intent.amount === 0n) throw new Error('Enter a positive token amount.')
      return { kind: 'erc20', nonce, token, to, amount: intent.amount }
    }
    case 'call': {
      const to = address(intent.to)
      if (to === zeroAddress || to === safe || to === owner)
        throw new Error('A call goes to an address other than the zero address, this Safe or its owner.')
      if (!amount(intent.value) || typeof intent.data !== 'string' || !isHex(intent.data, { strict: true }) || intent.data.length % 2)
        throw new Error('Invalid call value or data.')
      return { kind: 'call', nonce, to, value: intent.value, data: intent.data.toLowerCase() as Hex }
    }
    case 'cancel':
      return { kind: 'cancel', nonce }
    default:
      throw new Error('Unknown intent.')
  }
}

export function parseRecipient(wallet: Wallet, input: string) {
  const raw = input.trim()
  if (!isAddress(raw)) throw new Error('Enter a complete Ethereum address with a valid checksum or in lower case.')
  const to = getAddress(raw)
  if (to === zeroAddress || to === wallet.safe || to === wallet.owner)
    throw new Error('Choose a recipient other than the zero address, this Safe or its owner.')
  return to
}

async function warned(db: IDBDatabase, addresses: Address[], receiver?: Address) {
  const hits = await listHits(db, { addresses: receiver && receiver !== zeroAddress ? [...addresses, receiver] : addresses })
  if (hits.length) throw new Error(`${hits[0].value} is on the ${hits[0].list.name} warning list. Check the recipient and fee address.`)
}

/** The ETH path's recipient: no code. Check again under the signing lock and before resubmitting
 * saved bytes. */
export async function checkTransferTarget(db: IDBDatabase, local: Local, wallet: Wallet, to: Address, receiver?: Address) {
  parseRecipient(wallet, to)
  const [code] = await Promise.all([local.client.getCode({ address: to }), warned(db, [to], receiver)])
  if (code && code !== '0x') throw new Error('Choose an address without code for this ETH payment.')
}

/** The recipient checks of each kind: warning lists on whoever receives value or a call, and the
 * relayer's fee address. A token recipient may have code. */
export async function checkIntentTarget(db: IDBDatabase, local: Local, wallet: Wallet, input: FlatIntent, receiver?: Address) {
  const intent = checkedIntent(local.chain, wallet, input)
  switch (intent.kind) {
    case 'eth': return checkTransferTarget(db, local, wallet, intent.to, receiver)
    case 'erc20': return warned(db, [intent.to, intent.token.address], receiver)
    case 'call': return warned(db, [intent.to], receiver)
    case 'cancel': return warned(db, [], receiver)
  }
}

const TRUE = toHex(1, { size: 32 })
const MODULE_PAGE = 50n
const MODULE_PAGES = 20

/** What controls the Safe at this block: the Safe, its owner, guard, module guard (Safe 1.5.0),
 * fallback handler and every enabled module. A call to one could change the Safe's policy with a
 * single approval, so a call never goes there. Policy changes have their own flows. */
async function controllers(local: Local, wallet: Wallet, blockNumber?: bigint) {
  const { client } = local
  const at = { address: wallet.safe, blockNumber }
  const words = await Promise.all([SLOTS.guard, SLOTS.moduleGuard, SLOTS.fallbackHandler].map(slot => client.getStorageAt({ ...at, slot })))
  const out = new Set<Address>([wallet.safe, wallet.owner])
  for (const word of words) {
    const a = slotAddress(word)
    if (a) out.add(a)
  }
  let start: Address = SENTINEL
  for (let page = 0; ; page++) {
    if (page === MODULE_PAGES) throw new Error('This Safe has too many modules to check a call.')
    const [modules, next] = await client.readContract({ ...at, abi: MODULES_ABI, functionName: 'getModulesPaginated', args: [start, MODULE_PAGE] })
    for (const m of modules) out.add(getAddress(m))
    if (next === zeroAddress || getAddress(next) === SENTINEL) return out
    start = next
  }
}

/** Live checks that disclose no signature: a token payment's token has code and the decimals it is
 * listed with, the Safe holds the amount, and transfer from the Safe returns true; a call goes to
 * nothing that controls the Safe at `blockNumber` (the signing block) and does not revert from the
 * Safe. Run under the signing lock before signing and before resubmitting. */
export async function checkIntentLive(local: Local, wallet: Wallet, input: FlatIntent, blockNumber?: bigint) {
  const intent = checkedIntent(local.chain, wallet, input)
  const { client } = local
  if (intent.kind === 'erc20') {
    const { token, to, amount } = intent
    const address = token.address
    const code = await client.getCode({ address })
    if (!code || code === '0x') throw new Error(`The ${token.symbol} contract is missing on this network.`)
    const [decimals, balance] = await Promise.all([
      client.readContract({ address, abi: ERC20_ABI, functionName: 'decimals' }),
      client.readContract({ address, abi: ERC20_ABI, functionName: 'balanceOf', args: [wallet.safe] }),
    ])
    if (decimals !== token.decimals) throw new Error(`The ${token.symbol} contract reports different decimals.`)
    if (balance < amount) throw new Error(`Enter an amount within your Safe’s ${token.symbol} balance.`)
    const data = encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [to, amount] })
    const result = await client.call({ account: wallet.safe, to: address, data }).catch(() => undefined)
    if (result?.data !== TRUE) throw new Error(`The ${token.symbol} contract does not confirm this transfer.`)
  } else if (intent.kind === 'call') {
    if ((await controllers(local, wallet, blockNumber)).has(intent.to))
      throw new Error('A call cannot go to the Safe’s owner, guard, modules or fallback handler.')
    await client.call({ account: wallet.safe, to: intent.to, value: intent.value, data: intent.data }).catch(() => {
      throw new Error('This call fails when the Safe makes it.')
    })
  }
}

/** The token's Transfer from the Safe to the recipient, for the amount, inside the Safe's
 * execution of this hash. */
function transferred(receipt: TransactionReceipt, safe: Address, hash: Hex, intent: Extract<FlatIntent, { kind: 'erc20' }>) {
  const done = parseEventLogs({ abi: SAFE_ABI, eventName: 'ExecutionSuccess', logs: receipt.logs, strict: true })
    .find(log => getAddress(log.address) === safe && log.args.txHash === hash)
  if (!done) return false
  return parseEventLogs({ abi: TRANSFER_EVENT, eventName: 'Transfer', logs: receipt.logs, strict: true }).some(log =>
    getAddress(log.address) === intent.token.address && log.logIndex < done.logIndex && getAddress(log.args.from) === safe &&
    getAddress(log.args.to) === intent.to && log.args.value === intent.amount)
}

/** The outcome of an executed approval at its nonce. A token payment is paid only with the
 * token's matching Transfer; a call is paid on the Safe's ExecutionSuccess. */
export function intentOutcome(intent: FlatIntent, safe: Address, hash: Hex, receipt: TransactionReceipt, success: boolean): 'paid' | 'cancelled' | 'failed' {
  if (!success) return 'failed'
  if (intent.kind === 'cancel') return 'cancelled'
  if (intent.kind === 'erc20' && !transferred(receipt, safe, hash, intent)) return 'failed'
  return 'paid'
}

/** What a paid approval paid, as kept in the outcome history. */
export function paidSummary(intent: FlatIntent) {
  switch (intent.kind) {
    case 'eth': return { kind: 'eth' as const, to: intent.to, value: String(intent.value) }
    case 'erc20': return { kind: 'erc20' as const, to: intent.to, value: String(intent.amount), token: { ...intent.token } }
    case 'call': return { kind: 'call' as const, to: intent.to, value: String(intent.value) }
    case 'cancel': return undefined
  }
}
