// A Safe's activity: its executed transactions and the transfers in and out of it, newest first, a
// page at a time, from Safe's Transaction Service (GET /v2/safes/{safe}/all-transactions/). That
// list stays at the Transaction Service when Safe's Queue Service takes over the queue (#55): the
// service indexes executions from the chain, so a transaction that never was a proposal there, as
// the relayer sends them, is listed too.
//
// Asked only while the service is on in Settings (services.ts) and on a chain it serves; nothing
// else is asked in its place. What it lists is read as public data from a party that may be wrong:
// a transaction of the Safe's own (a multisig or a module's) is decoded here from its fields
// (safe.ts, decode), not from the service's decoding; a transfer in or out outside them is the
// service's record of it, as is a token's symbol and decimals; a transfer of nothing is left out,
// as address poisoning sends them; a row that doesn't parse, or isn't this Safe's, is left out.

import { type Address, getAddress, isAddress, isAddressEqual, isHex, size } from 'viem'
import { type ChainConfig, chainById } from './chains'
import type { Hex } from './db'
import type { OwnerChange } from './owner-calls'
import { type Decoded, decode, fromService } from './safe'
import { Service, ServiceError } from './service'
import { SAFE_SERVICE_ID, serviceOn } from './services'

/** What an entry was: sent, received, a change of the Safe's signers or threshold, a call (a
 * site's, or any other contract's), a batch of calls, or anything else. */
export type ActivityKind = 'sent' | 'received' | 'signers' | 'call' | 'batch' | 'other'

export interface ActivityAmount {
  /** in the smallest unit (ETH: wei) */
  value: bigint
  decimals: number
  /** "ETH", or the token's own symbol as the service gives it, if it is plain text */
  symbol: string
  /** the token's contract; null for ETH */
  token: Address | null
}

export interface ActivityEntry {
  /** unique in the list: the SafeTx hash, a module transaction's or a transfer's id at the service */
  id: string
  kind: ActivityKind
  /** for 'signers', the change; for 'other', a rejection (a cancel: 0 ETH to the Safe itself) or a
   * change of the Safe's modules, guard or fallback handler */
  change?: OwnerChange['kind'] | 'rejection' | 'settings'
  /** for 'batch', how many calls */
  calls?: number
  /** what was sent or received, where there is an amount */
  amount: ActivityAmount | null
  /** who sent it, who got it, the contract called, the signer added, removed or put in */
  party: Address | null
  /** when it was executed, in milliseconds since 1970 */
  at: number
  /** the chain's transaction */
  hash: Hex
  /** its page on the chain's explorer */
  explorer: string | null
  /** false where the Safe's call failed (Safe's ExecutionFailure) */
  ok: boolean
}

/** Why a page couldn't be read: the service didn't answer, it asked to wait (HTTP 429), it
 * answered another HTTP status, or what it sent isn't a list. */
export type ActivityFailure = 'down' | 'rate-limit' | 'http' | 'unreadable'

export type ActivityPage =
  /** `next`: the offset of the next page, or null after the last */
  | { status: 'ok'; entries: ActivityEntry[]; next: number | null }
  /** Safe's service is switched off in Settings: it wasn't asked */
  | { status: 'off' }
  /** Safe runs no Transaction Service on the chain (chains.ts): nothing was asked */
  | { status: 'unserved' }
  | { status: 'failed'; reason: ActivityFailure; code?: number; retryAfter?: number }

/** The page's size: the service's default for this list (at most 100). */
export const PAGE_SIZE = 20

/** A page of the Safe's activity from `offset` on (0: the newest). */
export async function readActivity(db: IDBDatabase, chainId: number, safe: Address, offset = 0, limit = PAGE_SIZE): Promise<ActivityPage> {
  const c = chainById(chainId)
  if (!c.service) return { status: 'unserved' }
  if (!(await serviceOn(db, SAFE_SERVICE_ID))) return { status: 'off' }
  let page: any
  try {
    page = await new Service(c.service).allTransactions(safe, offset, limit)
  } catch (e) {
    if (!(e instanceof ServiceError) || e.status === undefined) return { status: 'failed', reason: 'down' }
    if (e.status === 429) return { status: 'failed', reason: 'rate-limit', code: 429, retryAfter: e.retryAfter }
    return { status: 'failed', reason: 'http', code: e.status }
  }
  if (!page || typeof page !== 'object' || !Array.isArray(page.results)) return { status: 'failed', reason: 'unreadable' }
  const entries = (page.results as unknown[]).flatMap((r) => entriesOf(r, safe, c))
  // newest first, as the service orders them; the same moment keeps the service's order
  entries.sort((a, b) => b.at - a.at)
  return { status: 'ok', entries, next: nextOffset(page.next, offset, limit) }
}

/** The offset of the next page from the service's `next` link, or null: the service pages by the
 * chain's transactions, and one can give more than one entry, so the offset is its own, not a
 * count of the entries read. */
function nextOffset(next: unknown, offset: number, limit: number): number | null {
  if (typeof next !== 'string' || !next) return null
  try {
    const n = Number(new URL(next).searchParams.get('offset'))
    if (Number.isSafeInteger(n) && n > offset) return n
  } catch {
    /* the offset after this page */
  }
  return offset + limit
}

const same = (a: unknown, b: Address) => typeof a === 'string' && isAddress(a, { strict: false }) && isAddressEqual(a as Address, b)
const address = (a: unknown): Address | null => (typeof a === 'string' && isAddress(a, { strict: false }) ? getAddress(a) : null)
const txHash = (h: unknown): Hex | null => (typeof h === 'string' && isHex(h) && size(h) === 32 ? (h as Hex) : null)
const time = (d: unknown): number | null => {
  const t = typeof d === 'string' ? Date.parse(d) : NaN
  return Number.isFinite(t) ? t : null
}
const explorerOf = (c: ChainConfig, hash: Hex) => (c.explorer ? `${c.explorer}/tx/${hash}` : null)
const eth = (value: bigint): ActivityAmount => ({ value, decimals: 18, symbol: 'ETH', token: null })

/** A token's symbol and decimals from the service's record of it, if they are plain text and a
 * whole number of decimals; the symbol "tokens" where it isn't plain text, as the home says it. */
function tokenOf(info: any, token: Address): Omit<ActivityAmount, 'value'> | null {
  const decimals = info?.decimals
  if (!Number.isInteger(decimals) || decimals < 0 || decimals > 77) return null
  const symbol = typeof info.symbol === 'string' && /^[\x20-\x7e]{1,16}$/.test(info.symbol) ? info.symbol : 'tokens'
  return { decimals, symbol, token }
}

/** The entries one row of the service's list gives: none where it doesn't parse. */
function entriesOf(r: any, safe: Address, c: ChainConfig): ActivityEntry[] {
  try {
    if (r?.txType === 'MULTISIG_TRANSACTION' || r?.txType === 'MODULE_TRANSACTION') {
      const e = ownEntry(r, safe, c)
      return e ? [e] : []
    }
    if (r?.txType === 'ETHEREUM_TRANSACTION') return transferEntries(r, safe, c)
  } catch {
    /* a row that doesn't parse */
  }
  return []
}

/** A transaction of the Safe's own, executed: a multisig transaction, or a module's. */
function ownEntry(r: any, safe: Address, c: ChainConfig): ActivityEntry | null {
  const multisig = r.txType === 'MULTISIG_TRANSACTION'
  if (!same(r.safe, safe) || (multisig && r.isExecuted !== true)) return null
  const hash = txHash(r.transactionHash)
  const at = time(r.executionDate)
  if (!hash || at === null) return null
  // a module's transaction has no nonce; decode doesn't read it
  const tx = fromService({ ...r, nonce: multisig ? r.nonce : 0 })
  const id = String((multisig ? r.safeTxHash : r.moduleTransactionId) ?? hash)
  const base = { id, at, hash, explorer: explorerOf(c, hash), ok: r.isSuccessful !== false }
  return { ...base, ...whatItDid(decode(tx, safe).decoded, tx.to, tx.value, r.transfers) }
}

/** An own transaction's kind, other party and amount, from its decoding. An ERC-20 transfer's
 * symbol and decimals are the service's record of the token, among the transaction's transfers. */
function whatItDid(d: Decoded, to: Address, value: bigint, transfers: unknown): Pick<ActivityEntry, 'kind' | 'change' | 'calls' | 'amount' | 'party'> {
  switch (d.kind) {
    case 'eth':
      return d.value > 0n ? { kind: 'sent', amount: eth(d.value), party: d.to } : { kind: 'other', amount: null, party: d.to }
    case 'erc20': {
      const t = Array.isArray(transfers) ? transfers.find((x: any) => same(x?.tokenAddress, d.token)) : undefined
      const token = tokenOf(t?.tokenInfo, d.token)
      return { kind: 'sent', amount: token ? { ...token, value: d.amount } : null, party: d.to }
    }
    case 'owners': {
      const ch = d.change
      const party = ch.kind === 'add' || ch.kind === 'remove' ? ch.owner : ch.kind === 'swap' ? ch.newOwner : null
      return { kind: 'signers', change: ch.kind, amount: null, party }
    }
    case 'batch':
      return { kind: 'batch', calls: d.calls.length, amount: null, party: null }
    case 'cancel':
      return { kind: 'other', change: 'rejection', amount: null, party: null }
    case 'self':
      return { kind: 'other', change: 'settings', amount: null, party: null }
    default:
      // an allowance, an approval, another Safe's transaction, any other call: what it pays in ETH
      return { kind: 'call', amount: value > 0n ? eth(value) : null, party: to }
  }
}

/** The transfers in and out of the Safe in a transaction that isn't its own: each one an entry. */
function transferEntries(r: any, safe: Address, c: ChainConfig): ActivityEntry[] {
  const hash = txHash(r.txHash)
  if (!hash || !Array.isArray(r.transfers)) return []
  const out: ActivityEntry[] = []
  r.transfers.forEach((t: any, i: number) => {
    const from = address(t?.from)
    const to = address(t?.to)
    if (!from || !to) return
    const inbound = isAddressEqual(to, safe)
    if (inbound === isAddressEqual(from, safe)) return
    const at = time(t.executionDate ?? r.executionDate)
    if (at === null) return
    let amount: ActivityAmount | null = null
    if (t.type === 'ETHER_TRANSFER' || t.type === 'ERC20_TRANSFER') {
      const value = typeof t.value === 'string' && /^\d+$/.test(t.value) ? BigInt(t.value) : null
      // nothing moved: what address poisoning sends, to put a look-alike in the list
      if (value === null || value === 0n) return
      if (t.type === 'ETHER_TRANSFER') amount = eth(value)
      else {
        const token = address(t.tokenAddress)
        const info = token ? tokenOf(t.tokenInfo, token) : null
        amount = info ? { ...info, value } : null
      }
    } else if (t.type !== 'ERC721_TRANSFER') return
    out.push({
      id: String(t.transferId ?? `${hash}:${i}`),
      kind: inbound ? 'received' : 'sent',
      amount,
      party: inbound ? from : to,
      at,
      hash,
      explorer: explorerOf(c, hash),
      ok: true,
    })
  })
  return out
}

/** The day an entry falls on, in this browser's time zone: its key ("2026-12-13") and its heading,
 * "Today", "Yesterday", or the date ("Fri 11 Dec", with the year when it isn't this year's). */
export function dayOf(at: number, now = Date.now()): { key: string; label: string } {
  const d = new Date(at)
  const key = `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`
  const today = new Date(now)
  const yesterday = new Date(today.getFullYear(), today.getMonth(), today.getDate() - 1)
  const sameDay = (a: Date, b: Date) => a.getFullYear() === b.getFullYear() && a.getMonth() === b.getMonth() && a.getDate() === b.getDate()
  if (sameDay(d, today)) return { key, label: 'Today' }
  if (sameDay(d, yesterday)) return { key, label: 'Yesterday' }
  const label = d.toLocaleDateString('en-GB', { weekday: 'short', day: 'numeric', month: 'short', ...(d.getFullYear() === today.getFullYear() ? {} : { year: 'numeric' }) })
  return { key, label: label.replace(',', '') }
}

/** Entries grouped by day, in the order given (newest first). */
export function byDay(entries: ActivityEntry[], now = Date.now()): { key: string; label: string; entries: ActivityEntry[] }[] {
  const out: { key: string; label: string; entries: ActivityEntry[] }[] = []
  for (const e of entries) {
    const d = dayOf(e.at, now)
    const last = out[out.length - 1]
    if (last?.key === d.key) last.entries.push(e)
    else out.push({ ...d, entries: [e] })
  }
  return out
}
