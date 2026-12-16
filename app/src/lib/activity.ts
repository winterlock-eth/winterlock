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
// service's record of it, as is what else moved in and out of the Safe in its own transaction (its
// `transfers`) and a token's symbol and decimals; a transfer of nothing is left out, as address
// poisoning sends them; a row that doesn't parse, or isn't this Safe's, is left out.
//
// A token the service gives no symbol or decimals for is asked for them at the chain's RPC, as Home
// asks (balance-changes.ts, tokenLabels: the labels this browser keeps, the rest read, the tokens the
// app knows in one call and each other token in a call of its own), once a session for each token,
// however many rows name it.
// The name over the other party (partyName) is the member's own: one of their accounts, their
// address book, or the address's ENS name, read and checked in lib/ens.ts.
//
// A swap (swapOf) is read from the service's list of the transaction's transfers alone, never from
// its call: where one token, ETH or an ERC-20, left the Safe and one other came in, and nothing else
// moved (no NFT, no third token). What waits in the queues (pendingGroups, pendingEntries) is the
// queue's read (lib/flows.ts, queue), each entry decoded and checked there; where Activity and Home
// show it, this browser's setting activity:waitPlace (waitPlace, waitShown).
//
// Across the account's networks (#195): the networks it lists are the switcher's
// (activityNetworks); History is read a page a network, one request each (readHistories), and merged
// newest first down to the oldest moment every network with more to read has reached
// (mergeHistory), so "Show more" reads only the networks the list waits on; what waits is read on
// each network (readPendingOn). The filter (ActivityFilter) shows every network or one and every
// token or one, a token on its network, so choosing a token chooses its network (withToken).

import { type Address, getAddress, isAddress, isAddressEqual, isHex, keccak256, size, toEventSelector } from 'viem'
import { roundUnits, rowUnits } from './amounts'
import { tokenLabels } from './balance-changes'
import { accountNetworks, keptSafeNetworks, readCtx } from './account-networks'
import { joinedSafes } from './safe-list'
import { type Ctx, safeState } from './chain'
import { type ChainConfig, chainById } from './chains'
import { safeTxData } from './confirmations'
import { type Hex, setting } from './db'
import { ensName } from './ens'
import { type Env, queue } from './flows'
import type { OwnerChange } from './owner-calls'
import { hiddenHashes } from './queue-hidden'
import { splitHidden } from './queue-view'
import { symbolOf } from './prices'
import { type Decoded, type SafeTx, decode, fromService } from './safe'
import { Service, ServiceError } from './service'
import { SAFE_SERVICE_ID, serviceOn } from './services'
import { accountName } from './wallet-view'

/** What an entry was: sent, received, a change of the Safe's signers or threshold, a call (a
 * site's, or any other contract's), a batch of calls, or anything else. */
export type ActivityKind = 'sent' | 'received' | 'signers' | 'call' | 'batch' | 'other'

export interface ActivityAmount {
  /** in the smallest unit (ETH: wei) */
  value: bigint
  decimals: number
  /** "ETH", or the token's symbol as the service gives it, as every screen shows it (prices.ts, symbolOf) */
  symbol: string
  /** the token's contract; null for ETH */
  token: Address | null
}

/** An amount that moved in or out of the Safe in its own transaction, beside the one its call makes. */
export interface ActivityMove extends ActivityAmount {
  way: 'in' | 'out'
}

/** A swap: in one transaction of the Safe's own, one token left it and one other came in (swapOf). */
export interface ActivitySwap {
  out: ActivityAmount
  in: ActivityAmount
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
  /** in a transaction of the Safe's own, what else moved in and out of the Safe (the tokens a swap
   * got back): each token's net, the payments out first; none where its call failed */
  moved?: ActivityMove[]
  /** in a transaction of the Safe's own that succeeded, the swap its transfers show (swapOf) */
  swap?: ActivitySwap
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
  /** a multisig transaction of the Safe's own (safeTxFacts); none for a module's or a transfer */
  safeTx?: SafeTxFacts
  /** for 'signers', the threshold the change sets, where it sets one, and the signer a replacement
   * took out, from its decoding */
  threshold?: number
  replaced?: Address
}

/** What a multisig transaction's details show beside its entry: its nonce; its SafeTx hash, hashed
 * here from its fields (confirmations.ts, safeTxData), as the chain's ExecutionSuccess names it; the
 * signers whose confirmations the service lists, and the threshold it lists as needed then (the
 * service's record, as its transfers are); and where it paid back whoever sent it (a gas price above
 * 0), the token it paid in, null for ETH. */
export interface SafeTxFacts {
  nonce: number
  hash: Hex
  signed: Address[]
  threshold: number | null
  refund: { token: Address | null } | null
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
  // read once with the service's details of the tokens; where it gives none for a token, again with
  // the chain's (the rows are parsed twice, the RPC asked once a token)
  const missing: Address[] = []
  const parse = (chain: Map<string, Details | null>) =>
    (page.results as unknown[]).flatMap((r) =>
      entriesOf(r, safe, c, (token, info) => {
        const d = detailsOf(chainId, token, info) ?? chain.get(token.toLowerCase())
        if (d === undefined) missing.push(token)
        return d ?? null
      }),
    )
  let entries = parse(new Map())
  if (missing.length) entries = parse(await chainDetails(db, chainId, missing))
  // newest first, as the service orders them; the same moment keeps the service's order
  entries.sort((a, b) => b.at - a.at)
  for (const e of entries) listed.set(listedKey(chainId, safe, e.id), e)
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
const units = (v: unknown): bigint | null => (typeof v === 'string' && /^\d+$/.test(v) ? BigInt(v) : null)

/** A token's symbol and decimals. */
type Details = Pick<ActivityAmount, 'decimals' | 'symbol'>
/** A token's details from the service's record of it (`info`, its tokenInfo), else from the chain;
 * null where neither gives them. */
export type Known = (token: Address, info: unknown) => Details | null

/** A token's details as the screens take them: a whole number of decimals, else none; the symbol
 * as every screen shows it (prices.ts, symbolOf), else "tokens", as the home says it. */
function details(chain: number, token: Address, decimals: unknown, symbol: unknown): Details | null {
  if (typeof decimals !== 'number' || !Number.isInteger(decimals) || decimals < 0 || decimals > 77) return null
  return { decimals, symbol: symbolOf(chain, token, symbol) ?? 'tokens' }
}

/** A token's details from the service's record of it (its tokenInfo). */
const detailsOf = (chain: number, token: Address, info: any): Details | null => details(chain, token, info?.decimals, info?.symbol)

const asked = new Map<string, Promise<Details | null>>()

/** The details of `tokens` read from the chain (tokenLabels, which keeps a symbol only if it is
 * plain text; those not asked yet read together, the tokens the app knows in one call and each other
 * token in a call of its own), once a session for each token: a token that doesn't answer is asked
 * again next time. */
function tokenDetails(db: IDBDatabase, ctx: Ctx, tokens: Address[]): Promise<(Details | null)[]> {
  const keyOf = (token: Address) => `${ctx.chain.id} ${ctx.rpcUrl} ${token.toLowerCase()}`
  const fresh = tokens.filter((t) => !asked.has(keyOf(t)))
  const read = fresh.length ? tokenLabels(db, ctx, fresh) : null
  fresh.forEach((token, i) => {
    const key = keyOf(token)
    asked.set(
      key,
      read!.then(
        (labels) => {
          const d = details(ctx.chain.id, token, labels[i].decimals, labels[i].symbol)
          if (!d) asked.delete(key)
          return d
        },
        () => {
          asked.delete(key)
          return null
        },
      ),
    )
  })
  return Promise.all(tokens.map((t) => asked.get(keyOf(t))!))
}

/** Forgets the tokens' details read (for tests). */
export function forgetTokenDetails() {
  asked.clear()
}

/** The details of `tokens` read from the chain, by address in lower case; null for each where its
 * RPC can't be reached. */
async function chainDetails(db: IDBDatabase, chainId: number, tokens: Address[]): Promise<Map<string, Details | null>> {
  const each = [...new Set(tokens.map((t) => t.toLowerCase()))]
  const ctx = await readCtx(db, chainId).catch(() => null)
  const got = ctx ? await tokenDetails(db, ctx, each.map((t) => getAddress(t))) : each.map(() => null)
  return new Map(each.map((t, i) => [t, got[i]]))
}

/** The entries one row of the service's list gives: none where it doesn't parse. */
function entriesOf(r: any, safe: Address, c: ChainConfig, known: Known): ActivityEntry[] {
  try {
    if (r?.txType === 'MULTISIG_TRANSACTION' || r?.txType === 'MODULE_TRANSACTION') {
      const e = ownEntry(r, safe, c, known)
      return e ? [e] : []
    }
    if (r?.txType === 'ETHEREUM_TRANSACTION') return transferEntries(r, safe, c, known)
  } catch {
    /* a row that doesn't parse */
  }
  return []
}

/** A transaction of the Safe's own, executed: a multisig transaction, or a module's. */
function ownEntry(r: any, safe: Address, c: ChainConfig, known: Known): ActivityEntry | null {
  const multisig = r.txType === 'MULTISIG_TRANSACTION'
  if (!same(r.safe, safe) || (multisig && r.isExecuted !== true)) return null
  const hash = txHash(r.transactionHash)
  const at = time(r.executionDate)
  if (!hash || at === null) return null
  // a module's transaction has no nonce; decode doesn't read it
  const tx = fromService({ ...r, nonce: multisig ? r.nonce : 0 })
  const id = String((multisig ? r.safeTxHash : r.moduleTransactionId) ?? hash)
  const ok = r.isSuccessful !== false
  const base = { id, at, hash, explorer: explorerOf(c, hash), ok }
  const decoded = decode(tx, safe).decoded
  const did = whatItDid(decoded, tx.to, tx.value, r.transfers, known)
  const moved = ok ? movedIn(r.transfers, safe, did.amount && did.party ? { ...did.amount, to: did.party } : null, known) : []
  const swap = ok ? swapOf(r.transfers, safe, known) : null
  const change = decoded.kind === 'owners' ? decoded.change : null
  return {
    ...base,
    ...did,
    ...(moved.length ? { moved } : {}),
    ...(swap ? { swap } : {}),
    ...(multisig ? { safeTx: safeTxFacts(r, tx, safe, c.id) } : {}),
    ...(change && 'threshold' in change ? { threshold: change.threshold } : {}),
    ...(change?.kind === 'swap' ? { replaced: change.oldOwner } : {}),
  }
}

/** A multisig transaction's facts (SafeTxFacts): the signers its row's confirmations name, each once. */
function safeTxFacts(r: any, tx: SafeTx, safe: Address, chainId: number): SafeTxFacts {
  const signed: Address[] = []
  for (const c of Array.isArray(r.confirmations) ? r.confirmations : []) {
    const owner = address(c?.owner)
    if (owner && !signed.some((s) => isAddressEqual(s, owner))) signed.push(owner)
  }
  return {
    nonce: Number(tx.nonce),
    hash: keccak256(safeTxData(chainId, safe, tx)),
    signed,
    threshold: Number.isSafeInteger(r.confirmationsRequired) && r.confirmationsRequired > 0 ? r.confirmationsRequired : null,
    refund: tx.gasPrice > 0n ? { token: BigInt(tx.gasToken) === 0n ? null : tx.gasToken } : null,
  }
}

/** The swap a transaction of the Safe's own made, from the service's list of its transfers alone:
 * each token's net in and out of the Safe (ETH and ERC-20s; a refund nets against what was paid),
 * a swap where exactly one token's net went out and exactly one other's came in. None where the
 * list holds an NFT's transfer or one it can't read, where a third token moved, or where a token's
 * details aren't known: the row then shows what moved as amounts. */
export function swapOf(transfers: unknown, safe: Address, known: Known): ActivitySwap | null {
  if (!Array.isArray(transfers)) return null
  const net = new Map<string, { token: Address | null; value: bigint; info: unknown }>()
  for (const t of transfers as any[]) {
    const from = address(t?.from)
    const to = address(t?.to)
    if (!from || !to) return null
    const inbound = isAddressEqual(to, safe)
    if (inbound === isAddressEqual(from, safe)) continue
    if (t.type !== 'ETHER_TRANSFER' && t.type !== 'ERC20_TRANSFER') return null
    const value = units(t.value)
    const token = t.type === 'ERC20_TRANSFER' ? address(t.tokenAddress) : null
    if (value === null || (t.type === 'ERC20_TRANSFER' && !token)) return null
    const key = token?.toLowerCase() ?? 'eth'
    const n = net.get(key) ?? { token, value: 0n, info: t.tokenInfo }
    n.value += inbound ? value : -value
    net.set(key, n)
  }
  const moved = [...net.values()].filter((n) => n.value !== 0n)
  const outs = moved.filter((n) => n.value < 0n)
  const ins = moved.filter((n) => n.value > 0n)
  if (outs.length !== 1 || ins.length !== 1) return null
  const amount = (n: { token: Address | null; value: bigint; info: unknown }): ActivityAmount | null => {
    const d = n.token ? known(n.token, n.info) : { decimals: 18, symbol: 'ETH' }
    return d && { ...d, token: n.token, value: n.value < 0n ? -n.value : n.value }
  }
  const out = amount(outs[0])
  const got = amount(ins[0])
  return out && got ? { out, in: got } : null
}

/** An own transaction's kind, other party and amount, from its decoding. An ERC-20 transfer's
 * symbol and decimals are the service's record of the token, among the transaction's transfers,
 * else the chain's. */
function whatItDid(d: Decoded, to: Address, value: bigint, transfers: unknown, known: Known): Pick<ActivityEntry, 'kind' | 'change' | 'calls' | 'amount' | 'party'> {
  switch (d.kind) {
    case 'eth':
      return d.value > 0n ? { kind: 'sent', amount: eth(d.value), party: d.to } : { kind: 'other', amount: null, party: d.to }
    case 'erc20': {
      const t = Array.isArray(transfers) ? transfers.find((x: any) => same(x?.tokenAddress, d.token)) : undefined
      const token = known(d.token, t?.tokenInfo)
      return { kind: 'sent', amount: token ? { ...token, token: d.token, value: d.amount } : null, party: d.to }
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

/** What else moved in and out of the Safe in its own transaction, from the service's list of its
 * transfers: ETH and ERC-20 tokens, each token's net (a swap's refund nets against what it paid), the
 * payments out first; the transfer its call makes (`shown`: its decoded amount and other party) left
 * out once, as the row shows it already. A token without details is left out. */
function movedIn(transfers: unknown, safe: Address, shown: (ActivityAmount & { to: Address }) | null, known: Known): ActivityMove[] {
  if (!Array.isArray(transfers)) return []
  const net = new Map<string, { token: Address | null; value: bigint; info: unknown }>()
  let skip = shown
  for (const t of transfers as any[]) {
    const from = address(t?.from)
    const to = address(t?.to)
    if (!from || !to || (t.type !== 'ETHER_TRANSFER' && t.type !== 'ERC20_TRANSFER')) continue
    const inbound = isAddressEqual(to, safe)
    if (inbound === isAddressEqual(from, safe)) continue
    const value = units(t.value)
    const token = t.type === 'ERC20_TRANSFER' ? address(t.tokenAddress) : null
    if (!value || (t.type === 'ERC20_TRANSFER' && !token)) continue
    if (skip && !inbound && value === skip.value && isAddressEqual(to, skip.to) && (token && skip.token ? isAddressEqual(token, skip.token) : token === skip.token)) {
      skip = null
      continue
    }
    const key = token?.toLowerCase() ?? 'eth'
    const n = net.get(key) ?? { token, value: 0n, info: t.tokenInfo }
    n.value += inbound ? value : -value
    net.set(key, n)
  }
  const out: ActivityMove[] = []
  for (const n of net.values()) {
    const d = n.token ? known(n.token, n.info) : { decimals: 18, symbol: 'ETH' }
    if (!n.value || !d) continue
    out.push({ ...d, token: n.token, value: n.value < 0n ? -n.value : n.value, way: n.value < 0n ? 'out' : 'in' })
  }
  return [...out.filter((m) => m.way === 'out'), ...out.filter((m) => m.way === 'in')]
}

/** The transfers in and out of the Safe in a transaction that isn't its own: each one an entry. */
function transferEntries(r: any, safe: Address, c: ChainConfig, known: Known): ActivityEntry[] {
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
      const value = units(t.value)
      // nothing moved: what address poisoning sends, to put a look-alike in the list
      if (value === null || value === 0n) return
      if (t.type === 'ETHER_TRANSFER') amount = eth(value)
      else {
        const token = address(t.tokenAddress)
        const info = token ? known(token, t.tokenInfo) : null
        amount = info ? { ...info, token, value } : null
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

/** Where the name over the other party comes from: one of the member's own accounts, their
 * address book, or the address's ENS name. */
export interface PartyName {
  name: string
  from: 'account' | 'book' | 'ens'
}

/** The name over a party's short address, from the member's own records first: one of their
 * accounts on the chain (`accounts`: the Safes in their list and their own Winterlock Wallet) by its
 * name as the switcher gives it (wallet-view.ts, accountName); else its name in their address book
 * (`book`, by address in lower case); else its ENS name (`ens`, by address in lower case, as
 * lib/ens.ts reads and checks it); null for none. */
export function partyName(party: string, accounts: { safe: string; solo?: boolean; name?: string }[], book: ReadonlyMap<string, string>, ens: ReadonlyMap<string, string | null>): PartyName | null {
  const k = party.toLowerCase()
  const own = accounts.find((a) => a.safe.toLowerCase() === k)
  if (own) return { name: accountName(!!own.solo, own.name), from: 'account' }
  const b = book.get(k)
  if (b) return { name: b, from: 'book' }
  const e = ens.get(k)
  return e ? { name: e, from: 'ens' } : null
}

/** The ENS names of the parties the member's own records don't name (partyName), by address in
 * lower case, each address asked once: lib/ens.ts reads and checks each name, and keeps it for the
 * session, so rows and pages that name the same party ask nothing more. */
export async function partyEnsNames(ctx: Pick<Ctx, 'client' | 'chain' | 'rpcUrl'>, parties: string[], accounts: Parameters<typeof partyName>[1], book: ReadonlyMap<string, string>): Promise<Map<string, string | null>> {
  const ask = [...new Set(parties.map((p) => p.toLowerCase()))].filter((p) => !partyName(p, accounts, book, new Map()))
  const names = await Promise.all(ask.map((p) => ensName(ctx, getAddress(p)).catch(() => null)))
  return new Map(ask.map((p, i) => [p, names[i]]))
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
export function byDay<T extends Pick<ActivityEntry, 'at'>>(entries: T[], now = Date.now()): { key: string; label: string; entries: T[] }[] {
  const out: { key: string; label: string; entries: T[] }[] = []
  for (const e of entries) {
    const d = dayOf(e.at, now)
    const last = out[out.length - 1]
    if (last?.key === d.key) last.entries.push(e)
    else out.push({ ...d, entries: [e] })
  }
  return out
}

/** What the end of a row's second line holds, compared on the play page (design/components.css,
 * 39): the time, or today's dollar value of the row's amount, the time then after the party. */
export const ROW_ENDS = ['time', 'value'] as const
export type RowEnd = (typeof ROW_ENDS)[number]
export const ROW_END_KEY = 'activity:rowEnd'

/** The end this browser's setting chooses, the time where none is set. */
export async function rowEnd(db: IDBDatabase): Promise<RowEnd> {
  const m = await setting<string>(db, ROW_END_KEY).catch(() => undefined)
  return (ROW_ENDS as readonly string[]).includes(m ?? '') ? (m as RowEnd) : ROW_ENDS[0]
}

/** The suffixes of compact notation, a thousand times each. */
const COMPACT = ['', 'K', 'M', 'B', 'T']

/** `v` in units of `decimals` in compact notation, for a row's amount past its room: three
 * significant digits, a whole part of a thousand or more counted in K, M, B or T ("1.23B"; past
 * 999T, T with every digit), rounded as `how` says, at most six decimals as rowUnits writes them,
 * and below 0.000001 "< 0.000001" as it does. */
export function compactUnits(v: bigint, decimals: number, how: 'down' | 'up' = 'down'): string {
  const a = v < 0n ? -v : v
  const row = rowUnits(a, decimals, how)
  if (row.startsWith('<')) return row
  // the digits of the whole part, 0 or less below 1
  const digits = a.toString().length - decimals
  if (digits <= 3) {
    const r = roundUnits(a, decimals, how, 3)
    if (r === '1,000') return '1K'
    // past six decimals, the row's own figure (rowUnits), already short
    return r.includes('.') && r.length - r.indexOf('.') - 1 > 6 ? row : r
  }
  let g = Math.min(Math.floor((digits - 1) / 3), COMPACT.length - 1)
  let r = roundUnits(a, decimals + 3 * g, how, 3)
  // rounded up to a thousand of its unit, "1,000K": the next unit's "1M"
  if (g < COMPACT.length - 1 && /^1,000(\.|$)/.test(r)) r = roundUnits(a, decimals + 3 * ++g, how, 3)
  return `${r}${COMPACT[g]}`
}

/** An entry that waits in the queues, as Activity lists it (lib/flows.ts, QueueItem): its listed
 * hash, what its fields do and the signatures that count. */
export interface Waiting {
  hash: Hex
  hashOk: boolean
  service: { safeTxHash: string }
  tx: { to: Address; value: bigint }
  decoding: { decoded: Decoded }
  /** the signers whose signature counts */
  confirmations: number
  /** this browser's signer's is among them */
  mine: boolean
}

/** A transaction that waits for signatures, as a row of To sign or Waiting shows it. */
export interface PendingEntry extends Pick<ActivityEntry, 'kind' | 'change' | 'calls' | 'amount' | 'party'> {
  /** the hash it is listed under, which its screen opens */
  id: string
  /** the signatures that count, of the threshold */
  signed: number
  of: number
  /** its fields don't hash to the hash it is listed under: nothing here shows what it does */
  broken: boolean
}

/** What waits in the queues, in two groups: To sign, the entries that wait for this browser's
 * signer (`signer`: it is one of the Safe's), whose fields hash, that it hasn't signed and that
 * still need a signature; Waiting, the others, on the other signers or to be sent. Each in the
 * order given (the queue's, by nonce). */
export function pendingGroups<T extends Pick<Waiting, 'hashOk' | 'mine' | 'confirmations'>>(items: readonly T[], threshold: number, signer: boolean): { toSign: T[]; waiting: T[] } {
  const toSign = items.filter((i) => signer && i.hashOk && !i.mine && i.confirmations < threshold)
  return { toSign, waiting: items.filter((i) => !toSign.includes(i)) }
}

/** Where what waits is shown (Q126; design/components.css, 39 and 51): 'history' (A), picked,
 * Activity History alone, what waits only on Home's block and the list it opens (Q148); 'groups',
 * the look before, To sign and Waiting over Activity's History, Home's count in the pending chip
 * and the count badge on Home's Activity; 'waiting' (B), Activity Waiting over History, To sign
 * only on Home's block and the list it opens. In A and B Home's block says the two counts apart,
 * "2 to sign · 1 waiting", in amber where something waits for this browser's signer, and Home's
 * Activity carries no badge: the block marks what waits. */
export const WAIT_PLACES = ['history', 'groups', 'waiting'] as const
export type WaitPlace = (typeof WAIT_PLACES)[number]
export const WAIT_PLACE_KEY = 'activity:waitPlace'

/** The place this browser's setting chooses, A (History alone) where none is set. */
export async function waitPlace(db: IDBDatabase): Promise<WaitPlace> {
  const m = await setting<string>(db, WAIT_PLACE_KEY).catch(() => undefined)
  return (WAIT_PLACES as readonly string[]).includes(m ?? '') ? (m as WaitPlace) : WAIT_PLACES[0]
}

/** What `p` shows where: Activity's To sign and Waiting groups; Home's count said apart (split);
 * the count badge on Home's Activity. */
export function waitShown(p: WaitPlace): { toSign: boolean; waiting: boolean; split: boolean; badge: boolean } {
  return { toSign: p === 'groups', waiting: p !== 'history', split: p !== 'groups', badge: p === 'groups' }
}

/** What waits that Activity shows where `p` is the setting (waitShown), from each network's read
 * (readPendingOn, those that answered): To sign's rows and Waiting's, each on its network, in the
 * networks' order; none of a group `p` doesn't show. */
export function pendingShown<T>(nets: readonly { chain: number; toSign: T[]; waiting: T[] }[], p: WaitPlace): { toSign: OnNet<T>[]; waiting: OnNet<T>[] } {
  const s = waitShown(p)
  const on = (rows: (n: (typeof nets)[number]) => T[]) => nets.flatMap((n) => rows(n).map((r) => ({ ...r, chain: n.chain })))
  return { toSign: s.toSign ? on((n) => n.toSign) : [], waiting: s.waiting ? on((n) => n.waiting) : [] }
}

/** Home's count said apart (waitShown's split): what waits for this browser's signer and what
 * waits on the others or to be sent (pendingGroups), each where there is some: "2 to sign · 1
 * waiting". */
export function pendingWords(c: { toSign: number; waiting: number }): string {
  return [c.toSign ? `${c.toSign} to sign` : '', c.waiting ? `${c.waiting} waiting` : ''].filter(Boolean).join(' · ')
}

/** The rows of entries that wait (pendingGroups), each as its decoding says (whatItDid), an
 * ERC-20's symbol and decimals as the chain gives them (tokenLabels, once a session for each
 * token); an entry whose fields don't hash shows none of it. */
export async function pendingEntries(db: IDBDatabase, chainId: number, items: readonly Waiting[], threshold: number): Promise<PendingEntry[]> {
  const tokens = items.flatMap((i) => (i.hashOk && i.decoding.decoded.kind === 'erc20' ? [i.decoding.decoded.token] : []))
  const chain = tokens.length ? await chainDetails(db, chainId, tokens) : new Map<string, Details | null>()
  const known: Known = (token) => detailsOf(chainId, token, null) ?? chain.get(token.toLowerCase()) ?? null
  return items.map((i) => ({
    id: (i.hashOk ? i.hash : i.service.safeTxHash).toLowerCase(),
    ...(i.hashOk ? whatItDid(i.decoding.decoded, i.tx.to, i.tx.value, undefined, known) : { kind: 'other' as const, amount: null, party: null }),
    signed: i.confirmations,
    of: threshold,
    broken: !i.hashOk,
  }))
}

// --- across the account's networks (#195: all networks to see, one network to act) ---

/** Why a network's page didn't come. */
export type ActivityStop = Exclude<ActivityPage, { status: 'ok' }>

/** Something on a network. */
export type OnNet<T> = T & { chain: number }

/** The networks Activity lists for `safe`, as the switcher shows them (lib/account-networks.ts):
 * the member's own wallet (`owner`'s) on every network of the build; a team Safe on those the member
 * has it on and those Home read it standing on. The network the screen opened on always, first where
 * the build doesn't use it. */
export async function activityNetworks(db: IDBDatabase, chain: number, safe: Address, owner: Address | null): Promise<number[]> {
  const listed = (await joinedSafes(db).catch(() => [])).filter((s) => isAddressEqual(s.safe, safe)).map((s) => s.chain)
  const stands = (await keptSafeNetworks(db, safe).catch(() => [])).map((s) => s.chain)
  const on = accountNetworks(safe, owner, listed.length ? listed : [chain], stands)
  return on.includes(chain) ? on : [chain, ...on]
}

/** One network's History as read so far: its entries, newest first; the offset of its next page,
 * or null after its last; why its last read didn't come, or null. */
export interface NetHistory {
  chain: number
  entries: ActivityEntry[]
  next: number | null
  stop: ActivityStop | null
}

/** A page of each network in `chains` (one request to Safe's Transaction Service a network): the
 * first page where `nets` holds none of it yet, else the page at its next offset; the networks not
 * in `chains` as they were. A page that doesn't come keeps what was read and says why. */
export async function readHistories(db: IDBDatabase, safe: Address, chains: number[], nets: NetHistory[] = []): Promise<NetHistory[]> {
  const had = (chain: number): NetHistory => nets.find((n) => n.chain === chain) ?? { chain, entries: [], next: 0, stop: null }
  const read = await Promise.all(
    chains.map(async (chain): Promise<NetHistory> => {
      const n = had(chain)
      if (n.next === null) return n
      let p: ActivityPage
      try {
        p = await readActivity(db, chain, safe, n.next)
      } catch {
        p = { status: 'failed', reason: 'unreadable' }
      }
      if (p.status !== 'ok') return { ...n, stop: p }
      const seen = new Set(n.entries.map((e) => e.id))
      return { chain, entries: [...n.entries, ...p.entries.filter((e) => !seen.has(e.id))], next: p.next, stop: null }
    }),
  )
  const order = [...nets.map((n) => n.chain), ...chains.filter((c) => !nets.some((n) => n.chain === c))]
  return order.map((c) => read.find((n) => n.chain === c) ?? had(c))
}

/** A token on a network: its contract, null for ETH. */
export interface TokenOn {
  chain: number
  token: Address | null
}

/** What Activity shows: every network or one (`chain`), every token or one (`token`, a token on a
 * network, so its network is chosen with it). */
export interface ActivityFilter {
  chain: number | null
  token: TokenOn | null
}

export const NO_FILTER: ActivityFilter = { chain: null, token: null }

/** Whether `f` filters anything. */
export const filtering = (f: ActivityFilter) => f.chain !== null || f.token !== null

/** `f` with a network chosen, null for every network: a token chosen on another network goes, as
 * does any token with every network. */
export function withNetwork(f: ActivityFilter, chain: number | null): ActivityFilter {
  return { chain, token: f.token && chain !== null && f.token.chain === chain ? f.token : null }
}

/** `f` with a token chosen, null for every token: a token's network is chosen with it. */
export function withToken(f: ActivityFilter, token: TokenOn | null): ActivityFilter {
  return token ? { chain: token.chain, token } : { chain: f.chain, token: null }
}

/** Activity's route on `safe`'s home on `chain` (app.tsx; screens/activity.tsx, activityRoute):
 * with `token`, filtered to that token on its network, its contract or "native" after /activity,
 * then its network where that is another than `chain`, as a token's page names it. */
export const activityPage = (chain: number, safe: Address, token?: TokenOn) =>
  `/safe/${chain}/${safe}/activity${token ? `/${token.token ?? 'native'}${token.chain !== chain ? `/${token.chain}` : ''}` : ''}`

/** What Home read on another network the account is on (screens/safe-shared.tsx, Holdings): its ETH,
 * the relayer's USDC, and the tokens it holds there, in the list, under "Other tokens" or hidden. */
type HeldOn = { chain: number; eth: bigint; usdc: bigint | null; held: unknown[]; other?: unknown[]; hidden?: unknown[] }

/** Whether Home shows Activity's round action: where, on any network the account is on, Safe's
 * Transaction Service runs (chains.ts) and the account has something Activity lists there. Its
 * history and its queue where the Safe stands: on the Home's network (`chain`) once it is created
 * there (`created`); on a team Safe's `others`, which Home reads only where it stands. On the
 * wallet's `others` (`wallet`), which Home doesn't read it standing on, what came in where it holds
 * something. */
export function activityShown(chain: number, created: boolean, others: HeldOn[], wallet: boolean): boolean {
  const holds = (n: HeldOn) => n.eth > 0n || !!n.usdc || !!n.held.length || !!n.other?.length || !!n.hidden?.length
  return [{ chain, has: created }, ...others.map((n) => ({ chain: n.chain, has: !wallet || holds(n) }))].some((n) => n.has && !!chainById(n.chain).service)
}

/** What a row moved: its amount, what else moved, a swap's two. */
export function amountsOf(e: { amount: ActivityAmount | null; moved?: ActivityMove[]; swap?: ActivitySwap }): ActivityAmount[] {
  return [...(e.amount ? [e.amount] : []), ...(e.moved ?? []), ...(e.swap ? [e.swap.out, e.swap.in] : [])]
}

const sameToken = (a: Address | null, b: Address | null) => (a === null || b === null ? a === b : isAddressEqual(a, b))

/** Whether a row on its network shows under `f`: on the network chosen, and where a token is
 * chosen, moving that token on its network. */
export function shows(e: OnNet<{ amount: ActivityAmount | null; moved?: ActivityMove[]; swap?: ActivitySwap }>, f: ActivityFilter): boolean {
  if (f.chain !== null && e.chain !== f.chain) return false
  if (!f.token) return true
  const t = f.token
  return e.chain === t.chain && amountsOf(e).some((a) => sameToken(a.token, t.token))
}

/** A token the filter's menu offers, with the symbol its rows show. */
export interface TokenChoice extends TokenOn {
  symbol: string
}

/** The tokens `rows` moved, for the filter's menu: each a token on a network, network by network in
 * `nets`' order, ETH first, then by symbol. */
export function tokenChoices(rows: OnNet<{ amount: ActivityAmount | null; moved?: ActivityMove[]; swap?: ActivitySwap }>[], nets: number[]): TokenChoice[] {
  const got = new Map<string, TokenChoice>()
  for (const r of rows)
    for (const a of amountsOf(r)) {
      const key = `${r.chain}:${a.token?.toLowerCase() ?? 'eth'}`
      if (!got.has(key)) got.set(key, { chain: r.chain, token: a.token, symbol: a.symbol })
    }
  const at = (c: number) => (nets.includes(c) ? nets.indexOf(c) : nets.length)
  return [...got.values()].sort((a, b) => at(a.chain) - at(b.chain) || (a.token === null ? -1 : b.token === null ? 1 : a.symbol.localeCompare(b.symbol) || a.token.localeCompare(b.token)))
}

/** History across networks, as `f` shows it: the entries of the networks it shows merged newest
 * first, the same moment in `nets`' order; down to the oldest moment each network with more to read
 * has reached, so no entry shows before a newer one still on another network's next page; a network
 * whose page didn't come holds back none. `more`: the networks "Show more" reads, a page each, those
 * with a next page whose entries all show. */
export function mergeHistory(nets: NetHistory[], f: ActivityFilter): { entries: OnNet<ActivityEntry>[]; more: number[] } {
  const on = nets.filter((n) => f.chain === null || n.chain === f.chain)
  const oldest = (n: NetHistory) => Math.min(...n.entries.map((e) => e.at))
  const until = Math.max(-Infinity, ...on.filter((n) => n.next !== null && !n.stop && n.entries.length).map(oldest))
  const order = nets.map((n) => n.chain)
  const entries = on
    .flatMap((n) => n.entries.filter((e) => e.at >= until).map((e) => ({ ...e, chain: n.chain })))
    .sort((a, b) => b.at - a.at || order.indexOf(a.chain) - order.indexOf(b.chain))
    .filter((e) => shows(e, f))
  const more = on.filter((n) => n.next !== null && !n.stop && n.entries.every((e) => e.at >= until)).map((n) => n.chain)
  return { entries, more }
}

/** What waits on one network, in its two groups, or why its queues couldn't be read. */
export type NetPending = { chain: number; toSign: PendingEntry[]; waiting: PendingEntry[] } | { chain: number; failed: true }

/** What waits for `safe` on `chain` from its nonce on, as Home reads it, without the entries hidden
 * here (lib/queue-hidden.ts), in To sign and Waiting (pendingGroups) for this browser's signer
 * (`dev`); nothing where no Safe stands there, as nothing can wait; `failed` where its queues or its
 * RPC don't answer. */
export async function readPendingOn(env: Env, dev: { owner: Hex } | null, chain: number, safe: Address): Promise<NetPending> {
  try {
    const ctx = await readCtx(env.db, chain)
    const code = await ctx.client.getCode({ address: safe })
    if (!code || code === '0x') return { chain, toSign: [], waiting: [] }
    const st = await safeState(ctx, safe)
    const q = await queue(env, dev, chain, safe, st.nonce)
    const hidden = await hiddenHashes(env.db, chain, safe).catch(() => new Set<string>())
    const signer = !!dev && st.owners.some((o) => isAddressEqual(o, dev.owner as Address))
    const g = pendingGroups(splitHidden(q.items, hidden).shown, st.threshold, signer)
    const [toSign, waiting] = await Promise.all([pendingEntries(env.db, chain, g.toSign, st.threshold), pendingEntries(env.db, chain, g.waiting, st.threshold)])
    return { chain, toSign, waiting }
  } catch {
    return { chain, failed: true }
  }
}

// --- a transaction's details (screens/activity-detail.tsx) ---

/** The entries read this session (readActivity), by network, Safe and id, so a row's details open
 * on what its list read, with no request of their own. */
const listed = new Map<string, ActivityEntry>()
const listedKey = (chain: number, safe: Address, id: string) => `${chain}:${safe.toLowerCase()}:${id}`

/** The entry `id` of `safe` on `chain`: as a list read it this session; else, where the details open
 * afresh (a reload), from the first page of its Activity there, the request Activity makes; null
 * where that page doesn't hold it or can't be read. */
export async function entryOf(db: IDBDatabase, chain: number, safe: Address, id: string): Promise<ActivityEntry | null> {
  const kept = listed.get(listedKey(chain, safe, id))
  if (kept) return kept
  const p = await readActivity(db, chain, safe)
  return p.status === 'ok' ? (p.entries.find((e) => e.id === id) ?? null) : null
}

/** The route of an entry's details: under Activity on `home`, its id, then its network where that is
 * another, as a token's Activity names its network (screens/activity.tsx, activityRoute). */
export const detailPage = (home: number, safe: Address, on: number, id: string) => `/safe/${home}/${safe}/activity/tx/${encodeURIComponent(id)}${on !== home ? `/${on}` : ''}`

/** The explorer's name, from its address: its domain's name, "Etherscan" for etherscan.io and
 * sepolia.etherscan.io, "Arbiscan", "Basescan"; null where there is none. */
export function explorerName(url: string | null): string | null {
  if (!url) return null
  try {
    const name = new URL(url).hostname.split('.').at(-2) ?? ''
    return name ? name[0].toUpperCase() + name.slice(1) : null
  } catch {
    return null
  }
}

/** How a transaction's details are laid out, compared on the play page (design/components.css, 52):
 * a plain list of facts under the amount, or a summary first, the party and the amount as the hero,
 * the transaction's hash and its explorer at the screen's foot. */
export const DETAIL_LOOKS = ['list', 'summary'] as const
export type DetailLook = (typeof DETAIL_LOOKS)[number]
export const DETAIL_LOOK_KEY = 'activity:detailLook'

/** The look this browser's setting chooses, the list where none is set. */
export async function detailLook(db: IDBDatabase): Promise<DetailLook> {
  const m = await setting<string>(db, DETAIL_LOOK_KEY).catch(() => undefined)
  return (DETAIL_LOOKS as readonly string[]).includes(m ?? '') ? (m as DetailLook) : DETAIL_LOOKS[0]
}

/** What a multisig transaction cost and who paid it, from its receipt (feeOf). */
export interface FeePaid {
  /** the network's fee its sender paid: the gas used at its price, and an OP Stack network's L1 fee */
  network: bigint
  sender: Address
  /** what the Safe paid its sender back (a refund, the relayer's fee in it), in the transaction's
   * gas token (SafeTxFacts.refund); 0 where it paid nothing back */
  refund: bigint
}

/** The Safe's events at the end of an execution: ExecutionSuccess and ExecutionFailure, each with the
 * SafeTx hash and what the Safe paid back. */
const EXECUTED = [toEventSelector('ExecutionSuccess(bytes32,uint256)'), toEventSelector('ExecutionFailure(bytes32,uint256)')]

/** The fee of `safe`'s transaction `safeTxHash` from the chain's receipt of the transaction that
 * executed it: null where the receipt doesn't parse or holds no execution of that SafeTx hash by
 * `safe`. Safe v1.4.1 indexes the SafeTx hash and logs the payment; v1.3.0 logs both, so the hash is
 * the first topic after the event's, else the data's first word, and the payment the data's last. */
export function feeOf(receipt: any, safe: Address, safeTxHash: Hex): FeePaid | null {
  const big = (v: unknown) => (typeof v === 'string' && isHex(v) && v.length > 2 ? BigInt(v) : null)
  const gas = big(receipt?.gasUsed)
  const price = big(receipt?.effectiveGasPrice)
  const sender = address(receipt?.from)
  if (gas === null || price === null || !sender || !Array.isArray(receipt.logs)) return null
  for (const l of receipt.logs) {
    const topics: unknown[] = Array.isArray(l?.topics) ? l.topics : []
    const data = typeof l?.data === 'string' && isHex(l.data) ? l.data.slice(2) : ''
    if (!same(l?.address, safe) || !EXECUTED.includes(String(topics[0]).toLowerCase() as Hex) || !data.length || data.length % 64) continue
    const hash = String(topics[1] ?? `0x${data.slice(0, 64)}`)
    if (hash.toLowerCase() !== safeTxHash.toLowerCase()) continue
    return { network: gas * price + (big(receipt.l1Fee) ?? 0n), sender, refund: BigInt(`0x${data.slice(-64)}`) }
  }
  return null
}

/** The one read a multisig transaction's details make: the receipt of the chain's transaction `hash`
 * at the network's RPC, for its fee (feeOf); null where it can't be read. */
export async function readFee(ctx: Pick<Ctx, 'client'>, hash: Hex, safe: Address, safeTxHash: Hex): Promise<FeePaid | null> {
  const r = await ctx.client.request({ method: 'eth_getTransactionReceipt', params: [hash] } as never).catch(() => null)
  return r ? feeOf(r, safe, safeTxHash) : null
}
