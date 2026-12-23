// Read-only data for the flat wallet's Home, token pages and Activity (screens/flat-home.tsx): what
// the local Safe holds, and its activity from the wallet's own payment records plus the transfers
// into the Safe that the chain shows. Nothing here signs, enrolls, sends or writes.
//
// Tokens: the existing discovery (held-tokens.ts: the tokens seen for this Safe and those the app
// knows on the chain), the tokens of the wallet's own payment records (safe.ts, tokensOf), the
// chain's listed tokens, which the send form offers (flat-tokens.ts), and any more `listed` by the
// caller. Only these are read, so a token that arrives unannounced isn't listed.
//
// Activity: each settled payment record (flat-owner.ts, archive) is decoded from the signed
// transaction it holds, so a token payment shows as one once the wallet records them. Transfers
// into the Safe come from its SafeReceived events (ETH) and the Transfer events of the tokens above,
// over the last ACTIVITY_BLOCKS blocks, and for the wallet's own Safe never from before the wallet's
// first block (flat-owner.ts, flatSafeHistoryStart), in requests within the chain's log cap
// (log-range.ts). A transfer of nothing is left out, as address poisoning sends them. A payment done
// in a block that isn't final yet is listed too, `settling`, from what the wallet keeps of it
// (doneRecords): each read finds its execution on chain again, so one a reorganization took away
// isn't listed. A payment that never ran (superseded or retired) is listed when it was signed.

import { type Address, type Hex, type PublicClient, getAddress, isAddressEqual, parseAbiItem } from 'viem'
import type { ActivityAmount, ActivityEntry } from './activity'
import { tokenLabel } from './balance-changes'
import type { Ctx } from './chain'
import { all } from './db'
import { type Local, donePayments, flatSafeHistoryStart, notFound } from './flat-owner'
import { type FlatOutcome, executionOf, finalBlock } from './flat-receipt'
import { listedTokens } from './flat-tokens'
import { type Held, heldTokens, knownTokens, mergeSeen, seenTokens } from './held-tokens'
import { ERC20_ABI, type SafeTx, decode, fromService, tokensOf } from './safe'
import { readChainLogs } from './log-range'
import { FLAT_INCLUDED_PREFIX, openRecord } from './sealed'

/** How many blocks back Activity reads the transfers into the Safe. */
export const ACTIVITY_BLOCKS = 10_000n

/** The settled payments' records, as flat-owner.ts's archive keeps them:
 * flat-outcome.v1:<chain>:<safe>:<SafeTx hash>:<registration>. */
const OUTCOME = 'flat-outcome.v1:'

const SAFE_RECEIVED = parseAbiItem('event SafeReceived(address indexed sender, uint256 value)')
const TRANSFER = parseAbiItem('event Transfer(address indexed from, address indexed to, uint256 value)')

/** Whether a settled payment never ran: superseded by another transaction, or retired unused. */
const neverRan = (s: FlatOutcome) => s.status === 'superseded' || s.status === 'retired'

/** Whether Activity lists a settled payment: one that never ran too, as "Not sent" (#382). */
export const inActivity = (s: FlatOutcome): boolean => s.status === 'retired' || !!s.transaction

/** What the readers need of the local connection (flat-owner.ts, connectFlat): reads only. */
export type FlatReader = Pick<Local, 'chain' | 'client'>

/** The local chain as held-tokens.ts and balance-changes.ts read it: it isn't one of chains.ts's. */
export function flatCtx(local: FlatReader): Ctx {
  return {
    chain: { id: local.chain, name: 'Local Anvil', enabled: true, defaultRpc: '', service: null, safeApp: null, explorer: '', shortName: 'local' },
    rpcUrl: 'local',
    client: local.client as unknown as PublicClient,
  }
}

/** A settled payment: its summary, and the signed transaction that used its nonce, where it was
 * this wallet's (a cancel that lost keeps the payment it replaced as its `original`); of one that
 * never ran, the payment itself, not its cancel. `signed`: the block that one was signed at. */
export interface FlatRecord {
  summary: FlatOutcome
  tx: SafeTx
  signed?: string
}

/** The wallet's settled payments for `safe`, in no order. While the vault is locked there are none. */
export const flatRecords = (db: IDBDatabase, chain: number, safe: Address): Promise<FlatRecord[]> => sealedRecords(db, `${OUTCOME}${chain}:${getAddress(safe)}:`)

/** The wallet's payments from `safe` it saw done in a block, their outcome not recorded yet: its own
 * (flat-owner.ts, donePayments), and a team Safe's (team-send.ts, keepRun). A hint each: a
 * reorganization can have taken the block away since. */
async function doneRecords(db: IDBDatabase, chain: number, safe: Address): Promise<FlatRecord[]> {
  const own = await donePayments(db, chain, safe).catch(() => [])
  return [...own.map(recordOf), ...(await sealedRecords(db, `${FLAT_INCLUDED_PREFIX}${chain}:${safe}:`))]
}

function recordOf({ saved, summary }: { saved: any; summary: FlatOutcome }): FlatRecord {
  const ran = saved.original && (neverRan(summary) || summary.winner === saved.original.hash) ? saved.original : saved
  return { summary, tx: fromService(ran.safeTx), signed: ran.signed ?? ran.block }
}

async function sealedRecords(db: IDBDatabase, prefix: string): Promise<FlatRecord[]> {
  const raw = await all<{ key: string; sealed?: unknown; value?: unknown }>(db, 'settings', IDBKeyRange.bound(prefix, `${prefix}￿`))
  const out: FlatRecord[] = []
  for (const r of raw) {
    if (!r.sealed || 'value' in r) throw new Error('Invalid payment history seal.')
    const value = (await openRecord(db, 'settings', r)).value as { saved?: any; summary?: FlatOutcome } | undefined
    if (value?.saved?.safeTx && value.summary) out.push(recordOf({ saved: value.saved, summary: value.summary }))
  }
  return out
}

/** The tokens the wallet reads for `safe`: those seen for it and those its records deal with first,
 * then those the app knows on the chain, the chain's listed tokens (the send form's, flat-tokens.ts)
 * and `listed`, each once. */
export async function flatTokens(db: IDBDatabase, chain: number, safe: Address, listed: Address[] = [], records?: FlatRecord[]): Promise<Address[]> {
  const [seen, known, own] = await Promise.all([seenTokens(db, chain, safe), knownTokens(chain), records ?? flatRecords(db, chain, safe).catch(() => [])])
  const dealt = own.flatMap((r) => tokensOf(decode(r.tx, safe).decoded))
  return mergeSeen([...known, ...listedTokens(chain).map((t) => t.address), ...listed], [...dealt, ...seen], Infinity)
}

/** What `safe` holds now of the tokens the wallet reads (flatTokens), those it holds some of. */
export async function readFlatHoldings(db: IDBDatabase, local: FlatReader, safe: Address, listed: Address[] = []): Promise<Held[]> {
  return heldTokens(flatCtx(local), safe, await flatTokens(db, local.chain, safe, listed))
}

/** One token's amount held, symbol and decimals; null where it doesn't answer as an ERC-20 token. */
export async function readFlatToken(local: FlatReader, safe: Address, token: Address): Promise<{ symbol: string; decimals: number; balance: bigint } | null> {
  const ctx = flatCtx(local)
  const label = await tokenLabel(ctx, token)
  if (label.decimals === undefined) return null
  const balance = await ctx.client.readContract({ address: token, abi: ERC20_ABI, functionName: 'balanceOf', args: [safe] })
  return { symbol: label.symbol ?? 'tokens', decimals: label.decimals, balance }
}

export interface FlatActivity {
  /** newest first */
  entries: ActivityEntry[]
  /** whether the transfers in were read from the wallet's first block (for its own Safe) or the chain's start, not only the last `blocks` */
  complete: boolean
  blocks: bigint
  /** why a settled payment's receipt couldn't be read, where one couldn't: that payment isn't in
   * `entries`, and the caller says so */
  unread?: unknown
}

const eth = (value: bigint): ActivityAmount => ({ value, decimals: 18, symbol: 'ETH', token: null })

/** The Safe's activity: its settled payments from the wallet's records, and the transfers into it
 * over the last `blocks` blocks. */
export async function readFlatActivity(db: IDBDatabase, local: FlatReader, safe: Address, options: { listed?: Address[]; blocks?: bigint } = {}): Promise<FlatActivity> {
  const { client, chain } = local
  const ctx = flatCtx(local)
  safe = getAddress(safe)
  const settled = await flatRecords(db, chain, safe)
  const ran = settled.filter((r) => !neverRan(r.summary))
  const done = (await doneRecords(db, chain, safe)).filter((d) => !ran.some((r) => r.summary.hash === d.summary.hash))
  // the same payment signed again after its keys were retired has the same SafeTx hash: listed once, as it ran
  const never = new Map(settled.filter((r) => neverRan(r.summary)).map((r) => [r.summary.hash, r]))
  for (const r of [...ran, ...done]) never.delete(r.summary.hash)
  const records = [...ran, ...never.values()]
  const [tokens, latest, floor] = await Promise.all([
    flatTokens(db, chain, safe, options.listed, [...records, ...done]),
    client.getBlockNumber(),
    // Only the wallet's own Safe cannot predate the wallet's first block. Any other Safe (a team
    // Safe) may be older, and while locked the wallet's keys are sealed: only the window is read.
    flatSafeHistoryStart(db, local, safe).catch(() => undefined),
  ])
  const blocks = options.blocks ?? ACTIVITY_BLOCKS
  const window = latest >= blocks ? latest - blocks + 1n : 0n
  const fromBlock = floor !== undefined && floor > window ? floor : window
  const logs = <T>(read: (range: { fromBlock: bigint; toBlock: bigint }) => Promise<readonly T[]>) =>
    readChainLogs(chain, read, { fromBlock, toBlock: latest, floor: floor ?? 0n })

  const labels = new Map<string, Promise<Pick<ActivityAmount, 'symbol' | 'decimals'> | null>>()
  const label = (token: Address) => {
    const key = token.toLowerCase()
    if (!labels.has(key))
      labels.set(key, tokenLabel(ctx, token).then((l) => (l.decimals === undefined ? null : { symbol: l.symbol ?? 'tokens', decimals: l.decimals }), () => null))
    return labels.get(key)!
  }
  const times = new Map<bigint, Promise<number>>()
  const timeOf = (blockNumber: bigint) => {
    if (!times.has(blockNumber)) times.set(blockNumber, client.getBlock({ blockNumber }).then((b) => Number(b.timestamp) * 1000))
    return times.get(blockNumber)!
  }

  let unread: unknown
  type Placed = { entry: ActivityEntry; block: bigint; index: number; log: number }
  const own = async (r: FlatRecord): Promise<Placed | null> => {
    const s = r.summary
    if (!inActivity(s)) return null
    const receipt = neverRan(s) ? null : await client.getTransactionReceipt({ hash: s.transaction! }).catch((e) => ((unread ??= e), null))
    if (!receipt && !neverRan(s)) return null
    const ok = s.status !== 'failed'
    const d = decode(r.tx, safe).decoded
    let did: Pick<ActivityEntry, 'kind' | 'change' | 'amount' | 'party'>
    if (d.kind === 'eth' && d.value > 0n) did = { kind: 'sent', amount: eth(d.value), party: d.to }
    else if (d.kind === 'erc20') {
      const l = await label(d.token)
      did = { kind: 'sent', amount: l && { ...l, token: d.token, value: d.amount }, party: d.to }
    } else if (d.kind === 'cancel') did = { kind: 'other', change: 'rejection', amount: null, party: null }
    else did = { kind: 'call', amount: r.tx.value > 0n ? eth(r.tx.value) : null, party: r.tx.to }
    if (!receipt) {
      // it never ran: no transaction and no fee of its own (the refund recorded is the other's); placed where it was signed
      try {
        const block = BigInt(r.signed!)
        const entry: ActivityEntry = { id: s.hash, ...did, at: await timeOf(block), hash: null, explorer: null, ok: false, never: { instead: s.transaction ?? null } }
        return { entry, block, index: Number.MAX_SAFE_INTEGER, log: Number.MAX_SAFE_INTEGER }
      } catch (e) {
        unread ??= e
        return null
      }
    }
    // the relayer's fee, paid from the Safe in the same transaction (Safe 1.4.1 pays on ExecutionFailure too)
    const fee = s.refund && /^\d+$/.test(s.refund) ? BigInt(s.refund) : 0n
    const gasToken = BigInt(r.tx.gasToken) === 0n ? null : getAddress(r.tx.gasToken)
    const paid = fee > 0n ? (gasToken ? await label(gasToken).then((l) => l && { ...l, token: gasToken, value: fee }) : eth(fee)) : null
    const entry: ActivityEntry = {
      id: s.hash, ...did, at: await timeOf(receipt.blockNumber), hash: receipt.transactionHash as Hex, explorer: null, ok,
      ...(paid ? { moved: [{ ...paid, way: 'out' as const, fee: true as const }] } : fee > 0n ? { feeUnread: true as const } : {}),
    }
    return { entry, block: receipt.blockNumber, index: receipt.transactionIndex, log: Number.MAX_SAFE_INTEGER }
  }

  // one done in a block: listed while its execution is still on chain, `settling` until that is final
  const inBlock = async (r: FlatRecord): Promise<Placed | null> => {
    const { nonce, transaction, winner } = r.summary
    const run = await executionOf(local, safe, BigInt(nonce), transaction!).catch((e) => (notFound(e) || (unread ??= e), undefined))
    if (!run?.success || run.safeHash !== winner?.toLowerCase()) return null
    const p = await own({ ...r, summary: { ...r.summary, refund: String(run.refund) } })
    if (p && p.block > (await finalBlock(client, chain))) p.entry.settling = true
    return p
  }

  const [placed, received, transfers] = await Promise.all([
    Promise.all([...records.map(own), ...done.map(inBlock)]),
    logs((range) => client.getLogs({ address: safe, event: SAFE_RECEIVED, strict: true, ...range })),
    tokens.length ? logs((range) => client.getLogs({ address: tokens, event: TRANSFER, args: { to: safe }, strict: true, ...range })) : Promise.resolve([]),
  ])
  const incoming = async (log: { blockNumber: bigint; transactionHash: Hex; transactionIndex: number; logIndex: number }, from: Address, amount: ActivityAmount | null): Promise<Placed> => ({
    entry: { id: `${log.transactionHash}:${log.logIndex}`, kind: 'received', amount, party: from, at: await timeOf(log.blockNumber), hash: log.transactionHash, explorer: null, ok: true },
    block: log.blockNumber, index: log.transactionIndex, log: log.logIndex,
  })
  const rows = [
    ...placed.filter((p): p is Placed => p !== null),
    ...(await Promise.all(
      received.filter((l) => l.args.value > 0n && !isAddressEqual(l.args.sender, safe)).map((l) => incoming(l, getAddress(l.args.sender), eth(l.args.value))),
    )),
    ...(await Promise.all(
      transfers
        .filter((l) => l.args.value > 0n && !isAddressEqual(l.args.from, safe))
        .map(async (l) => {
          const d = await label(getAddress(l.address))
          return incoming(l, getAddress(l.args.from), d && { ...d, token: getAddress(l.address), value: l.args.value })
        }),
    )),
  ]
  rows.sort((a, b) => b.entry.at - a.entry.at || Number(b.block - a.block) || b.index - a.index || b.log - a.log)
  return { entries: rows.map((r) => r.entry), complete: fromBlock === (floor ?? 0n), blocks, ...(unread ? { unread } : {}) }
}
