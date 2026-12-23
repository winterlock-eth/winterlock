// A team Safe's payments from the flat wallet (#275, S6): propose, sign, hand in, follow. Fills
// the gap between the wallet's payment key for a team Safe (flat-owner.ts: teamState, teamVote) and
// the queues (queues.ts), which earlier slices wired for reading only.
//   propose  a transfer at the next free nonce (flows.ts, nextNonce), quoted with no signers named
//            (the relayer counts the threshold's costliest set), this browser's vote, posted to the
//            relayer's queue as the proposal
//   sign     a queued transaction this browser hasn't signed: checked as the queue screens check
//            what they would sign (takeover.ts), and no call to the Safe itself but a cancel
//            (teamSelfCall), its vote posted as a confirmation
//   hand in  where the signatures that count (flows.ts, collect) reach the threshold: at once by
//            the signer who completed it, or later by Send on its review
//   follow   where it stands: its signatures, handed in, in a block, paid; or replaced, where
//            another transaction used its nonce, as the Safe's execution at that nonce shows. Once
//            paid or failed it is recorded where the wallet's Activity reads its payments (flat-home.ts,
//            flatRecords)
// Each vote is sealed before it is posted (teamVote), so one whose answer was lost goes again as
// the same bytes. The wallet's own pending payment isn't used: one doesn't block the other.

import { type Address, type Hex, TransactionNotFoundError, getAddress, isAddressEqual } from 'viem'
import { readCtx } from './account-networks'
import { writeStrict } from './db'
import { type FlatIntent, checkIntentLive, checkIntentTarget, intentTx } from './flat-intent'
import { type Local, keptTeamVote, teamRegistration, teamState, teamVote } from './flat-owner'
import { type Execution, confirmation, consumedNonce, executionOf } from './flat-receipt'
import { type FlatQuote, flatTxJson, quoteFlat, withFlatRefund } from './flat-relay'
import { type FlatToken, listedToken } from './flat-tokens'
import { transferIntent } from './flat-transfer'
import { type Collected, type Env, type Step, collect, listingHash, nextNonce, safeTxHash } from './flows'
import { Refused } from './keylog'
import { type Posted, keepsSignature, postConfirmation, postProposal, queuesFor, roomAt, transaction } from './queues'
import { type RelayedView, RelayerError, handIn, relayerTerms, relayerUrl } from './relayer'
import { SAFE_ABI, type SafeTx, decode, fromService, pack } from './safe'
import { relayed } from './safe-quote'
import { FLAT_INCLUDED_PREFIX } from './sealed'
import { ServiceError } from './service'
import { TEAM_NOT_CALL, TEAM_SELF_CALL, refuseTakeover, teamSelfCall } from './takeover'

export { teamSelfCall }

export const TEAM_TEXTS = {
  noKey: 'This browser has no payment key for this Safe. Add the Safe again to get one.',
  noRelayer: 'The relayer gave no quote. Choose Review to try again.',
  hash: 'The transaction does not match its hash.',
  short: (have: number, of: number) => `It has ${have} of ${of} signatures.`,
  other: 'The relayer answered about another transaction.',
  refused: 'The relayer refused it.',
  /** another transaction used its nonce (johba's words for a superseded payment, flat-send.tsx) */
  replaced: 'A different transaction used this nonce. Check what executed before paying again.',
  failed: 'The payment failed and used the nonce. Check the fee before paying again.',
  /** a new review of more ETH than the Safe holds now */
  balance: 'This Safe no longer holds that much ETH.',
  /** a new review of anything but a plain transfer */
  notAgain: 'Only a transfer of ETH or a listed token can be reviewed again here.',
  /** the relayer refused the signed fee (FeeMovedError) */
  moved: 'ETH’s price moved since you signed, so this payment’s fee no longer covers the relayer.',
  /** what a new review at today's price is for (reviewAgain) */
  again: 'ETH’s price moved since you signed.\nReview again at today’s price.',
  /** on that review: the one signed before stands */
  both: (nonce: bigint) => `The payment you signed before isn’t cancelled: it can still go through if ETH’s price recovers. Both use nonce ${nonce}, so only one of the two can. This one needs new signatures.`,
  /** a vote on a call to the Safe itself (teamSelfCall): `what`, the call as takeover.ts names it */
  selfCall: TEAM_SELF_CALL,
  /** a vote on a delegatecall or a batch (teamSelfCall) */
  notCall: TEAM_NOT_CALL,
}

/** A transfer from a team Safe as it will be proposed: its intent, the transaction with the
 * relayer's refund, its SafeTx hash, the quote, and the Safe's threshold when it was read. */
export interface TeamProposal {
  chain: number
  safe: Address
  owner: Address
  intent: FlatIntent
  tx: SafeTx
  hash: Hex
  quote: FlatQuote
  threshold: number
}

/** The review of `amount` (as typed) of `token` (none: ETH) to `to` from the team Safe `safe`: the
 * wallet's transfer checks (flat-transfer.ts, flat-intent.ts) on the Safe as it reads now, at the
 * next free nonce, quoted without named signers. */
export async function reviewTeamTransfer(env: Env, local: Local, safe: Address, to: string, amount: string, token?: FlatToken): Promise<TeamProposal> {
  const team = await teamState(env, local, safe)
  if (!team.registration) throw new Error(TEAM_TEXTS.noKey)
  const nonce = BigInt(await nextNonce(env, local.chain, team.safe, Number(team.nonce)))
  const wallet = { owner: team.owner, safe: team.safe, nonce, balance: team.balance, registration: team.registration }
  return quoted(env, local, team, wallet, transferIntent(wallet, to, amount, token).intent)
}

/** The review again, at today's quote, of the payment `old` that the relayer doesn't take at its
 * signed fee: the same call at the same nonce, a transaction of its own that needs its own
 * signatures. `old` isn't cancelled: whichever goes first uses the nonce. Signing twice at a nonce is
 * safe for this browser's key for a team Safe, which is stateless (keylog.ts, recordStatelessThen);
 * never use this for the wallet's own Safe, whose one-time keys have one payment a nonce. Only an
 * ETH or listed token transfer; refused before anything is signed where the relayer's queue has no
 * room for one more. */
export async function reviewAgain(env: Env, local: Local, safe: Address, old: SafeTx): Promise<TeamProposal> {
  const team = await teamState(env, local, safe)
  if (!team.registration) throw new Error(TEAM_TEXTS.noKey)
  if (team.nonce > old.nonce) throw new Error(TEAM_TEXTS.replaced)
  const { nonce } = old
  const wallet = { owner: team.owner, safe: team.safe, nonce, balance: team.balance, registration: team.registration }
  const d = decode(old, team.safe).decoded
  const token = d.kind === 'erc20' ? listedToken(local.chain, d.token) : undefined
  const intent: FlatIntent | null = d.kind === 'eth' ? { kind: 'eth', nonce, to: d.to, value: d.value } : d.kind === 'erc20' && token ? { kind: 'erc20', nonce, token, to: d.to, amount: d.amount } : null
  const base = intent && intentTx(intent, team.safe)
  // the very call signed before, or none
  if (!base || !isAddressEqual(base.to, old.to) || base.value !== old.value || base.data.toLowerCase() !== old.data.toLowerCase() || base.operation !== old.operation) throw new Error(TEAM_TEXTS.notAgain)
  if (old.value > team.balance) throw new Error(TEAM_TEXTS.balance)
  const p = await quoted(env, local, team, wallet, intent)
  await roomAt(await queuesFor(env.db, local.chain), team.safe, p.tx, p.hash, team.owner)
  return p
}

/** `intent` as a proposal of `team`'s: the wallet's checks, the relayer's quote and the hash. */
async function quoted(env: Env, local: Local, team: Awaited<ReturnType<typeof teamState>>, wallet: Parameters<typeof checkIntentTarget>[2] & Parameters<typeof quoteFlat>[1], intent: FlatIntent): Promise<TeamProposal> {
  const base = intentTx(intent, team.safe)
  await checkIntentTarget(env.db, local, wallet, intent)
  await checkIntentLive(local, wallet, intent)
  const quote = await quoteFlat(local.chain, wallet, base, team)
  if (!quote) throw new Error(TEAM_TEXTS.noRelayer)
  await checkIntentTarget(env.db, local, wallet, intent, quote.receiver)
  const tx = withFlatRefund(base, quote)
  if ((await safeTxHash(env.core, local.chain, team.safe, tx)).toLowerCase() !== quote.hash) throw new Error('The quoted payment hash does not match the reviewed fields.')
  return { chain: local.chain, safe: team.safe, owner: team.owner, intent, tx, hash: quote.hash, quote, threshold: Number(team.threshold) }
}

/** The relayer's refusal of a hand-in whose refund, at ETH's price now, is worth less than its fee
 * (relayer/src/handin.ts): it stands until the price recovers, however often it is sent again. */
const FEE_REFUSED = /the refund doesn[’']t cover this relayer[’']s fee/i

export class FeeMovedError extends Error {
  constructor() {
    super(TEAM_TEXTS.moved)
  }
}

/** What a post did: the queues' note (Posted), and the relayer's record where it was handed in. */
export type Signed = Posted & { hash: Hex; handed: RelayedView | null }

/** Proposes `p`: this browser's vote, sealed, posted to the relayer's queue as the proposal; handed
 * in where it already completes the threshold. */
export async function proposeTeam(env: Env, local: Local, p: TeamProposal, step: Step): Promise<Signed> {
  step('Signing the payment')
  const { hash, signature } = await teamVote(env, local, p.safe, p.tx)
  if (hash !== p.hash) throw new Error('The quoted payment hash does not match the reviewed fields.')
  const posted = await postProposal(await queuesFor(env.db, p.chain), p.safe, p.tx, hash, p.owner, signature, step)
  return { ...posted, hash, handed: await handInIfReady(env, local.chain, p.safe, p.tx, hash, step) }
}

/** Whether this browser has signed the SafeTx `hash` of `safe`: its vote is sealed before it is
 * posted anywhere, so where there is none, nothing was signed or sent. */
export const keepsVote = async (env: Env, chain: number, safe: Address, hash: Hex): Promise<boolean> => !!(await keptTeamVote(env.db, chain, safe, hash))

/** Whether the relayer's queue holds this browser's vote, as `owner`, on the SafeTx `hash`: a post
 * whose answer was lost was taken after all. */
export async function relayerHoldsVote(env: Env, chain: number, safe: Address, owner: Address, hash: Hex): Promise<boolean> {
  const signature = await keptTeamVote(env.db, chain, safe, hash)
  if (!signature) return false
  const { relayer } = await queuesFor(env.db, chain)
  return !!relayer && keepsSignature(relayer.read, hash, owner, signature)()
}

/** A queued transaction of `safe`, by its SafeTx hash, with fields that hash to it. */
export async function queuedTx(env: Env, chain: number, safe: Address, hash: Hex): Promise<SafeTx> {
  const rec = (await transaction(await queuesFor(env.db, chain), hash, listingHash(env.core, chain, safe))).value
  const tx = fromService(rec)
  if ((await safeTxHash(env.core, chain, safe, tx)).toLowerCase() !== hash.toLowerCase()) throw new Error(TEAM_TEXTS.hash)
  return tx
}

/** Signs the queued transaction `hash` of the team Safe `safe` as `owner` (this wallet's signer):
 * refused where it calls the Safe itself (teamSelfCall), could take the Safe over or pays a refund
 * to anyone but the relayer (takeover.ts); this browser's vote, sealed, posted as a confirmation;
 * handed in where it completes the threshold. */
export async function signTeam(env: Env, local: Local, safe: Address, owner: Address, hash: Hex, step: Step): Promise<Signed> {
  const { chain } = local
  const tx = await queuedTx(env, chain, safe, hash)
  const self = teamSelfCall(tx, safe)
  if (self) throw new Refused(self)
  const url = await relayerUrl(env.db)
  await refuseTakeover(await readCtx(env.db, chain), safe, tx, 'queue', () => relayerTerms(url))
  step('Signing the transaction')
  const { signature } = await teamVote(env, local, safe, tx)
  const posted = await postConfirmation(await queuesFor(env.db, chain), safe, tx, hash, owner, signature, step)
  return { ...posted, hash, handed: await handInIfReady(env, chain, safe, tx, hash, step) }
}

/** Hands `tx` in where the signatures that count reach the threshold and its nonce isn't used;
 * null where not. */
export async function handInIfReady(env: Env, chain: number, safe: Address, tx: SafeTx, hash: Hex, step: Step): Promise<RelayedView | null> {
  const c = await collect(env, chain, safe, hash)
  if (!c.hashOk || c.sigs.length < c.threshold || Number(tx.nonce) < c.nonce) return null
  return handInTeam(env, chain, safe, tx, hash, c, step)
}

/** Hands the fully signed `tx` to the relayer (POST /transactions): the threshold's signatures
 * that count (`c`, flows.ts's collect), in owner order (safe.ts, pack). A later nonce waits there
 * for its turn. */
export async function handInTeam(env: Env, chain: number, safe: Address, tx: SafeTx, hash: Hex, c: Collected, step: Step): Promise<RelayedView> {
  if (!c.hashOk || c.sigs.length < c.threshold) throw new Error(TEAM_TEXTS.short(c.sigs.length, c.threshold))
  // the relayer's quote counts the threshold's signatures: no more
  const sigs = [...c.sigs].sort((a, b) => (BigInt(a.owner) < BigInt(b.owner) ? -1 : 1)).slice(0, c.threshold)
  step('Handing it to the relayer')
  const rec = await handIn(await relayerUrl(env.db), { chainId: chain, safe, safeTx: flatTxJson(tx), signatures: pack(sigs) }).catch((e: unknown) => {
    throw e instanceof RelayerError && FEE_REFUSED.test(e.message) ? new FeeMovedError() : e
  })
  if (rec.id?.toLowerCase() !== hash.toLowerCase() || rec.chainId !== chain || getAddress(rec.safe) !== getAddress(safe)) throw new Error(TEAM_TEXTS.other)
  if (rec.status === 'refused') throw new Error(rec.reason || TEAM_TEXTS.refused)
  return rec
}

/** Hands in the queued transaction `hash` of `safe` (Send on its review). */
export async function sendTeam(env: Env, chain: number, safe: Address, hash: Hex, step: Step): Promise<RelayedView> {
  const tx = await queuedTx(env, chain, safe, hash)
  return handInTeam(env, chain, safe, tx, hash, await collect(env, chain, safe, hash), step)
}

/** The relayer failed while the transaction's nonce is still open on chain: the chain read
 * succeeded and the nonce is unused, so a retry of a lost post can still proceed. */
export class RelayerStandingError extends Error {
  constructor(cause: unknown) {
    super(cause instanceof Error ? cause.message : String(cause), { cause })
    this.name = 'RelayerStandingError'
  }
}

/** Where a team Safe's transaction stands: waiting for signatures (`have` of `of` that count);
 * fully signed but not handed in (`ready`; `why`, the relayer's refusal where it refused it); handed
 * in (`behind`: the Safe's nonce, where it waits at the relayer behind that earlier transaction;
 * `sent`: the relayer says it has put it on its way, its word alone); in
 * a block not final yet (`ok`: its call succeeded, so it is paid unless a reorganization drops the
 * block); paid; failed, where its call failed or another transaction used its nonce. */
export type TeamStanding =
  | { phase: 'signatures'; have: number; of: number }
  | { phase: 'ready'; have: number; of: number; why?: string }
  | { phase: 'sending'; behind?: bigint; sent?: true }
  | { phase: 'included'; block: bigint; transaction: Hex; ok: boolean }
  | { phase: 'paid'; transaction: Hex }
  | { phase: 'failed'; transaction?: Hex; why: string }

/** Where `tx` (SafeTx hash `hash`) of the team Safe `safe` stands (TeamStanding): the relayer's
 * record of it (none where it doesn't hold it; its error stands while the nonce is still open:
 * safe-quote.ts, relayed), its execution checked on the wallet's own RPC (flat-receipt.ts), the
 * Safe's nonce, and its signatures as the Safe counts them. Once its nonce is used, the Safe's
 * execution at that nonce says whether it was this transaction: one executed directly, or whose
 * record the relayer no longer has, is paid all the same. Paid once its block is final: recorded
 * then for Activity, which lists it from its block on (keepRun); one that failed, once it is final. */
export async function teamStanding(env: Env, local: Local, safe: Address, tx: SafeTx, hash: Hex): Promise<TeamStanding> {
  const { chain, client } = local
  let rec: RelayedView | null = null
  let relayerError: unknown
  try {
    rec = await relayed(env, hash)
  } catch (e) {
    relayerError = e
  }
  if (rec && (rec.id?.toLowerCase() !== hash.toLowerCase() || getAddress(rec.safe) !== getAddress(safe))) throw new Error(TEAM_TEXTS.other)
  const ran = async (run: Execution): Promise<TeamStanding> => {
    const transaction = run.receipt.transactionHash
    const { final } = await confirmation(client, chain, run.receipt.blockNumber, run.receipt.blockHash)
    if (run.success || final) await keepRun(env.db, chain, getAddress(safe), tx, hash, run, final)
    if (!final) return { phase: 'included', block: run.receipt.blockNumber, transaction, ok: run.success }
    if (!run.success) return { phase: 'failed', transaction, why: TEAM_TEXTS.failed }
    return { phase: 'paid', transaction }
  }
  // sent, it may be in a block before the relayer says so
  if ((rec?.status === 'sent' || rec?.status === 'included') && rec.txHash) {
    const run = await executionOf(local, getAddress(safe), tx.nonce, rec.txHash).catch((e: unknown) => {
      if (rec.status === 'sent' && e instanceof TransactionNotFoundError) return undefined
      throw e
    })
    if (run && run.safeHash.toLowerCase() === hash.toLowerCase()) return ran(run)
  }
  const nonce = await client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce' })
  // the relayer's word that it is on its way, until it says included: the nonce can be used by then.
  // A later nonce waits there for the Safe's next one.
  if (rec?.status === 'sent') return { phase: 'sending', sent: true }
  if (rec?.status === 'waiting') return tx.nonce > nonce ? { phase: 'sending', behind: nonce } : { phase: 'sending' }
  if (nonce > tx.nonce) {
    const used = await usedNonce(local, getAddress(safe), tx.nonce)
    if (used.safeHash.toLowerCase() === hash.toLowerCase()) return ran(used)
    return { phase: 'failed', why: TEAM_TEXTS.replaced }
  }
  if (relayerError !== undefined) throw new RelayerStandingError(relayerError)
  let c: Collected
  try {
    c = await collect(env, chain, safe, hash)
  } catch (e) {
    // not held at the relayer's queue while the nonce is open, whether Safe's service also
    // answered 404 or failed to answer at all
    if (e instanceof ServiceError && (e.status === 404 || (!!e.away?.length && e.away.every((s) => s === 'service')))) {
      const threshold = Number(await client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'getThreshold' }))
      return { phase: 'signatures', have: 0, of: threshold }
    }
    throw e
  }
  const counts = { have: c.sigs.length, of: c.threshold }
  if (c.sigs.length < c.threshold) return { phase: 'signatures', ...counts }
  return { phase: 'ready', ...counts, ...(rec?.status === 'refused' ? { why: rec.reason || TEAM_TEXTS.refused } : {}) }
}

/** The Safe's execution that used `nonce`, verified on chain (flat-receipt.ts, consumedNonce), from
 * the last block where the nonce was still open: looked for back from the latest block, twice as far
 * each step, then narrowed. Needs the Safe's state at those blocks. */
async function usedNonce(local: Local, safe: Address, nonce: bigint): Promise<Execution> {
  // a read that fails, from before the Safe existed say, counts as open: consumedNonce checks the
  // block it starts from
  const at = (blockNumber: bigint) => local.client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce', blockNumber }).catch(() => -1n)
  let high = await local.client.getBlockNumber()
  let low = high > 0n ? high - 1n : 0n
  for (let back = 2n; low > 0n && (await at(low)) > nonce; back *= 2n) {
    high = low
    low = high > back ? high - back : 0n
  }
  while (low + 1n < high) {
    const mid = (low + high) / 2n
    if ((await at(mid)) <= nonce) low = mid
    else high = mid
  }
  return consumedNonce(local, safe, nonce, low, high)
}

/** A team Safe's executed transaction, paid or failed, where Activity reads the wallet's payments
 * (flat-home.ts, flatRecords: flat-outcome.v1:<chain>:<safe>:<SafeTx hash>:<registration>, the
 * registration of this browser's payment key for the Safe), sealed as they are. Not the wallet's last
 * outcome, which is its own Safe's. Before its block is final (`final` false), one paid is only a hint
 * under a key of its own, which Activity checks on chain at each read; one that failed isn't kept yet.
 * Without a key here there is nothing to record it under. */
async function keepRun(db: IDBDatabase, chain: number, safe: Address, tx: SafeTx, hash: Hex, run: Execution, final: boolean) {
  const registration = await teamRegistration(db, chain, safe)
  if (!registration) return
  const summary = { status: run.success ? ('paid' as const) : ('failed' as const), hash, safe, nonce: String(tx.nonce), transaction: run.receipt.transactionHash, winner: hash, refund: String(run.refund) }
  await writeStrict(db, 'settings', [{ key: `${final ? 'flat-outcome.v1:' : FLAT_INCLUDED_PREFIX}${chain}:${safe}:${hash}:${registration}`, value: { saved: { safeTx: flatTxJson(tx) }, summary } }])
}
