// Whether a Safe's signers are quantum-protected, for the screens that add or join a Safe: the
// exposure check's library (exposure/src/lib, the engine of the website's check) run on this
// browser's RPC endpoint and Safe's Transaction Service, its report reduced to what those screens
// need. No words here: the screens write their own.
//
// An ordinary key's signatures rest on an elliptic curve: an attacker who can derive private keys
// from public keys can sign with it once its public key is known, and a key's public key becomes
// known when it signs. A Safe is protected when the signers that aren't quantum-safe can't reach
// its threshold together, so that a Winterlock signer (or another hash-based one) must sign.
//
// Where a key's signing shows: its transactions (its transaction count, on the chain) and the
// signatures Safe's Transaction Service holds for the Safe. A signature given off chain (a sign-in
// on a site, a permit never used) leaves no trace anyone can read, so a key with none found is
// "not known to have signed", never "has never signed".
//
// Reads: the library pins every chain read to one block; the client is the app's own (chain.ts,
// monotonicClient) at the endpoint Settings names, which asks a node that hasn't the block yet
// again, so the library reads at the latest block (lag 0). Safe's service is asked only where a
// key has sent no transaction, only while it is switched on (services.ts), and is asked again
// before each request.
//
// The member's own Winterlock signer is created on a chain when they first join a Safe there
// (admin.tsx); until then its address has no code, and the library reads it as a key. The check
// counts it as the Winterlock signer it will be, hash-based as this app sets it up, before the
// verdict and the way forward are worked out from the classes.

import { type Address, type PublicClient, createPublicClient, custom, isAddressEqual } from 'viem'
import {
  type CannotTellReason,
  type Change,
  CheckError,
  type Limit,
  type OwnerClass,
  type OwnerReport,
  type SafeReport,
  changesFor,
  checkSafe,
  chainById as checkedChain,
  exposingCount,
  verdictOf as verdictOfClasses,
} from '../../../exposure/src/lib'
import { monotonicClient, rpcUrlFor } from './chain'
import { CHAINS, chainOn } from './chains'
import { type RpcReason, reverted, rpcReason } from './rpc-errors'
import { SAFE_SERVICE_ID, needService, serviceOn } from './services'

/** What a signer is:
 * - winterlock: a Winterlock signer (AdminOwner), or the member's own before it is created;
 * - key: an ordinary key (ECDSA), with or without an EIP-7702 delegation;
 * - passkey: Safe's passkey signer (P-256);
 * - hash-based: a hash-based signer of another make (SPHINCs-'s standard owner);
 * - safe: another Safe, counted by its own signers;
 * - contract: a contract the check doesn't recognise;
 * - unknown: the RPC endpoint didn't answer for it. */
export type SignerKind = 'winterlock' | 'key' | 'passkey' | 'hash-based' | 'safe' | 'contract' | 'unknown'

/** What is known of an ordinary key's signing:
 * - sent: it sent `transactions` transactions (its transaction count);
 * - at-service: it sent none, and Safe's service holds `signatures` of its signatures that show
 *   its public key;
 * - not-known: none found where the check looked (see `serviceHistory` for how far that was). Not
 *   "has never signed": a signature given off chain leaves no trace;
 * - not-read: it sent none, and Safe's service couldn't be read (see `serviceHistory`). */
export type Signed = { state: 'sent'; transactions: number } | { state: 'at-service'; signatures: number } | { state: 'not-known' } | { state: 'not-read' }

/** A signer of the Safe. `quantumSafe`: true when it signs with hash-based keys only (for a Safe:
 * when that Safe is protected), false when its signatures rest on an elliptic curve (for a Safe:
 * when its own such signers can reach its threshold), null when the check can't tell (a verifier
 * it doesn't know; for a passkey, Safe's shared passkey signer with no key set up for this Safe). */
export type Signer =
  | {
      address: Address
      kind: 'key'
      quantumSafe: false
      signed: Signed
      /** an EIP-7702 delegation: code runs for the key, and it signed the delegation */
      delegated: boolean
      /** its private key is published (a development key): anyone can sign with it */
      published: boolean
    }
  | {
      address: Address
      kind: 'winterlock'
      quantumSafe: boolean | null
      /** the member's own Winterlock signer, with no code on this chain yet: created when they join */
      toCreate: boolean
    }
  | {
      address: Address
      kind: 'safe'
      quantumSafe: boolean | null
      /** the library's class of it, from its own verdict: exposed when its signers known to have
       * signed can reach its threshold, not-known when its other signers that aren't quantum-safe
       * can */
      class: OwnerClass
    }
  | { address: Address; kind: Exclude<SignerKind, 'key' | 'winterlock' | 'safe'>; quantumSafe: boolean | null }

/** Whether the check read that `s` signs with hash-based keys: a Winterlock signer, or a
 * hash-based signer of another make, that the library classes quantum-safe (the member's own
 * before it is created too). Never a key, a passkey, another Safe, or a signer it can't tell. The
 * address pictures' cue rests on it (ui.tsx, AddrPic). */
export const signsHashBased = (s: Signer): boolean => (s.kind === 'winterlock' || s.kind === 'hash-based') && s.quantumSafe === true

/** - protected: the signers that aren't quantum-safe can't reach the threshold together;
 * - not-protected: they can, without a Winterlock signer ("Not protected yet" on the screen);
 * - cannot-tell: the check can't judge, for `reasons` (the library's: unofficial-safe, no-threshold,
 *   unknown-owners where signers the check can't classify could make up the difference, modules). */
export type Verdict = { kind: 'protected' } | { kind: 'not-protected' } | { kind: 'cannot-tell'; reasons: CannotTellReason[] }

/** What would make the Safe protected, either way on its own. Adding a signer alone never does: the
 * same signers could still reach the threshold. */
export interface WayForward {
  /** Replace `count` of `candidates` with Winterlock signers. `candidates`: the signers that aren't
   * quantum-safe, those whose public key is known first (an ordinary key known to have signed, a
   * passkey), then the other ordinary ones, then those the check can't classify; each group in
   * the Safe's order. `choice`: the `count` to replace when the choice is clear (the known ones
   * first, a whole group at a time), null when it isn't. */
  replace: { count: number; candidates: Address[]; choice: Address[] | null }
  /** Or raise the threshold to `to` (of the same signers), so that a quantum-safe signer must sign;
   * null when the signers that aren't quantum-safe are all of them (1 of 1, say). */
  raiseThreshold: { to: number } | null
}

/** Safe's Transaction Service, where a key that sent no transaction may have signed:
 * - not-needed: no ordinary key is without transactions, so it wasn't asked;
 * - read: `complete` when every list was read to its end; otherwise it held more than the check
 *   reads, or stopped answering partway, and a key not found there may have signed in the rest;
 * - not-read: switched off in Settings (off), it doesn't know the Safe yet (not-indexed), it limited
 *   requests (rate-limited), or it didn't answer (failed). */
export type ServiceHistory = { state: 'not-needed' } | { state: 'read'; complete: boolean } | { state: 'not-read'; why: 'off' | 'not-indexed' | 'rate-limited' | 'failed' }

export interface SafeSigners {
  chain: number
  safe: Address
  /** the block every chain read was made at */
  block: bigint
  threshold: number
  /** in the Safe's order: their number is the number of signers */
  signers: Signer[]
  verdict: Verdict
  /** null unless the signers that aren't quantum-safe (with those the check can't classify) can
   * reach the threshold */
  wayForward: WayForward | null
  serviceHistory: ServiceHistory
  /** modules enabled on the Safe: a module can act without the signers, and the check doesn't
   * judge modules, so a Safe with one is protected only once they are checked by other means (with
   * a verdict of not-protected, the way forward alone doesn't make it protected) */
  modules: number
}

/** Why there is no answer:
 * - unsupported-network: the network isn't on in this build, or the check doesn't know Safe's
 *   official contracts there (Arbitrum Sepolia, OP Sepolia);
 * - rpc: the RPC endpoint didn't answer or refused, for `reason` (rpc-errors.ts);
 * - wrong-chain: the endpoint is for another chain;
 * - no-contract: nothing at the address on this network;
 * - not-a-safe: a contract that doesn't answer as a Safe. */
export type SafeCheckFailure = 'unsupported-network' | 'rpc' | 'wrong-chain' | 'no-contract' | 'not-a-safe'

export class SafeCheckError extends Error {
  constructor(
    readonly code: SafeCheckFailure,
    readonly reason?: RpcReason,
  ) {
    super(`Safe check: ${code}${reason ? ` (${reason})` : ''}`)
  }
}

/** Reads the Safe `safe` on chain `chain` and its signers. `you`: the member's own Winterlock
 * signer, counted as one where it has no code yet. Throws SafeCheckError. */
export async function checkSafeSigners(chain: number, safe: Address, deps: { db: IDBDatabase; you?: Address }): Promise<SafeSigners> {
  const { db, you } = deps
  // the networks both lists have: the app's, on in this build, and the check's
  const config = CHAINS.find((c) => c.id === chain)
  if (!config || !chainOn(config) || !checkedChain(chain)) throw new SafeCheckError('unsupported-network')
  // the endpoint's first failure that isn't a revert: the library keeps only its words, and the
  // screens say a failure by its reason
  let failure: unknown
  const own = monotonicClient(await rpcUrlFor(db, chain))
  const request = async (args: { method: string; params?: unknown }) => {
    try {
      return await own.request(args as never)
    } catch (e) {
      if (failure === undefined && !reverted(e)) failure = e
      throw e
    }
  }
  const client = createPublicClient({ transport: custom({ request }, { retryCount: 0 }) }) as PublicClient
  const asked = !!config.service && (await serviceOn(db, SAFE_SERVICE_ID))
  const service = asked
    ? {
        url: config.service!,
        // it may be switched off while the check runs
        fetch: async (input: RequestInfo | URL, init?: RequestInit) => {
          await needService(db, SAFE_SERVICE_ID)
          return fetch(input, init)
        },
      }
    : null
  let report: SafeReport
  try {
    report = await checkSafe(safe, { client, chainId: chain, service, lag: 0 })
  } catch (e) {
    if (e instanceof CheckError) throw new SafeCheckError(e.code, e.code === 'rpc' ? (failure === undefined ? 'other' : rpcReason(failure)) : undefined)
    throw e
  }
  report = withYours(report, you)
  return {
    chain,
    safe: report.address,
    block: report.block,
    threshold: report.threshold,
    signers: report.owners.map((o) => signerOf(o, you)),
    verdict: verdictOf(report),
    wayForward: wayForwardOf(report),
    serviceHistory: historyOf(report, asked, you),
    modules: report.modules.length,
  }
}

/** `o` is the member's own Winterlock signer, read as a key: its address has no code yet. */
const toCreate = (o: OwnerReport, you: Address | undefined) => !!you && o.facts.kind === 'key' && isAddressEqual(o.address, you)

/** The report with the member's own Winterlock signer, where it has no code yet, in the class it
 * will have once created (hash-based: this app sets its keys up so), and the verdict and the
 * changes worked out again from the classes, as the library works them out. */
function withYours(r: SafeReport, you: Address | undefined): SafeReport {
  if (!r.owners.some((o) => toCreate(o, you))) return r
  const owners = r.owners.map((o): OwnerReport => (toCreate(o, you) ? { ...o, class: 'hash-based' } : o))
  const verdict = verdictOfClasses({ threshold: r.threshold, classes: owners.map((o) => o.class), modules: r.modules.length, official: r.official.proxy && r.official.singleton })
  return { ...r, owners, verdict, changes: changesFor(verdict) }
}

const quantumSafe = (c: OwnerClass): boolean | null => (c === 'hash-based' ? true : c === 'unknown' ? null : false)

function signerOf(o: OwnerReport, you: Address | undefined): Signer {
  const { address, facts: f } = o
  const other = (kind: Exclude<SignerKind, 'key' | 'winterlock' | 'safe'>): Signer => ({ address, kind, quantumSafe: quantumSafe(o.class) })
  if (toCreate(o, you)) return { address, kind: 'winterlock', quantumSafe: true, toCreate: true }
  switch (f.kind) {
    case 'key':
    case 'delegated-key': {
      // undefined: the service wasn't needed; null: it was, and nothing could be read
      const sigs = f.kind === 'key' ? f.signatures : undefined
      const atService = sigs ? exposingCount(sigs.byType) : 0
      const signed: Signed =
        f.nonce > 0 ? { state: 'sent', transactions: f.nonce } : atService > 0 ? { state: 'at-service', signatures: atService } : sigs === null ? { state: 'not-read' } : { state: 'not-known' }
      return { address, kind: 'key', quantumSafe: false, signed, delegated: f.kind === 'delegated-key', published: !!f.published }
    }
    case 'admin':
      return { address, kind: 'winterlock', quantumSafe: quantumSafe(o.class), toCreate: false }
    case 'standard':
      return other('hash-based')
    case 'passkey':
    case 'passkey-shared':
      return other('passkey')
    case 'safe':
    case 'cycle':
    case 'not-read':
      return { address, kind: 'safe', quantumSafe: quantumSafe(o.class), class: o.class }
    case 'contract':
      return other('contract')
    case 'unread':
      return other('unknown')
  }
}

function verdictOf(r: SafeReport): Verdict {
  switch (r.verdict.kind) {
    case 'exposed':
    case 'exposed-as-owners-sign':
      return { kind: 'not-protected' }
    case 'protected':
      return { kind: 'protected' }
    case 'cannot-tell':
      return { kind: 'cannot-tell', reasons: r.verdict.reasons }
  }
}

const changeOf = <T extends Change['type']>(r: SafeReport, type: T) => r.changes.find((c): c is Extract<Change, { type: T }> => c.type === type)

function wayForwardOf(r: SafeReport): WayForward | null {
  const replace = changeOf(r, 'replace-owners')
  if (!replace) return null
  const raise = changeOf(r, 'raise-threshold')
  const groups = (['exposed', 'not-known', 'unknown'] as const).map((c) => r.owners.filter((o) => o.class === c).map((o) => o.address))
  let choice: Address[] = []
  for (const g of groups) {
    if (choice.length + g.length > replace.count) break
    choice = [...choice, ...g]
  }
  return {
    replace: { count: replace.count, candidates: groups.flat(), choice: choice.length === replace.count ? choice : null },
    raiseThreshold: raise ? { to: raise.to } : null,
  }
}

const limitOf = <T extends Limit['type']>(r: SafeReport, type: T) => r.limits.find((l): l is Extract<Limit, { type: T }> => l.type === type)

function historyOf(r: SafeReport, asked: boolean, you: Address | undefined): ServiceHistory {
  // the keys whose signing only the service can show, as the library decides to ask it; the
  // member's own Winterlock signer, not created yet, isn't one
  const keys = r.owners.flatMap((o) => (o.facts.kind === 'key' && o.facts.nonce === 0 && !toCreate(o, you) ? [o.facts] : []))
  if (keys.length === 0) return { state: 'not-needed' }
  if (!asked) return { state: 'not-read', why: 'off' }
  const unavailable = limitOf(r, 'service-unavailable')
  if (keys.some((k) => k.signatures === null)) return { state: 'not-read', why: unavailable?.reason ?? 'failed' }
  return { state: 'read', complete: !unavailable && !limitOf(r, 'service-cap') }
}
