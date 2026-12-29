// The operations the core's worker runs, over the WebAssembly bindings (core-wasm). The worker
// (serve.ts) and the unit tests run this same code; the tests load the WebAssembly in Node.
//
// The workers have separate operation tables:
//   the device worker   long-lived: this browser's device key, its key trees and their enrolment,
//                       the key log's one-time signatures, hashes and checks
//   a flat manager      short-lived: a single flat manager key for configuration, grants and
//                       retirement. The worker never returns the seed.

import { type Derivation, type ManagerDerivation, derivation, managerDerivation } from '../lib/derivation'
import type * as Wasm from '../wasm/core.js'

export type Progress = (done: number, total: number) => void
export type Op = (args: any, progress: Progress) => unknown | Promise<unknown>

const STEP = 16

export function u64(b: Uint8Array, at: number): number {
  const v = new DataView(b.buffer, b.byteOffset + at, 8).getBigUint64(0)
  if (v > BigInt(Number.MAX_SAFE_INTEGER)) throw new Error('number out of range')
  return Number(v)
}

export function build(builder: { total(): number; done(): number; step(n: number): number }, progress: Progress) {
  const total = builder.total()
  progress(0, total)
  while (builder.done() < total) progress(builder.step(STEP), total)
}

type FlatKey = { derivation: Derivation; seed: Uint8Array; keptLeaves: Uint8Array; publicKey: Uint8Array }
type FlatOriginal = { seed: Uint8Array; publicKey: Uint8Array; records: Uint8Array }
/** A leanSPHINCS:160-v1 device key as the app keeps it: 32 random bytes of its own, never recovery
 * words, with its 40-byte public key and its kept nodes, and the records of its signatures. */
type FlatL160 = { entropy: Uint8Array; publicKey: Uint8Array; keptNodes: Uint8Array; records: Uint8Array }
type FlatOperation = { ctx: Uint8Array; op: number; body: Uint8Array }
type FlatSeed = { derivation: Derivation; seed: Uint8Array; issuerCtx: Uint8Array; salt: Uint8Array }
type FlatTree = { safe: Uint8Array; start: number }
type FlatPayment = FlatTree & { ctx: Uint8Array; cache: Uint8Array; tx: Uint8Array; uses: Uint8Array }
type FlatVote = { ctx: Uint8Array; safe: Uint8Array; message: boolean; payload: Uint8Array }

export function deviceOps(w: typeof Wasm): Record<string, Op> {
  // Cache per derivation and public key. Never reuse a key across versions.
  const keys = new Map<string, Wasm.StatelessKey>()
  const hex = (b: Uint8Array) => Array.from(b, (x) => x.toString(16).padStart(2, '0')).join('')

  function deviceKey(seed: Uint8Array, kept: Uint8Array, publicKey: Uint8Array, version?: Derivation): Wasm.StatelessKey {
    const path = derivation(version)
    const id = path + hex(publicKey)
    let k = keys.get(id)
    if (!k) {
      k = w.StatelessKey.device_from_cache_versioned(seed, kept, publicKey, path)
      keys.set(id, k)
    }
    return k
  }

  return {
    /** Locked (lib/vault.ts): the device keys kept between calls go. */
    forgetKeys() {
      for (const k of keys.values()) k.free()
      keys.clear()
      return true
    },
    newDeviceKey(a: { seed: Uint8Array; derivation?: Derivation }, progress) {
      const path = derivation(a.derivation)
      const b = w.KeyBuilder.device_versioned(a.seed, path)
      build(b, progress)
      const k = b.finish()
      const out = { publicKey: k.public_key(), keptLeaves: k.kept_leaves() }
      keys.set(path + hex(out.publicKey), k)
      return out
    },
    safeTxHash(a: { chain: number; safe: Uint8Array; tx: Uint8Array }) {
      return w.safe_tx_hash(BigInt(a.chain), a.safe, a.tx)
    },
    // Flat v1 uses the same durable per-key budget but a distinct signing domain.
    flatOperationDigest(a: FlatOperation) {
      return w.flat_operation_digest(a.ctx, a.op, a.body)
    },
    // Original leanSphincs (b10), derived from fresh entropy for the EVM path.
    // These calls do not retain a key in the device worker between signatures.
    flatOriginalVerify(a: { publicKey: Uint8Array; digest: Uint8Array; proof: Uint8Array }) {
      return w.stateless_verify(a.publicKey, a.digest, a.proof)
    },
    flatOriginalKey(a: { seed: Uint8Array }) {
      return w.flat_original_key(a.seed)
    },
    flatOriginalOperation(a: FlatOperation & FlatOriginal) {
      if (!Number.isInteger(a.op) || a.op < 0 || a.op > 5) throw new Error('Invalid flat operation.')
      return w.flat_original_operation(a.seed, a.publicKey, a.ctx, a.op, a.body, a.records)
    },
    flatOriginalVote(a: FlatVote & FlatOriginal) {
      return w.flat_original_vote(a.seed, a.publicKey, a.ctx, a.safe, a.message, a.payload, a.records)
    },
    // leanSPHINCS:160-v1 device keys (experimental: tested, not proved). Each call opens the key
    // from its entropy and kept nodes and checks that it is the enrolled public key. None is kept
    // in the device worker between signatures.
    flatL160Key(a: { entropy: Uint8Array }) {
      const k = w.flat_l160_key(a.entropy)
      try {
        return { publicKey: k.public_key(), material: k.material(), keptNodes: k.kept_nodes() }
      } finally {
        k.free()
      }
    },
    flatL160Possession(a: FlatOperation & FlatL160) {
      if (a.op !== 2) throw new Error('Expected a possession request.')
      return w.flat_l160_operation(a.entropy, a.publicKey, a.keptNodes, a.ctx, a.op, a.body, a.records)
    },
    flatL160Vote(a: FlatVote & FlatL160) {
      return w.flat_l160_vote(a.entropy, a.publicKey, a.keptNodes, a.ctx, a.safe, a.message, a.payload, a.records)
    },
    /** Eight words to compare on two devices before a key is allowed. No secret. */
    flatL160CheckCode(a: { material: Uint8Array }) {
      return w.flat_l160_check_code(a.material)
    },
    /** As statelessStep, for a leanSPHINCS:160-v1 device key and with its limit: 1 record it first, 2 sign, 0 the budget is spent. */
    flatL160Step(a: { records: Uint8Array; digest: Uint8Array }) {
      return w.flat_l160_step(a.records, a.digest)
    },
    /** Whether `proof` (6,812 bytes) starts with `publicKey` (40 bytes) and holds its signature of `digest`. */
    flatL160Verify(a: { publicKey: Uint8Array; digest: Uint8Array; proof: Uint8Array }) {
      return w.flat_l160_verify(a.publicKey, a.digest, a.proof)
    },
    flatSignPossession(a: FlatOperation & FlatKey & { records: Uint8Array }) {
      if (a.op !== 2) throw new Error('Expected a possession request.')
      return deviceKey(a.seed, a.keptLeaves, a.publicKey, a.derivation).flat_sign_operation(a.ctx, a.op, a.body, a.records)
    },
    flatVoteDigest(a: FlatVote) {
      return w.flat_vote_digest(a.ctx, a.safe, a.message, a.payload)
    },
    flatSignVote(a: FlatVote & FlatKey & { records: Uint8Array }) {
      return deviceKey(a.seed, a.keptLeaves, a.publicKey, a.derivation).flat_sign_vote(a.ctx, a.safe, a.message, a.payload, a.records)
    },

    flatBuildTree(a: FlatSeed & FlatTree & { row: Uint8Array; height: number }, progress) {
      const b = w.TreeBuilder.flat(a.seed, a.issuerCtx, a.row, a.safe, BigInt(a.start), a.salt, a.height, a.derivation)
      build(b, progress)
      const cache = b.finish()
      return { cache, root: w.tree_root(cache), material: w.flat_tree_material(cache) }
    },
    flatTreeUse(a: FlatPayment) {
      const r = w.flat_tree_use(a.ctx, a.safe, BigInt(a.start), a.cache, a.tx, a.uses)
      return { already: r[0] === 1, keyIndex: u64(r, 1), digest: r.slice(9) }
    },
    flatSignTree(a: FlatSeed & FlatPayment) {
      return w.flat_sign_tree(a.seed, a.issuerCtx, a.ctx, a.safe, BigInt(a.start), a.salt, a.cache, a.tx, a.uses, a.derivation)
    },
    /** The budget machine's step for a stateless signature of `digest`: 1 record it first, 2 sign, 0 the budget is spent. */
    statelessStep(a: { records: Uint8Array; digest: Uint8Array }) {
      return w.stateless_step(a.records, a.digest)
    },
  }
}

/** Opening another manager clears the previous one, even when the new seed,
 * derivation or saved public key is invalid. End the worker after the operation. */
export function flatManagerOps(w: typeof Wasm): Record<string, Op> {
  let key: Wasm.FlatManagerKey | undefined
  // the words' default key by ERC-8499, held for its one proof of possession
  let words: Wasm.FlatWordsKey | undefined

  function forget() {
    key?.free()
    key = undefined
    words?.free()
    words = undefined
    return true
  }

  function current() {
    if (!key) throw new Error('Open the flat manager first.')
    return key
  }

  return {
    forget,
    /** The recovery words of a manager seed: 12 for 16 bytes, 24 for 32. */
    managerWords(a: { seed: Uint8Array }) {
      return w.flat_manager_words(a.seed).split(' ')
    },
    /** The manager seed of 12 or 24 typed words; a refusal is a code that repeats none of them. */
    managerSeed(a: { text: string }) {
      return w.flat_manager_seed(a.text)
    },
    openFlatManager(a: { seed: Uint8Array; derivation?: ManagerDerivation; expected?: Uint8Array }) {
      forget()
      const next = w.FlatManagerKey.from_seed_versioned(a.seed, managerDerivation(a.derivation))
      const material = next.public_key()
      const expected = a.expected
      if (expected !== undefined &&
          (expected.length !== material.length || material.some((b, i) => b !== expected[i]))) {
        next.free()
        throw new Error('The saved manager key does not match.')
      }
      key = next
      return material
    },
    /** Makes the words' default key and gives its material. Only its possession can be signed here. */
    openFlatWords(a: { seed: Uint8Array }) {
      words?.free()
      words = undefined
      words = w.FlatWordsKey.from_seed(a.seed)
      return words.material()
    },
    flatWordsPossession(a: FlatOperation & { records: Uint8Array }) {
      if (a.op !== 2) throw new Error('Expected a possession request.')
      if (!words) throw new Error('Open the words’ key first.')
      return words.possession(a.ctx, a.body, a.records)
    },
    flatSignConfigure(a: FlatOperation & { records: Uint8Array }) {
      if (a.op !== 0) throw new Error('Expected a verifier configuration request.')
      return current().flat_sign_operation(a.ctx, a.op, a.body, a.records)
    },
    flatSignGrant(a: FlatOperation & { records: Uint8Array }) {
      if (a.op !== 1) throw new Error('Expected a grant request.')
      return current().flat_sign_operation(a.ctx, a.op, a.body, a.records)
    },
    /** The proof that this manager key holds itself, for the change that makes it the wallet's: an
     * edit of the manager's own row, which the manager before it signs. */
    flatManagerPossession(a: FlatOperation & { records: Uint8Array }) {
      if (a.op !== 2) throw new Error('Expected a possession request.')
      return current().flat_sign_operation(a.ctx, a.op, a.body, a.records)
    },
    flatSignRetire(a: FlatOperation & { records: Uint8Array }) {
      if (a.op !== 3) throw new Error('Expected a group retirement request.')
      return current().flat_sign_operation(a.ctx, a.op, a.body, a.records)
    },
  }
}
