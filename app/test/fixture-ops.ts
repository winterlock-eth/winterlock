// Test-only adapter for the historical Safe and key fixtures. These methods
// are deliberately absent from the browser worker's dispatch tables.
import { type Op, build, u64 } from '../src/core/ops'
import { derivation, type Derivation } from '../src/lib/derivation'
import type * as Wasm from '../src/wasm/core.js'

export function fixtureOps(w: typeof Wasm): Record<string, Op> {
  const deviceKey = (seed: Uint8Array, kept: Uint8Array, key: Uint8Array, path?: Derivation) =>
    w.StatelessKey.device_from_cache_versioned(seed, kept, key, derivation(path))
  return {
    pickUse(a: { chain: number; safe: Uint8Array; root: Uint8Array; start: number; height: number; nonce: number; hash: Uint8Array; uses: Uint8Array }) {
      const r = w.pick_use(BigInt(a.chain), a.safe, a.root, BigInt(a.start), a.height, BigInt(a.nonce), a.hash, a.uses)
      return { slot: r[0], already: r[1] === 1, keyIndex: u64(r, 2) }
    },
    // --- AdminOwner: this device's key in a slot, and its trees ---

    /** The tree of this device's key for a Safe under an AdminOwner: the key in `slot`, filled by operation `setting`. */
    adminBuildTree(a: { derivation?: Derivation; seed: Uint8Array; chain: number; owner: Uint8Array; safe: Uint8Array; slot: number; setting: number; start: number; salt: Uint8Array; height: number }, progress) {
      const b = w.TreeBuilder.admin_versioned(a.seed, BigInt(a.chain), a.owner, a.safe, a.slot, a.setting, BigInt(a.start), a.salt, a.height, derivation(a.derivation))
      build(b, progress)
      const cache = b.finish()
      return { cache, root: w.tree_root(cache) }
    },
    /** enroll's calldata, with the device key's signature of the tree's digest. The app records the signature first. */
    adminEnrollCall(a: { derivation?: Derivation; seed: Uint8Array; keptLeaves: Uint8Array; publicKey: Uint8Array; chain: number; owner: Uint8Array; safe: Uint8Array; slot: number; setting: number; root: Uint8Array; height: number; start: number; records: Uint8Array }) {
      const k = deviceKey(a.seed, a.keptLeaves, a.publicKey, a.derivation)
      try { return k.admin_enroll_call(BigInt(a.chain), a.owner, a.safe, a.slot, a.setting, a.root, a.height, BigInt(a.start), a.records) } finally { k.free() }
    },
    /** What the device key signs to enrol a tree: the digest the app records first. */
    adminEnrollDigest(a: { chain: number; owner: Uint8Array; safe: Uint8Array; slot: number; setting: number; root: Uint8Array; height: number; start: number }) {
      return w.admin_enroll_digest(BigInt(a.chain), a.owner, a.safe, a.slot, a.setting, a.root, a.height, BigInt(a.start))
    },
    /** What the device key signs for a Safe message: the digest the app records first. */
    adminMessageDigest(a: { chain: number; owner: Uint8Array; safe: Uint8Array; slot: number; setting: number; message: Uint8Array }) {
      return w.admin_message_digest(BigInt(a.chain), a.owner, a.safe, a.slot, a.setting, a.message)
    },
    adminSignTransaction(a: { derivation?: Derivation; seed: Uint8Array; chain: number; owner: Uint8Array; safe: Uint8Array; slot: number; setting: number; start: number; salt: Uint8Array; cache: Uint8Array; uses: Uint8Array; tx: Uint8Array }) {
      return w.admin_sign_transaction_versioned(a.seed, BigInt(a.chain), a.owner, a.safe, a.slot, a.setting, BigInt(a.start), a.salt, a.cache, a.uses, a.tx, derivation(a.derivation))
    },
    adminTreeSignatureUse(a: { data: Uint8Array; chain: number; owner: Uint8Array; safe: Uint8Array; slot: number; setting: number; start: number; height: number; root: Uint8Array }) {
      const r = w.admin_tree_signature_use(a.data, BigInt(a.chain), a.owner, a.safe, a.slot, a.setting, BigInt(a.start), a.height, a.root)
      if (!r) return null
      return { keyIndex: u64(r, 0), nonce: u64(r, 8), which: r[16], hash: r.slice(17, 49) }
    },
    adminSignMessage(a: { derivation?: Derivation; seed: Uint8Array; keptLeaves: Uint8Array; publicKey: Uint8Array; chain: number; owner: Uint8Array; safe: Uint8Array; slot: number; setting: number; message: Uint8Array; records: Uint8Array }) {
      const k = deviceKey(a.seed, a.keptLeaves, a.publicKey, a.derivation)
      try { return k.admin_sign_message(BigInt(a.chain), a.owner, a.safe, a.slot, a.setting, a.message, a.records) } finally { k.free() }
    },
    /** AdminOwner's code and the leanSphincs-f key verifier. */
    adminContracts() {
      const b = w.admin_contracts()
      return { code: b.slice(0, 20), verifierF: b.slice(20, 40) }
    },
    adminTreeStorageKey(a: { safe: Uint8Array; slot: number }) {
      return w.admin_tree_storage_key(a.safe, a.slot)
    },
    /** Storage words 0 and 1: the admin key and the operations applied; null where no owner is. */
    adminState(a: { word0: Uint8Array; word1: Uint8Array }) {
      const r = w.admin_state(a.word0, a.word1)
      return r ? { verifier: r.slice(0, 20), key: r.slice(20, 52), counter: new DataView(r.buffer, r.byteOffset + 52, 4).getUint32(0) } : null
    },
    /** A slot's words: its key and setting; null when empty. */
    adminSlotState(a: { word: Uint8Array; keyWord: Uint8Array }) {
      const r = w.admin_slot_state(a.word, a.keyWord)
      return r ? { verifier: r.slice(0, 20), key: r.slice(20, 52), setting: new DataView(r.buffer, r.byteOffset + 52, 4).getUint32(0) } : null
    },
    /** A tree's word; null when none was enrolled. */
    adminTreeWord(a: { word: Uint8Array }) {
      const r = w.admin_tree_word(a.word)
      if (!r) return null
      const v = new DataView(r.buffer, r.byteOffset)
      return { root: r.slice(0, 24), setting: v.getUint32(24), start: u64(r, 28), height: v.getUint32(36) }
    },
  }
}
