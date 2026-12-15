// Test-only adapter for the historical Safe and key fixtures. These methods
// are deliberately absent from the browser worker's dispatch tables.
import { type Op, build, u64 } from '../src/core/ops'
import { derivation, type Derivation, DIRECT, EVM } from '../src/lib/derivation'
import type * as Wasm from '../src/wasm/core.js'

function zero(b: Uint8Array | undefined) {
  b?.fill(0)
}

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
    adminOwnerAddress(a: { verifier: Uint8Array; key: Uint8Array }) {
      return w.admin_owner_address(a.verifier, a.key)
    },
    adminCreateData(a: { verifier: Uint8Array; key: Uint8Array }) {
      return w.admin_create_owner_data(a.verifier, a.key)
    },
    adminCheckCode(a: { owner: Uint8Array; slot: number; key: Uint8Array }) {
      return w.admin_check_code(a.owner, a.slot, a.key)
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

/** A member session: the phrase's seed and the member key live only here, in a worker the app
 * terminates after use. The seed never leaves; the words leave once, to be shown. */
export function memberOps(w: typeof Wasm): Record<string, Op> {
  let seed: Uint8Array | undefined
  let words: string | undefined
  // an admin key of 12 words (16-byte seed), for the admin key kept in this browser
  let admin: Wasm.AdminKey | undefined
  let path: Derivation = DIRECT
  const adminKey = () => {
    if (!seed || seed.length !== 16) throw new Error('no 12-word phrase in this session')
    admin ??= w.AdminKey.from_seed_versioned(seed, path)
    return admin
  }

  function clear() {
    zero(seed)
    seed = undefined
    words = undefined
    admin?.free()
    admin = undefined
  }

  return {
    checkWord(a: { position: number; answer: string }) {
      if (!words) throw new Error('no phrase in this session')
      return w.phrase_matches(words, a.position, a.answer)
    },
    // --- the admin key in this browser: 12 words, AdminOwner's admin key ---

    newAdminPhrase(a: { derivation?: Derivation }) {
      clear()
      path = derivation(a.derivation)
      seed = crypto.getRandomValues(new Uint8Array(16))
      words = w.phrase_12_of_seed(seed)
      return words.split(' ')
    },
    fromAdminPhrase(a: { text: string; derivation?: Derivation }) {
      clear()
      path = derivation(a.derivation)
      seed = w.phrase_12_to_seed(a.text)
      words = undefined
      return true
    },
    fromAdminSeed(a: { seed: Uint8Array; derivation?: Derivation }) {
      clear()
      path = derivation(a.derivation)
      if (a.seed.length !== 16) throw new Error('an admin seed is 16 bytes')
      seed = a.seed.slice()
      words = undefined
      return true
    },
    /** The setup payload (CBOR): the admin key and the owner, as the phone's and the board's. */
    adminInfo() {
      return adminKey().info()
    },
    // Recovery only. Keep the entropy here while comparing both public identities.
    adminCandidates() {
      if (!seed || seed.length !== 16) throw new Error('no 12-word phrase in this session')
      const other = path === DIRECT ? EVM : DIRECT
      const alternate = w.AdminKey.from_seed_versioned(seed, other)
      try {
        return [{ derivation: path, info: adminKey().info() }, { derivation: other, info: alternate.info() }]
      } finally {
        alternate.free()
      }
    },
    /** An admin request (CBOR) signed: the answer (CBOR), as the phone's and the board's. */
    adminSign(a: { request: Uint8Array }) {
      return adminKey().sign(a.request)
    },
    /** The 16-byte seed, to keep in this browser: only for the admin key that lives here. */
    adminSeed() {
      adminKey()
      return seed!.slice()
    },
    forget() {
      clear()
      return true
    },
  }
}
