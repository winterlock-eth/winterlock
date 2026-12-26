//! WebAssembly bindings of `winterlock-core` for the signer app (`app/`). Thin wrappers: every
//! format, digest and rule is the core's. Bytes cross as `Uint8Array`; errors as `Error` with the
//! core's own words.
//!
//! Call `flat_tree_use` under the device lock. Persist the returned use and read it
//! back before `flat_sign_tree`. The latter replays the records, checks the typed
//! approval and signs only from a matching record. This cannot detect a rollback
//! of a complete log or a second signer with its own copy.
//!
//! Flat v1 uses [`flat_owner::FlatManagerKey`] for manager operations. Its 16-byte
//! seed and explicit derivation select the recorded leanSphincs-f identity.
//! Both tree construction and signing take an explicit
//! device derivation ID. The tree log stores typed approval digests,
//! including the row, stamp and leaf selector. Use `flat_tree_use` and
//! `flat_sign_tree` together for this protocol. The flat-only `flat_original_*`
//! calls derive leanSphincs (b10) from fresh device entropy on the EVM path.
//! The `flat_l160_*` calls do the same for a leanSPHINCS:160-v1 device key
//! (experimental: tested, not proved), with its own budget of signatures.
//!
//! Secrets: wrappers zero their own copies of seeds and roots when dropped. The core's leanSphincs key keeps
//! its own copy, which this crate can't reach; the app holds the member key only in a worker it
//! terminates afterwards, which discards the whole WebAssembly memory.

#![forbid(unsafe_code)]

mod flat_owner;

use wasm_bindgen::prelude::*;
use winterlock_core::derive::{self, erc8499};
use winterlock_core::derive::erc8499::Derivation;
use winterlock_core::keylog::{self, KeyLogStore, KeyUse, onetime};
use winterlock_core::leansphincs::Node;
use winterlock_core::safe::SafeTx;
use winterlock_core::stateless::{self, KeyType, Signer, budget};
use winterlock_core::{U256, keccak, leansphincs_f, phrase, safe, wots};

fn js(e: impl core::fmt::Display) -> JsError {
    JsError::new(&e.to_string())
}

fn arr<const N: usize>(b: &[u8], what: &str) -> Result<[u8; N], JsError> {
    b.try_into().map_err(|_| JsError::new(&format!("{what}: expected {N} bytes, got {}", b.len())))
}

fn wipe(b: &mut [u8]) {
    b.fill(0);
    core::hint::black_box(b);
}

/// The phrase root of a phrase's seed; the caller's copy of the seed is untouched.
fn phrase_root(phrase_seed: &[u8], derivation: Derivation) -> Result<erc8499::Root, JsError> {
    let mut s = arr::<32>(phrase_seed, "seed")?;
    let r = derivation.phrase_root(&s).map_err(js);
    wipe(&mut s);
    r
}

/// The random root of a device's 32 random bytes.
fn device_root(device_seed: &[u8], derivation: Derivation) -> Result<erc8499::Root, JsError> {
    let mut s = arr::<32>(device_seed, "seed")?;
    let r = derivation.device_root(&s).map_err(js);
    wipe(&mut s);
    r
}

/// The leanSphincs-f key seed of a root, wiping the root.
fn stateless_seed(mut root: erc8499::Root) -> Result<[u8; 32], JsError> {
    let k = erc8499::stateless_f_key_seed(&root);
    wipe(&mut root);
    k.map_err(js)
}

// --- phrase ---

/// The 24 words of a seed, separated by single spaces.
#[wasm_bindgen]
pub fn phrase_of_seed(seed: &[u8]) -> Result<String, JsError> {
    let mut s = arr::<32>(seed, "seed")?;
    let words = phrase::to_phrase(&s).join(" ");
    wipe(&mut s);
    Ok(words)
}

/// The seed a phrase encodes, as typed (forgiving: case, numbering, commas, four-letter
/// abbreviations). The error names the problem.
#[wasm_bindgen]
pub fn phrase_to_seed(text: &str) -> Result<Vec<u8>, JsError> {
    phrase::to_seed(text).map(|s| s.to_vec()).map_err(js)
}

/// The 12 words of a 16-byte seed (a manager key's phrase), separated by single spaces.
#[wasm_bindgen]
pub fn phrase_12_of_seed(seed: &[u8]) -> Result<String, JsError> {
    let mut s = arr::<16>(seed, "seed")?;
    let words = phrase::to_phrase_12(&s).join(" ");
    wipe(&mut s);
    Ok(words)
}

/// The 16-byte seed a 12-word phrase encodes, as typed (forgiving as phrase_to_seed is).
#[wasm_bindgen]
pub fn phrase_12_to_seed(text: &str) -> Result<Vec<u8>, JsError> {
    phrase::to_seed_12(text).map(|s| s.to_vec()).map_err(js)
}

/// The word of the list a typed token means, if one.
#[wasm_bindgen]
pub fn phrase_word(token: &str) -> Option<String> {
    phrase::word(token).map(|w| w.into())
}

/// Whether `answer` is word `position` (1 to 24) of `words` (space-separated), as typed.
#[wasm_bindgen]
pub fn phrase_matches(words: &str, position: usize, answer: &str) -> bool {
    if !(1..=phrase::WORDS).contains(&position) {
        return false;
    }
    let ws: Vec<&str> = words.split(' ').collect();
    phrase::matches(&ws, position, answer)
}

// --- keys ---

/// The gas account's private key for a phrase's seed (refused if zero or not below n).
#[wasm_bindgen]
pub fn gas_key(phrase_seed: &[u8]) -> Result<Vec<u8>, JsError> {
    gas_key_versioned(phrase_seed, Derivation::Direct.id())
}

/// The gas account key under the phrase's recorded path.
#[wasm_bindgen]
pub fn gas_key_versioned(phrase_seed: &[u8], id: &str) -> Result<Vec<u8>, JsError> {
    let mut root = phrase_root(phrase_seed, Derivation::from_id(id).map_err(js)?)?;
    let k = erc8499::gas_key(&root).map_err(js);
    wipe(&mut root);
    Ok(k?.to_vec())
}

/// Makes a leanSphincs-f device key a few kept nodes at a time, so a
/// worker can report progress between steps: 1,024 nodes of level 3, 8 leaves each.
#[wasm_bindgen]
pub struct KeyBuilder {
    seed: [u8; 32],
    plan: leansphincs_f::Plan,
    nodes: Vec<Node>,
    done: u32,
}

impl Drop for KeyBuilder {
    fn drop(&mut self) {
        wipe(&mut self.seed);
    }
}

#[wasm_bindgen]
impl KeyBuilder {
    fn with_seed(key_seed: [u8; 32]) -> Result<KeyBuilder, JsError> {
        let plan = leansphincs_f::plan(&key_seed, derive::STATELESS_F_B, leansphincs_f::DEFAULT_KEPT_LEVEL).map_err(js)?;
        Ok(KeyBuilder { seed: key_seed, plan, nodes: vec![[0u8; 16]; plan.count as usize], done: 0 })
    }

    /// The device key of a device's random seed.
    pub fn device(device_seed: &[u8]) -> Result<KeyBuilder, JsError> {
        Self::device_versioned(device_seed, Derivation::Direct.id())
    }

    /// Begin a device key under its recorded path.
    pub fn device_versioned(device_seed: &[u8], id: &str) -> Result<KeyBuilder, JsError> {
        let derivation = Derivation::from_id(id).map_err(js)?;
        KeyBuilder::with_seed(stateless_seed(device_root(device_seed, derivation)?)?)
    }

    /// The kept nodes to compute.
    pub fn total(&self) -> u32 {
        self.nodes.len() as u32
    }

    pub fn done(&self) -> u32 {
        self.done
    }

    /// Computes up to `n` more kept nodes; returns how many are done.
    pub fn step(&mut self, n: u32) -> u32 {
        let end = (self.done + n).min(self.total());
        let (a, b) = (self.done as usize, end as usize);
        let p = &self.plan;
        leansphincs_f::nodes(&p.p, &self.seed, p.level, p.first + self.done, &mut self.nodes[a..b]);
        self.done = end;
        end
    }

    /// The key, once every kept node is done.
    pub fn finish(mut self) -> Result<StatelessKey, JsError> {
        if self.done != self.total() {
            return Err(JsError::new("the key's kept nodes aren't all done"));
        }
        let nodes = core::mem::take(&mut self.nodes);
        let k = leansphincs_f::Key::from_nodes(&self.seed, derive::STATELESS_F_B, self.plan.level, nodes).map_err(js)?;
        Ok(StatelessKey { key: stateless::Key::LeanSphincsF(k) })
    }
}

/// A leanSphincs-f device key.
#[wasm_bindgen]
pub struct StatelessKey {
    key: stateless::Key,
}

#[wasm_bindgen]
impl StatelessKey {
    /// A device key from its seed and its cached kept nodes (public values), checked against the
    /// public key it must have.
    pub fn device_from_cache(device_seed: &[u8], kept: &[u8], public_key: &[u8]) -> Result<StatelessKey, JsError> {
        Self::device_from_cache_versioned(device_seed, kept, public_key, Derivation::Direct.id())
    }

    /// Reopen a device key under its recorded path, checking the cache against its public key.
    pub fn device_from_cache_versioned(device_seed: &[u8], kept: &[u8], public_key: &[u8], id: &str) -> Result<StatelessKey, JsError> {
        let derivation = Derivation::from_id(id).map_err(js)?;
        let mut key_seed = stateless_seed(device_root(device_seed, derivation)?)?;
        let count = 1usize << (derive::STATELESS_F_B - leansphincs_f::DEFAULT_KEPT_LEVEL);
        if kept.len() != 16 * count {
            wipe(&mut key_seed);
            return Err(JsError::new("the kept nodes have the wrong size"));
        }
        let nodes: Vec<Node> = kept.as_chunks::<16>().0.to_vec();
        let key = leansphincs_f::Key::from_nodes(&key_seed, derive::STATELESS_F_B, leansphincs_f::DEFAULT_KEPT_LEVEL, nodes);
        wipe(&mut key_seed);
        let key = key.map_err(js)?;
        if key.public_key()[..] != *public_key {
            return Err(JsError::new("the cached kept nodes give another public key"));
        }
        Ok(StatelessKey { key: stateless::Key::LeanSphincsF(key) })
    }

    /// Its ERC-8499 key type.
    pub fn key_type(&self) -> String {
        self.key.key_type().erc8499().into()
    }

    /// The stateless public key encoded as root ‖ P.
    pub fn public_key(&self) -> Vec<u8> {
        self.key.public_key().to_vec()
    }

    /// The kept nodes (16 KB of public values) to cache: the 1,024 nodes of level 3.
    pub fn kept_leaves(&self) -> Vec<u8> {
        match &self.key {
            stateless::Key::LeanSphincs(k) => k.kept_leaves_bytes(),
            stateless::Key::LeanSphincsF(k) => k.kept_nodes_bytes(),
        }
    }

}

// --- key trees ---

/// Makes a device's key tree for a Safe a few leaves at a time.
#[wasm_bindgen]
pub struct TreeBuilder {
    seed: wots::Seed,
    sk: [u8; 32],
    height: u32,
    leaves: Vec<wots::Value>,
    done: u32,
}

impl Drop for TreeBuilder {
    fn drop(&mut self) {
        wipe(&mut self.sk);
    }
}

#[wasm_bindgen]
impl TreeBuilder {
    pub fn total(&self) -> u32 {
        1 << self.height
    }

    pub fn done(&self) -> u32 {
        self.done
    }

    pub fn step(&mut self, n: u32) -> u32 {
        let end = (self.done + n).min(self.total());
        let (a, b) = (self.done as usize, end as usize);
        wots::leaves(&self.seed, &self.sk, self.done as u64, &wots::Prf::SIGNER, &mut self.leaves[a..b]);
        self.done = end;
        end
    }

    /// The tree's cache (public values: height, seed, leaves), once every leaf is done.
    pub fn finish(mut self) -> Result<Vec<u8>, JsError> {
        if self.done != self.total() {
            return Err(JsError::new("the tree's leaves aren't all done"));
        }
        let leaves = core::mem::take(&mut self.leaves);
        let t = wots::Tree::from_leaves(&self.seed, self.height, self.height, leaves, Vec::new()).map_err(js)?;
        Ok(t.to_bytes())
    }
}

/// The root (24 bytes) of a tree cache.
#[wasm_bindgen]
pub fn tree_root(cache: &[u8]) -> Result<Vec<u8>, JsError> {
    Ok(wots::Tree::from_bytes(cache).map_err(js)?.root.to_vec())
}

// --- Safe transactions ---

fn decode_tx(b: &[u8]) -> Result<SafeTx, JsError> {
    safe::decode_tx(b).map_err(js)
}

/// The SafeTx hash that owners sign, from the fields.
#[wasm_bindgen]
pub fn safe_tx_hash(chain: u64, safe_addr: &[u8], tx: &[u8]) -> Result<Vec<u8>, JsError> {
    Ok(decode_tx(tx)?.hash(chain, &arr(safe_addr, "safe")?).to_vec())
}

// --- the key log ---

/// The uses the app's durable log holds for one tree: key index (8 bytes, big-endian) ‖ hash (32)
/// each. Read-only: appending fails, so the core's rules can only find a use already recorded.
struct DurableUses<'a> {
    chain: u64,
    safe: [u8; 20],
    root: wots::Value,
    uses: &'a [u8],
}

const USE_BYTES: usize = 40;

impl KeyLogStore for DurableUses<'_> {
    type Error = &'static str;

    fn find_use(&self, chain: u64, safe_addr: &[u8; 20], root: &wots::Value, key_index: u64) -> Result<Option<[u8; 32]>, Self::Error> {
        if chain != self.chain || *safe_addr != self.safe || *root != self.root {
            return Ok(None);
        }
        let (records, rest) = self.uses.as_chunks::<USE_BYTES>();
        if !rest.is_empty() {
            return Err("the key log's uses are malformed");
        }
        Ok(records
            .iter()
            .find(|u| u64::from_be_bytes(u[..8].try_into().unwrap()) == key_index)
            .map(|u| u[8..].try_into().unwrap()))
    }

    fn append_use(&mut self, _: &KeyUse) -> Result<(), Self::Error> {
        Err("this use isn't in the durable key log: record it first")
    }
}

/// A tree's state in the one-time machine: every use the durable log holds for it, read in
/// through `onetime::read`. A use the machine refuses (a key recorded twice, or outside the tree)
/// means a log the app didn't write as the rules name: an error, and nothing signs.
fn tree_state(start: u64, height: u32, uses: &[u8]) -> Result<onetime::Tree, JsError> {
    let nonces = keylog::capacity(height).map_err(js)?;
    let mut t = onetime::Tree::new(start, nonces).ok_or_else(|| JsError::new("a tree of 1 to 40 levels from a nonce below 2^32"))?;
    let (records, rest) = uses.as_chunks::<USE_BYTES>();
    if !rest.is_empty() {
        return Err(JsError::new("the key log's uses are malformed"));
    }
    for u in records {
        let rec = onetime::Use { index: u64::from_be_bytes(u[..8].try_into().unwrap()), digest: u[8..].try_into().unwrap() };
        if let Err(e) = onetime::read(&mut t, &rec) {
            let what = match e {
                onetime::Damage::Outside => "a key outside the tree",
                onetime::Damage::KeyTwice => "a key recorded twice",
            };
            return Err(JsError::new(&format!("the key log is damaged ({what}: key {}): nothing is signed from it", rec.index)));
        }
    }
    Ok(t)
}

fn nonce_u64(n: &U256) -> Result<u64, JsError> {
    n.to_u64().ok_or_else(|| JsError::new("the nonce is too large for a key tree"))
}

// --- a device key's stateless signatures and their budget ---
//
// The same contract as the key log's: the app keeps a durable record of the digest of every
// stateless signature of its device key, in order (32 bytes each), and under the device's Web
// Lock: (1) [`stateless_step`] reads the records into the budget machine (`stateless::budget`:
// `read` each, `decide`; formal/device proves things about it) and says whether to record the
// digest first; (2) the app records it, durably; (3) the signing call gets the records read back
// and signs only if `decide` says sign.

/// The budget machine over a device key's records. More records than the budget means a record
/// the app didn't write as the rules name: an error, and nothing signs.
fn budget_state(records: &[u8]) -> Result<budget::Budget, JsError> {
    let (digests, rest) = records.as_chunks::<32>();
    if !rest.is_empty() {
        return Err(JsError::new("the record of this key's signatures is malformed"));
    }
    let mut b = budget::Budget::new(stateless::DEVICE_KEY_BUDGET);
    for d in digests {
        if budget::read(&mut b, d).is_err() {
            return Err(JsError::new(&format!(
                "the record of this key's signatures is damaged: it holds more than the key's {} signatures. Nothing is signed",
                stateless::DEVICE_KEY_BUDGET
            )));
        }
    }
    Ok(b)
}

fn spent() -> JsError {
    JsError::new(&format!(
        "This browser's device key has given the {} signatures it is rated for. Register a fresh device key before signing again",
        stateless::DEVICE_KEY_BUDGET
    ))
}

/// Signs only if the budget machine, over the records read back, says sign `digest`.
fn budget_signs(records: &[u8], digest: &[u8; 32]) -> Result<(), JsError> {
    match budget::decide(&budget_state(records)?, digest) {
        budget::Decision::Sign => Ok(()),
        budget::Decision::Write(_) => Err(JsError::new("this signature isn't in the durable record of the key's signatures: record it first")),
        budget::Decision::Spent => Err(spent()),
    }
}

/// Step 1 for a stateless signature of `digest` by the device key, over the durable `records` of
/// its signatures. Return 1 to record, 2 to sign or 0 when the budget is spent.
/// Damaged records are an error.
#[wasm_bindgen]
pub fn stateless_step(records: &[u8], digest: &[u8]) -> Result<u8, JsError> {
    Ok(match budget::decide(&budget_state(records)?, &arr::<32>(digest, "digest")?) {
        budget::Decision::Write(_) => 1,
        budget::Decision::Sign => 2,
        budget::Decision::Spent => 0,
    })
}

// --- checks ---

/// Whether `signature` is a stateless signature of `message` (32 bytes) by `public_key` (root ‖ P),
/// as the stateless verifier of its key type checks it: the signature's length names the key type.
#[wasm_bindgen]
pub fn stateless_verify(public_key: &[u8], message: &[u8], signature: &[u8]) -> Result<bool, JsError> {
    let (pk, m) = (arr(public_key, "public key")?, arr(message, "message")?);
    Ok(KeyType::of_sig_len(signature.len()).is_some_and(|kt| kt.verify(&pk, &m, signature)))
}

/// keccak256, for checks.
#[wasm_bindgen]
pub fn keccak256(data: &[u8]) -> Vec<u8> {
    keccak::keccak256(data).to_vec()
}

/// The Keccak-f backend this build uses.
#[wasm_bindgen]
pub fn keccak_backend() -> String {
    keccak::backend().name().into()
}
