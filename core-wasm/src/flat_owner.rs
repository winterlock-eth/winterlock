//! Flat v1 calls use the same durable per-key budget as device signatures.
//! The caller supplies an authenticated context and verified intent. No call
//! here signs an arbitrary 32-byte value.
use super::{Derivation, DurableUses, StatelessKey, TreeBuilder, arr, budget_signs, decode_tx, device_root, js, nonce_u64, tree_state, wipe};
use wasm_bindgen::prelude::*;
use winterlock_core::flat_owner::{self, Address, Context, Vote};
use winterlock_core::stateless::Signer;
use winterlock_core::{derive::erc8499, keylog, leansphincs, leansphincs_f, phrase, wots};

/// Context is abi.encode(chain, owner, planHash, signerRow, signerStamp).
/// Body is the static ABI tuple in SOLIDITY.md. Op 0..5 never accepts a vote.
#[wasm_bindgen]
pub fn flat_operation_digest(ctx: &[u8], op: u32, body: &[u8]) -> Result<Vec<u8>, JsError> {
    let c = Context::decode(ctx).map_err(js)?;
    Ok(c.operation_digest(op.try_into().map_err(js)?, body).map_err(js)?.to_vec())
}

fn sign_operation(key: &impl Signer, ctx: &[u8], op: u32, body: &[u8], records: &[u8]) -> Result<Vec<u8>, JsError> {
    let c = Context::decode(ctx).map_err(js)?;
    let op = op.try_into().map_err(js)?;
    budget_signs(records, &c.operation_digest(op, body).map_err(js)?)?;
    c.sign_operation(key, op, body).map_err(js)
}

fn with_vote<T>(
    ctx: &[u8],
    safe: &[u8],
    message: bool,
    payload: &[u8],
    f: impl FnOnce(Context, Address, Vote<'_>) -> Result<T, JsError>,
) -> Result<T, JsError> {
    let c = Context::decode(ctx).map_err(js)?;
    let a = arr(safe, "safe")?;
    if message {
        f(c, a, Vote::Message(payload))
    } else {
        f(c, a, Vote::Transaction(&decode_tx(payload)?))
    }
}

/// Message payload is the raw SafeMessage contents. A transaction uses
/// the same field encoding as safe_tx_hash.
#[wasm_bindgen]
pub fn flat_vote_digest(ctx: &[u8], safe: &[u8], message: bool, payload: &[u8]) -> Result<Vec<u8>, JsError> {
    with_vote(ctx, safe, message, payload, |c, a, vote| {
        Ok(c.vote_digest(&a, &vote, 0).map_err(js)?.to_vec())
    })
}

/// Short-lived leanSphincs-f signer for flat operations. This binding
/// returns only public material and checked operation signatures.
#[wasm_bindgen]
pub struct FlatManagerKey {
    key: leansphincs_f::Key,
}

/// A manager seed: the BIP-39 entropy of 12 or 24 recovery words. Its length selects the path.
enum ManagerSeed {
    Words12([u8; 16]),
    Words24([u8; 32]),
}

impl ManagerSeed {
    fn read(seed: &[u8]) -> Result<ManagerSeed, JsError> {
        match seed.len() {
            16 => Ok(ManagerSeed::Words12(arr(seed, "manager seed")?)),
            32 => Ok(ManagerSeed::Words24(arr(seed, "manager seed")?)),
            n => Err(JsError::new(&format!("manager seed: expected 16 or 32 bytes, got {n}"))),
        }
    }

    fn wipe(&mut self) {
        match self {
            ManagerSeed::Words12(s) => wipe(s),
            ManagerSeed::Words24(s) => wipe(s),
        }
    }
}

/// The recovery words of a manager seed, separated by single spaces: 12 for 16 bytes, 24 for 32.
#[wasm_bindgen]
pub fn flat_manager_words(seed: &[u8]) -> Result<String, JsError> {
    let mut seed = ManagerSeed::read(seed)?;
    let words = match &seed {
        ManagerSeed::Words12(s) => phrase::to_phrase_12(s).join(" "),
        ManagerSeed::Words24(s) => phrase::to_phrase(s).join(" "),
    };
    seed.wipe();
    Ok(words)
}

/// The manager seed 12 or 24 recovery words encode, as typed (forgiving as phrase_to_seed is, and
/// no hex form). A refusal is a code that never repeats a word: `count:<words>`, `word:<position>`
/// or `checksum`.
#[wasm_bindgen]
pub fn flat_manager_seed(text: &str) -> Result<Vec<u8>, JsError> {
    let seed = match phrase::parse(text) {
        Ok(words) => phrase::from_words(&words).map(|s| s.to_vec()),
        Err(phrase::PhraseError::WordCount(phrase::WORDS_12)) => {
            phrase::parse_12(text).and_then(|words| phrase::from_words_12(&words)).map(|s| s.to_vec())
        }
        Err(e) => Err(e),
    };
    seed.map_err(|e| {
        JsError::new(&match e {
            phrase::PhraseError::WordCount(got) | phrase::PhraseError::WordCountOf { got, .. } => format!("count:{got}"),
            phrase::PhraseError::UnknownWord { position, .. } => format!("word:{position}"),
            phrase::PhraseError::Checksum => "checksum".into(),
        })
    })
}

#[wasm_bindgen]
impl FlatManagerKey {
    pub fn from_seed_versioned(seed: &[u8], id: &str) -> Result<FlatManagerKey, JsError> {
        let derivation = Derivation::from_id(id).map_err(js)?;
        let mut entropy = ManagerSeed::read(seed)?;
        let key = match &entropy {
            ManagerSeed::Words12(s) => derivation.phrase_key_12(s),
            ManagerSeed::Words24(s) => derivation.phrase_key(s),
        }
        .map_err(js);
        entropy.wipe();
        Ok(FlatManagerKey { key: key? })
    }

    pub fn public_key(&self) -> Vec<u8> {
        self.key.public_key().to_vec()
    }

    pub fn flat_sign_operation(&self, ctx: &[u8], op: u32, body: &[u8], records: &[u8]) -> Result<Vec<u8>, JsError> {
        sign_operation(&self.key, ctx, op, body, records)
    }
}

#[wasm_bindgen]
impl StatelessKey {
    pub fn flat_sign_operation(&self, ctx: &[u8], op: u32, body: &[u8], records: &[u8]) -> Result<Vec<u8>, JsError> {
        sign_operation(&self.key, ctx, op, body, records)
    }

    /// Safe contract signature envelope, excluding the Safe's outer offsets.
    pub fn flat_sign_vote(&self, ctx: &[u8], safe: &[u8], message: bool, payload: &[u8], records: &[u8]) -> Result<Vec<u8>, JsError> {
        sign_vote(&self.key, ctx, safe, message, payload, records)
    }
}

fn sign_vote(key: &impl Signer, ctx: &[u8], safe: &[u8], message: bool, payload: &[u8], records: &[u8]) -> Result<Vec<u8>, JsError> {
    with_vote(ctx, safe, message, payload, |c, a, vote| {
        budget_signs(records, &c.vote_digest(&a, &vote, 0).map_err(js)?)?;
        c.sign_vote(key, &a, &vote).map_err(js)
    })
}

/// The flat-only original leanSphincs (b10) signer. Use fresh device entropy.
/// Reopen it from the supplied seed for each call and check the enrolled key.
fn original_key(seed: &[u8], expected: Option<&[u8]>) -> Result<leansphincs::Key, JsError> {
    let mut root = device_root(seed, Derivation::Evm)?;
    let result = erc8499::stateless_key(&root);
    wipe(&mut root);
    let key = result.map_err(js)?;
    if expected.is_some_and(|pk| pk != key.public_key()) {
        return Err(JsError::new("flat owner: seed gives a different public key"));
    }
    Ok(key)
}

#[wasm_bindgen]
pub fn flat_original_key(seed: &[u8]) -> Result<Vec<u8>, JsError> {
    Ok(original_key(seed, None)?.public_key().to_vec())
}

#[wasm_bindgen]
pub fn flat_original_operation(seed: &[u8], public_key: &[u8], ctx: &[u8], op: u32, body: &[u8], records: &[u8]) -> Result<Vec<u8>, JsError> {
    sign_operation(&original_key(seed, Some(public_key))?, ctx, op, body, records)
}

#[wasm_bindgen]
pub fn flat_original_vote(
    seed: &[u8], public_key: &[u8], ctx: &[u8], safe: &[u8], message: bool, payload: &[u8], records: &[u8],
) -> Result<Vec<u8>, JsError> {
    sign_vote(&original_key(seed, Some(public_key))?, ctx, safe, message, payload, records)
}

fn tree_cache(cache: &[u8]) -> Result<wots::Tree, JsError> {
    let tree = wots::Tree::from_bytes(cache).map_err(js)?;
    if tree.height == 0 || tree.height != tree.k {
        return Err(JsError::new("flat owner: expected a full D6 tree"));
    }
    Ok(tree)
}

fn seeds(
    (device_seed, id): (&[u8], &str),
    issuer: &Context,
    row: u128,
    account: &Address,
    start: u64,
    salt: &[u8],
    height: u32,
) -> Result<(wots::Seed, [u8; 32]), JsError> {
    let salt = arr(salt, "tree salt")?;
    let mut root = device_root(device_seed, Derivation::from_id(id).map_err(js)?)?;
    let result = flat_owner::tree_seeds(&root, issuer, row, account, start, height, &salt);
    wipe(&mut root);
    result.map_err(js)
}

#[wasm_bindgen]
impl TreeBuilder {
    /// Supply fresh private random salt for each enrollment. Keep the
    /// issuing context and salt for signing. target_row is 16-byte big endian.
    #[allow(clippy::too_many_arguments)]
    pub fn flat(
        device_seed: &[u8],
        issuer_ctx: &[u8],
        target_row: &[u8],
        safe: &[u8],
        start: u64,
        salt: &[u8],
        height: u32,
        id: &str,
    ) -> Result<TreeBuilder, JsError> {
        let issuer = Context::decode(issuer_ctx).map_err(js)?;
        let row = u128::from_be_bytes(arr(target_row, "row")?);
        let (seed, sk) = seeds((device_seed, id), &issuer, row, &arr(safe, "safe")?, start, salt, height)?;
        Ok(TreeBuilder {
            seed,
            sk,
            height,
            leaves: vec![[0u8; wots::N]; 1 << height],
            done: 0,
        })
    }
}

/// D6Profile key to enroll with transaction-only rights for this Safe.
#[wasm_bindgen]
pub fn flat_tree_material(cache: &[u8]) -> Result<Vec<u8>, JsError> {
    Ok(flat_owner::tree_material(&tree_cache(cache)?).to_vec())
}

/// Returns already-recorded (1 byte) || index (8 big-endian) || typed
/// digest (32). Append the last 40 bytes to this tree's durable log if new.
/// Keep the entire check, append, readback and sign under the same lock.
#[wasm_bindgen]
pub fn flat_tree_use(ctx: &[u8], safe: &[u8], start: u64, cache: &[u8], tx: &[u8], uses: &[u8]) -> Result<Vec<u8>, JsError> {
    let c = Context::decode(ctx).map_err(js)?;
    let tree = tree_cache(cache)?;
    let state = tree_state(start, tree.height, uses)?;
    let (u, already) = c.tree_use(&arr(safe, "safe")?, &decode_tx(tx)?, &state).map_err(js)?;
    let mut out = vec![already as u8];
    out.extend_from_slice(&u.index.to_be_bytes());
    out.extend_from_slice(&u.digest);
    Ok(out)
}

/// Read back the tree's durable typed-digest records before this call.
#[wasm_bindgen]
#[allow(clippy::too_many_arguments)]
pub fn flat_sign_tree(
    device_seed: &[u8],
    issuer_ctx: &[u8],
    ctx: &[u8],
    safe: &[u8],
    start: u64,
    salt: &[u8],
    cache: &[u8],
    tx: &[u8],
    uses: &[u8],
    id: &str,
) -> Result<Vec<u8>, JsError> {
    let issuer = Context::decode(issuer_ctx).map_err(js)?;
    let c = Context::decode(ctx).map_err(js)?;
    if issuer.domain() != c.domain() {
        return Err(JsError::new("flat owner: tree issuer and signature domains differ"));
    }
    let safe = arr(safe, "safe")?;
    let tx = decode_tx(tx)?;
    let tree = tree_cache(cache)?;
    let state = tree_state(start, tree.height, uses)?;
    let (u, already) = c.tree_use(&safe, &tx, &state).map_err(js)?;
    if !already {
        return Err(JsError::new("flat owner: record this typed approval before signing"));
    }
    let mut store = DurableUses {
        chain: c.chain,
        safe,
        root: tree.root,
        uses,
    };
    let reference = keylog::TreeRef {
        chain: c.chain,
        safe,
        root: tree.root,
        start,
        height: tree.height,
    };
    let rec = keylog::record_sign(&mut store, &reference, nonce_u64(&tx.nonce)?, (u.index % 2) as u8, &u.digest).map_err(js)?;
    let (seed, mut sk) = seeds((device_seed, id), &issuer, c.row, &safe, start, salt, tree.height)?;
    let result = if seed == tree.seed {
        c.sign_tree(&safe, &tx, &tree, &sk, &rec).map_err(js)
    } else {
        Err(JsError::new("flat owner: tree instance differs from the cache"))
    };
    wipe(&mut sk);
    result
}
