//! Offline helpers for phrase, PIN and key derivation. No diagnostic command calls these.
//! The caller supplies the derivation path. No address or credential policy is inferred.
use crate::{Platform, platform::Secret};
use alloc::{vec, vec::Vec};
use winterlock_core::abi::label_hash;
pub use winterlock_core::derive::erc8499::Derivation;
use winterlock_core::derive::{self, erc8499};
use winterlock_core::{Error, leansphincs_f, phrase};

/// A root: 64 bytes.
pub type Root = erc8499::Root;

pub const SEED_LABEL: &[u8] = b"winterlock.board.seed.v1";
pub const PIN_LABEL: &[u8] = b"winterlock.board.pin.v1";
/// The stateless key's kept-subtree height, and the level of its nodes the board keeps.
pub const KEY_B: u32 = derive::STATELESS_F_B;
pub const KEY_LEVEL: u32 = leansphincs_f::DEFAULT_KEPT_LEVEL;
/// The stateless key's kept nodes: 1,024, 16 bytes each.
pub const KEY_NODES: usize = 1 << (KEY_B - KEY_LEVEL);

/// The seed of a new board: the board's randomness hashed with the app's, so neither side alone
/// sets it.
pub fn mix_seed(board: &[u8; 32], app: &[u8; 32]) -> [u8; 32] {
    label_hash(SEED_LABEL, &[*board, *app])
}

/// Entropy for a 12-word phrase: the first 16 bytes of the 32 it was made or kept as.
pub fn seed_12(seed: &[u8; 32]) -> [u8; 16] {
    seed[..16].try_into().unwrap()
}

/// A 16-byte seed's 12 words, as indices into the BIP-39 English list.
pub fn phrase_indices_12(seed: &[u8; 16]) -> [u16; phrase::WORDS_12] {
    let words = phrase::to_phrase_12(seed);
    core::array::from_fn(|i| phrase::index_of(words[i]).expect("a word of the list"))
}

/// The seed 12 words encode, if their checksum matches.
pub fn seed_of_indices_12(ix: &[u16; phrase::WORDS_12]) -> Result<[u8; 16], phrase::PhraseError> {
    let list = phrase::wordlist();
    if let Some(position) = ix.iter().position(|&i| i as usize >= list.len()) {
        return Err(phrase::PhraseError::UnknownWord {
            position: position + 1,
            token: alloc::format!("{}", ix[position]),
        });
    }
    let words: [&str; phrase::WORDS_12] = core::array::from_fn(|i| list[ix[i] as usize]);
    phrase::from_words_12(&words)
}

/// The input to the stateless key derivation, after the path selected for this seed.
pub fn phrase_root(seed: &[u8; 16], path: Derivation) -> Result<Root, Error> {
    path.phrase_root_12(seed)
}

/// The plan and seed for calculating the kept nodes of the stateless key.
pub fn key_plan(root: &Root) -> (leansphincs_f::Plan, [u8; 32]) {
    let ks =
        erc8499::stateless_f_key_seed(root).expect("the key type and its length are constants");
    (
        leansphincs_f::plan(&ks, KEY_B, KEY_LEVEL).expect("b = 13, level 3"),
        ks,
    )
}

/// The stateless key from its kept nodes (made at setup, or read from flash).
pub fn key_from_nodes(
    root: &Root,
    nodes: alloc::vec::Vec<leansphincs_f::Node>,
) -> Result<leansphincs_f::Key, Error> {
    let ks = Secret(erc8499::stateless_f_key_seed(root)?);
    leansphincs_f::Key::from_nodes(&ks.0, KEY_B, KEY_LEVEL, nodes)
}

/// The PIN's check value: keccak256(abi.encode("winterlock.board.pin.v1", salt, pin)), the PIN
/// as a word of its digit count and its digits (1 to 8 of them, each 0 to 9).
pub fn pin_check(salt: &[u8; 32], digits: &[u8]) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[0] = digits.len() as u8;
    w[1..1 + digits.len()].copy_from_slice(digits);
    let digest = label_hash(PIN_LABEL, &[*salt, w]);
    w.fill(0);
    core::hint::black_box(&mut w);
    digest
}

/// Generate the kept nodes in rounds, splitting each round across both cores.
pub fn key_nodes(platform: &mut impl Platform, root: &Root) -> Vec<leansphincs_f::Node> {
    const KEY_ROUNDS: usize = 16;
    let (plan, ks) = key_plan(root);
    let ks = Secret(ks);
    let n = plan.count as usize;
    let mut nodes = vec![[0u8; 16]; n];
    let per = n / KEY_ROUNDS;
    for r in 0..KEY_ROUNDS {
        let first = plan.first + (r * per) as u32;
        let (a, b) = nodes[r * per..(r + 1) * per].split_at_mut(per / 2);
        let (p, level) = (plan.p, plan.level);
        platform.both(
            &mut || leansphincs_f::nodes(&p, &ks.0, level, first, a),
            &mut || leansphincs_f::nodes(&p, &ks.0, level, first + (per / 2) as u32, b),
        );
    }
    nodes
}

const GRIND_CHUNK: u64 = 2048;

/// A stateless signature by `key`, spread over both cores: the randomizer search in rounds (the
/// least hit wins, as on one core), then the FORS trees in two halves. Verified before it is
/// returned.
pub fn sign_spread(
    platform: &mut impl Platform,
    key: &leansphincs_f::Key,
    m: &[u8; 32],
) -> Result<Vec<u8>, &'static str> {
    let mut round = 0u64;
    let i = loop {
        let (mut a, mut b) = (None, None);
        let (lo, hi) = (2 * round * GRIND_CHUNK, (2 * round + 1) * GRIND_CHUNK);
        platform.both(&mut || a = key.grind_range(m, lo, GRIND_CHUNK), &mut || {
            b = key.grind_range(m, hi, GRIND_CHUNK)
        });
        if let Some(i) = a.or(b) {
            break i;
        }
        round += 1;
    };
    let (mut fa, mut fb) = (Ok(Vec::new()), Ok(Vec::new()));
    let half = leansphincs_f::K / 2;
    platform.both(&mut || fa = key.fors_part(m, i, 0..half), &mut || {
        fb = key.fors_part(m, i, half..leansphincs_f::K)
    });
    let mut fors = fa.map_err(|_| "FORS")?;
    fors.extend(fb.map_err(|_| "FORS")?);
    let sig = key.finish(m, i, &fors).map_err(|_| "finish")?;
    if !leansphincs_f::verify(&key.public_key(), m, &sig) {
        return Err("the stateless signature failed its own verification");
    }
    Ok(sig)
}
