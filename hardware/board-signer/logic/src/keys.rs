//! Everything the board computes from a secret: its payment keys, their signatures and the PIN's
//! check value.
//!
//! ```text
//!   entropy      keccak256(abi.encode("winterlock.board.payment-key.v1", board random, app random))
//!   key          the core's rule for a key that a device makes itself
//!                (slip28::leansphincs160_device_seed): the entropy is a 24-word phrase of the
//!                key's own, and the key is that phrase's leanSPHINCS:160-v1 default key
//!   kept nodes   512 nodes of level 1 of its top tree, 20 bytes each. They are public values
//!   check code   eight BIP-39 words from keccak256("winterlock.key-check.v1" ‖ key material)
//! ```
//!
//! leanSPHINCS:160-v1 is experimental: tested against upstream's reference signer, not proved.
//! Signing goes through [`sign`] only, which asks the key's budget machine first.

use alloc::vec;

use alloc::vec::Vec;
use winterlock_core::abi::label_hash;
use winterlock_core::keccak::keccak256_parts;
use winterlock_core::leansphincs160::{self, DEFAULT_KEPT_LEVEL, Key, Node, PK_BYTES, Profile};
use winterlock_core::leansphincs160_budget::{self, Step};
use winterlock_core::stateless::budget::{Budget, Digest};
use winterlock_core::{Error, phrase, slip28};

use crate::Platform;
use crate::platform::Secret;

pub const ENTROPY_LABEL: &[u8] = b"winterlock.board.payment-key.v1";
pub const PIN_LABEL: &[u8] = b"winterlock.board.pin.v1";
const CHECK_LABEL: &[u8] = b"winterlock.key-check.v1";

/// The kept nodes of a key of the standard profile: 512.
pub const NODES: usize = 1 << (Profile::Standard.b() - DEFAULT_KEPT_LEVEL);
/// The rounds in which a key's nodes are made, each split between the cores.
pub const ROUNDS: usize = 16;
/// The words of a key's check code.
pub const CHECK_WORDS: usize = 8;

/// A new key's entropy: the board's randomness hashed with the app's, so neither side alone sets it.
pub fn mix_entropy(board: &Secret, app: &[u8; 32]) -> Secret {
    Secret(label_hash(ENTROPY_LABEL, &[board.0, *app]))
}

fn seed(entropy: &Secret) -> Result<Secret, Error> {
    Ok(Secret(slip28::leansphincs160_device_seed(&entropy.0)?))
}

/// Makes the key of `entropy`: its kept nodes in rounds, each split between the cores, with
/// `progress` called after each one.
pub fn make<P: Platform>(
    platform: &mut P,
    entropy: &Secret,
    mut progress: impl FnMut(&mut P, usize),
) -> Result<Key, Error> {
    let seed = seed(entropy)?;
    let plan = leansphincs160::plan(&seed.0, Profile::Standard, DEFAULT_KEPT_LEVEL)?;
    let mut nodes = vec![[0u8; 20]; NODES];
    for (round, part) in nodes.chunks_mut(NODES / ROUNDS).enumerate() {
        let first = (round * part.len()) as u32;
        let half = part.len() / 2;
        let (here, there) = part.split_at_mut(half);
        platform.both(
            &mut || leansphincs160::nodes(&plan.p, &seed.0, plan.level, first, here),
            &mut || leansphincs160::nodes(&plan.p, &seed.0, plan.level, first + half as u32, there),
        );
        progress(platform, round + 1);
    }
    Key::from_nodes(&seed.0, Profile::Standard, DEFAULT_KEPT_LEVEL, nodes)
}

/// The key from what the board stores. `None` if the entropy and the nodes don't give its public
/// key: every kept node is part of the public key's root.
pub fn open(entropy: &Secret, nodes: Vec<Node>, public_key: &[u8; PK_BYTES]) -> Option<Key> {
    let seed = seed(entropy).ok()?;
    let key = Key::from_nodes(&seed.0, Profile::Standard, DEFAULT_KEPT_LEVEL, nodes).ok()?;
    (key.public_key() == *public_key).then_some(key)
}

/// The one place where the board signs: the core's signer behind the budget machine, on both
/// cores. It gives a signature only for the digest recorded last, and checks it before it returns
/// it. An error, and no signature, if a core did not do its half.
pub fn sign<P: Platform>(
    platform: &mut P,
    key: &Key,
    budget: &Budget,
    digest: &Digest,
) -> Result<Step, Error> {
    leansphincs160_budget::sign_spread(key, budget, digest, &mut |here, there| {
        platform.both(here, there)
    })
}

/// A key's check code: eight words, 88 bits, for comparing the key on the board's screen with the
/// key that the wallet is about to allow. It is made from the 32 bytes that a member stores for the
/// key (the grant's `material`), so whoever sees only those can show it too.
pub fn check_code(public_key: &[u8; PK_BYTES]) -> [&'static str; CHECK_WORDS] {
    let h = keccak256_parts(&[CHECK_LABEL, &leansphincs160::key_material(public_key)]);
    let list = phrase::wordlist();
    core::array::from_fn(|i| {
        // 11 bits from bit 11 * i on, most significant first
        let at = 11 * i;
        let three = u32::from_be_bytes([0, h[at / 8], h[at / 8 + 1], h[at / 8 + 2]]);
        list[(three >> (13 - at % 8)) as usize & 0x7FF]
    })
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
