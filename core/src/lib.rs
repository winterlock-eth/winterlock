//! Winterlock's signer core: the cryptography and key rules of the Python signer
//! (`signer/winterlock_signer`), ported to `no_std` Rust with `alloc` for the browser
//! (WebAssembly), an ESP32 board and native tests. Python stays the reference: the tests read
//! vectors that `signer/tools/core_vectors.py` writes and must match them byte for byte.
//!
//! Nothing here is random, reads a clock or talks to the outside: every random input (seeds, tree
//! salts, phrase entropy) is a parameter, and storage is the platform's ([`keylog::KeyLogStore`]).
//!
//! - [`keccak`]: keccak256, with a choice of Keccak-f backend
//! - [`phrase`]: 12 or 24 BIP-39 words for 16 or 32 bytes of entropy
//! - [`leansphincs`]: the stateless key (leanSphincs-keccak, pruned at kept-subtree height b)
//! - [`leansphincs_f`]: a second stateless key type (leanSphincs-f-keccak: smaller signatures and
//!   less signing work), checked against its upstream Rust signer instead of the Python signer
//! - [`leansphincs160`]: experimental, a signer for Ethereum's leanSPHINCS:160-v1 key type
//!   (20-byte hash values), tested against upstream's Python reference signer, not proved; upstream
//!   is under audit and may change
//! - [`leansphincs160_budget`]: experimental, that key's signatures counted by the budget machine
//!   of [`stateless`], for a member's proofs and for Safe's own signer
//! - [`wots`]: one-time keys of parameter set D6 and their trees
//! - [`derive`]: stateless keys, tree secret seeds and gas keys under ERC-8499
//! - [`hbkd`]: hash-based key derivation from BIP-39 (ERC-8499's earlier drafts)
//!   (feature `hbkd`, on by default)
//! - [`slip28`]: ERC-8499's key paths (SLIP-0021 nodes, the SLIP-0028 path), and the seed of the
//!   default leanSPHINCS:160-v1 key from a recovery phrase (feature `hbkd`)
//! - [`stateless`]: the two stateless key types behind one interface
//! - [`flat_offline`]: offline D6 payment review, journal reservation and readback
//! - [`flat_owner`]: v1 signing contexts, management proofs, Safe approval envelopes and D6 reservations
//! - [`safe`]: the SafeTx and SafeMessage hashes, from fields
//! - [`keylog`]: which one-time key may sign what, recorded before it signs

#![no_std]
#![forbid(unsafe_code)]
// `x % n == 0` and `chunks_exact(8)` read plainly here; a parsed transaction signature is meant
// to be a large variant.
#![allow(clippy::manual_is_multiple_of, clippy::chunks_exact_to_as_chunks, clippy::large_enum_variant)]

extern crate alloc;
#[cfg(any(feature = "std", test))]
extern crate std;

pub mod abi;
pub mod derive;
pub mod flat_offline;
pub mod flat_owner;
#[cfg(feature = "hbkd")]
pub mod hbkd;
pub mod hex;
pub mod keccak;
pub mod keylog;
pub mod leansphincs;
pub mod leansphincs160;
pub mod leansphincs160_budget;
pub mod leansphincs_f;
pub mod phrase;
pub mod safe;
#[cfg(feature = "hbkd")]
pub mod slip28;
pub mod stateless;
pub mod u256;
#[doc(hidden)]
pub mod wordlist;
pub mod wots;

pub use u256::U256;

use core::fmt;

/// Why the core refused an input or an operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// An input outside what the format allows; the text says which.
    Invalid(&'static str),
    /// A nonce that the tree doesn't cover.
    NonceOutsideTree { nonce: U256, start: u64, last: u64 },
    /// A signature that failed its own verification, so it was not released.
    SelfCheck(&'static str),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Invalid(what) => f.write_str(what),
            Error::NonceOutsideTree { nonce, start, last } => {
                write!(f, "nonce {nonce} is outside the tree (nonces {start} to {last})")
            }
            Error::SelfCheck(what) => write!(f, "{what} failed its own verification: not released"),
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for Error {}
