//! Key paths of ERC-8499 ("Post-Quantum Key Paths for Ethereum Wallets", a draft): SLIP-0021 nodes
//! from a recovery phrase, the SLIP-0028 path of a key pair on Ethereum, and the one path of
//! Winterlock's default key.
//!
//! ```text
//!   S         = BIP-39's seed of the phrase, 64 bytes (PBKDF2-HMAC-SHA512, 2,048 rounds)
//!   m         = HMAC-SHA512(key = "Symmetric key seed", msg = S)     the master node, 64 bytes
//!   N / label = HMAC-SHA512(key = N[0:32], msg = 0x00 ‖ label)       a child node, 64 bytes
//!   Key(N)    = N[32:64]                                             a node's key, 32 bytes
//!
//!   key pair     m / "SLIP-0028" / "60" / account / account type / scheme / key index
//!   input value  Key(key pair / input label)[0:length]
//!
//!   default key  m / "SLIP-0028" / "60" / account / "default" / "leanSPHINCS:160-v1" / key index / "seed"
//!                32 bytes: the seed of a leanSPHINCS:160-v1 key of the standard profile
//!
//!   first key    m / "SLIP-0028" / "60" / account / "winterlock.eth/safe-v1"
//!                  / "winterlock.eth/leanSPHINCS-f-keccak/b13" / key index / "seed"
//!                32 bytes: the seed of the leanSPHINCS-f key that a member is created with
//! ```
//!
//! A wallet's words give both. The first key fixes the addresses of the member and of its Safe, so
//! its account type has a label of its own. The default key builds no address: the wallet registers
//! it as a payment key, and any wallet that follows the ERC can derive it and look for it.
//!
//! This is another derivation than [`crate::hbkd`] and [`crate::derive::erc8499`]. Those follow
//! the ERC's earlier drafts (HKDF-SHA512, "HBKD/v1"), and the phone and the extension use them.
//! The same words give unrelated keys here, and nothing there changes.
//!
//! What it follows:
//!
//! - SLIP-0021 (final): the master node, a child node and a node's key.
//! - SLIP-0027 (a draft, satoshilabs/slips at 89ee1163): an input value is the first `length`
//!   bytes of the key of the node at the key pair's path and its input label; an integer label is
//!   the integer's shortest decimal form; exactly one label of a path is the scheme label.
//! - SLIP-0028 (a draft, pull request 2136 of satoshilabs/slips at 3270eaa6): the path of a key
//!   pair on an account-based chain, the script type `default`, and at most 110 bytes for every
//!   label below "SLIP-0028".
//! - ERC-8499: the master secret is the BIP-39 seed, the coin type is "60" on every EVM chain, and
//!   the label rule below. The label `default` for a key that no account type derives and the
//!   scheme label `leanSPHINCS:160-v1` (one input value, `seed`, 32 bytes) are in a change to the
//!   ERC made on 25 December 2026, "Add the default label and a leanSPHINCS scheme" (44b2516e). It
//!   was not merged when this was written, and SLIP-0028 is a draft: either may still change, and
//!   a change of a label changes every key below it.
//!
//! Labels. SLIP-0021 takes any byte string as a label, and so does [`Node::child`]: the ERC's own
//! paths have a label with a space (`m / "SLIP-0021" / "Wallet identifier"`) and, for stateful
//! schemes, labels of 32 bytes of any value. The rules belong to the kinds of label. [`key_pair`]
//! and [`input_key`] check those that a program can check:
//!
//! - An account type and a scheme label are 1 to 110 bytes of ASCII from 0x21 to 0x7e
//!   ([`is_label`]). The ERC states this for account type, application and custom scheme labels.
//!   The scheme labels of SLIP-0027 and the ERC's own keep it too.
//! - The scheme label differs from every other label of the key pair's path. This is "exactly one
//!   label of a path is the scheme label" as the ERC's reference code checks it.
//! - The coin type, the account and the key index are integers in their shortest decimal form,
//!   made here from a `u32`. The specifications name no largest account or key index.
//! - An input label has at most 110 bytes.
//!
//! Not checked: whether an account type or a scheme is registered, whether a label without `/` is
//! one that may have none, and that no account type takes a `default` key as a creation input.
//!
//! The entry points take a recovery phrase as the core holds it: its BIP-39 entropy, 32 bytes for
//! 24 words or 16 bytes for 12, and no passphrase. A [`Node`] is cleared when it is dropped. A
//! derived key or seed is returned as an array, which the caller clears.

use hmac::{Hmac, Mac};
use sha2::Sha512;

use crate::{Error, derive::STATELESS_F_B, hbkd, leansphincs_f, leansphincs160, phrase};

type HmacSha512 = Hmac<Sha512>;

/// The bytes of a node.
pub const NODE_BYTES: usize = 64;
/// The longest label of a path below "SLIP-0028". With the zero byte before it, such a label fills
/// at most one block of SHA-512 with its padding.
pub const MAX_LABEL: usize = 110;
/// The first label of a key pair's path.
pub const FIRST_LABEL: &str = "SLIP-0028";
/// SLIP-0044's coin type of Ether, which the ERC uses on every EVM chain.
pub const COIN_TYPE: u32 = 60;
/// The script type of a key that no account type derives.
pub const DEFAULT: &str = "default";
/// The scheme label of a leanSPHINCS:160-v1 key of the standard profile (b = 10).
pub const LEANSPHINCS_160: &str = "leanSPHINCS:160-v1";
/// The one input label of [`LEANSPHINCS_160`] and of [`LEANSPHINCS_F`]: its value is the 32-byte
/// seed of key generation.
pub const SEED: &str = "seed";
/// The account type of a Winterlock wallet: a FlatMember created with key 0 of [`LEANSPHINCS_F`],
/// and the Safe whose one owner is that member. Both addresses follow from contracts/flat-owner.json
/// and app/src/lib/solo.ts. The ERC asks for a new label if the same key ever gives another address
/// on a chain, so a new member contract for real users needs one.
pub const ACCOUNT_TYPE: &str = "winterlock.eth/safe-v1";
/// The custom scheme label of a leanSPHINCS-f key over Keccak-256 with a kept subtree of height 13:
/// the string of the earlier drafts' key type.
pub const LEANSPHINCS_F: &str = crate::derive::erc8499::KEY_TYPE_F;

/// A SLIP-0021 node. Its first 32 bytes derive its children and stay inside; its last 32 bytes
/// are its key.
pub struct Node([u8; NODE_BYTES]);

impl Node {
    /// The master node m of a master secret S: HMAC-SHA512(key = "Symmetric key seed", msg = S).
    /// For a phrase the ERC takes the BIP-39 seed as S ([`phrase_master`], [`phrase_master_12`]).
    pub fn master(secret: &[u8]) -> Node {
        let mut mac = HmacSha512::new_from_slice(b"Symmetric key seed").expect("HMAC takes a key of any length");
        mac.update(secret);
        Node::of(mac)
    }

    /// The child under `label`: HMAC-SHA512 with the node's first 32 bytes as the key, over a zero
    /// byte and the label. Any byte string is a label, as in SLIP-0021: no rule of a path is
    /// checked here.
    pub fn child(&self, label: &[u8]) -> Node {
        let mut mac = HmacSha512::new_from_slice(&self.0[..32]).expect("HMAC takes a key of any length");
        mac.update(&[0]);
        mac.update(label);
        Node::of(mac)
    }

    /// The child under an integer label: the shortest decimal form of `i` in ASCII, "0" for 0.
    pub fn index(&self, i: u32) -> Node {
        self.child(decimal(i, &mut [0; 10]))
    }

    /// Key(N): the node's last 32 bytes.
    pub fn key(&self) -> [u8; 32] {
        let mut key = [0u8; 32];
        key.copy_from_slice(&self.0[32..]);
        key
    }

    fn of(mac: HmacSha512) -> Node {
        let mut node = Node([0; NODE_BYTES]);
        node.0.copy_from_slice(&mac.finalize().into_bytes());
        node
    }
}

impl Drop for Node {
    fn drop(&mut self) {
        self.0.fill(0);
        core::hint::black_box(&mut self.0);
    }
}

/// The decimal digits of `i`, written to the end of `buf`.
fn decimal(mut i: u32, buf: &mut [u8; 10]) -> &[u8] {
    let mut at = buf.len();
    loop {
        at -= 1;
        buf[at] = b'0' + (i % 10) as u8;
        i /= 10;
        if i == 0 {
            return &buf[at..];
        }
    }
}

/// Whether `label` is 1 to 110 bytes of ASCII from 0x21 to 0x7e: what the ERC requires of an
/// account type, application or custom scheme label.
pub fn is_label(label: &str) -> bool {
    (1..=MAX_LABEL).contains(&label.len()) && label.bytes().all(|b| b.is_ascii_graphic())
}

/// The master node of a 24-word recovery phrase, from its BIP-39 entropy (the 32 bytes that
/// [`phrase::to_phrase`] writes as words): BIP-39's seed of the words without a passphrase, then
/// [`Node::master`].
pub fn phrase_master(entropy: &[u8; 32]) -> Result<Node, Error> {
    Ok(bip39_master(hbkd::bip39_seed(&phrase::to_phrase(entropy), "")?))
}

/// The master node of a 12-word phrase, from its 16 bytes of BIP-39 entropy
/// ([`phrase::to_phrase_12`]), as [`phrase_master`]. The two lengths never share a node: their
/// words differ.
pub fn phrase_master_12(entropy: &[u8; 16]) -> Result<Node, Error> {
    Ok(bip39_master(hbkd::bip39_seed(&phrase::to_phrase_12(entropy), "")?))
}

fn bip39_master(mut seed: [u8; 64]) -> Node {
    let master = Node::master(&seed);
    seed.fill(0);
    core::hint::black_box(&mut seed);
    master
}

/// The node of a key pair: m / "SLIP-0028" / "60" / `account` / `account_type` / `scheme` /
/// `key_index`. Refused unless both labels pass [`is_label`] and the scheme label differs from the
/// path's five other labels. Whether the labels are registered, and what the account type says
/// about the scheme, is the caller's.
pub fn key_pair(master: &Node, account: u32, account_type: &str, scheme: &str, key_index: u32) -> Result<Node, Error> {
    if !is_label(account_type) {
        return Err(Error::Invalid("an account type label is 1 to 110 bytes of ASCII from 0x21 to 0x7e"));
    }
    if !is_label(scheme) {
        return Err(Error::Invalid("a scheme label is 1 to 110 bytes of ASCII from 0x21 to 0x7e"));
    }
    let integers = [COIN_TYPE, account, key_index];
    if scheme == FIRST_LABEL || scheme == account_type || integers.iter().any(|&i| scheme.as_bytes() == decimal(i, &mut [0; 10])) {
        return Err(Error::Invalid("exactly one label of a path is the scheme label"));
    }
    Ok(walk(master, account, account_type, scheme, key_index))
}

/// The path of [`key_pair`], with no check of its labels.
fn walk(master: &Node, account: u32, account_type: &str, scheme: &str, key_index: u32) -> Node {
    master
        .child(FIRST_LABEL.as_bytes())
        .index(COIN_TYPE)
        .index(account)
        .child(account_type.as_bytes())
        .child(scheme.as_bytes())
        .index(key_index)
}

/// Key(`key_pair` / `input_label`), 32 bytes: an input value of `length` bytes is its first
/// `length` bytes. One input label, as every scheme of SLIP-0027's registry and of the ERC has.
/// Refused for a label of more than 110 bytes.
pub fn input_key(key_pair: &Node, input_label: &str) -> Result<[u8; 32], Error> {
    if input_label.len() > MAX_LABEL {
        return Err(Error::Invalid("a label below \"SLIP-0028\" is at most 110 bytes"));
    }
    Ok(key_pair.child(input_label.as_bytes()).key())
}

/// The seed of the leanSPHINCS:160-v1 key `key_index` of `account` under `default`:
/// Key(m / "SLIP-0028" / "60" / `account` / "default" / "leanSPHINCS:160-v1" / `key_index` /
/// "seed"), all 32 bytes. Winterlock's default key is account 0, key 0.
pub fn leansphincs160_seed(master: &Node, account: u32, key_index: u32) -> [u8; 32] {
    walk(master, account, DEFAULT, LEANSPHINCS_160, key_index).child(SEED.as_bytes()).key()
}

/// The key of [`leansphincs160_seed`], made on this core: the standard profile, stored from the
/// default kept level. About 630,000 Keccak-f permutations.
///
/// The words give the key and nothing about its use. A key made again from its words may have
/// signed before, on this device or on another one, and its limit counts all of that
/// ([`crate::leansphincs160_budget`]).
pub fn leansphincs160_key(master: &Node, account: u32, key_index: u32) -> Result<leansphincs160::Key, Error> {
    let mut seed = leansphincs160_seed(master, account, key_index);
    let key = leansphincs160::Key::new(&seed, leansphincs160::Profile::Standard, leansphincs160::DEFAULT_KEPT_LEVEL);
    seed.fill(0);
    core::hint::black_box(&mut seed);
    key
}

/// The seed of the leanSPHINCS-f key `key_index` of `account` under [`ACCOUNT_TYPE`]. A member is
/// created with key 0. Its successors after a rotation or a reset take the next indices, or key 0
/// of other words.
pub fn manager_seed(master: &Node, account: u32, key_index: u32) -> [u8; 32] {
    walk(master, account, ACCOUNT_TYPE, LEANSPHINCS_F, key_index).child(SEED.as_bytes()).key()
}

/// The key of [`manager_seed`], made on this core and stored from the default kept level.
pub fn manager_key(master: &Node, account: u32, key_index: u32) -> Result<leansphincs_f::Key, Error> {
    let mut seed = manager_seed(master, account, key_index);
    let key = leansphincs_f::Key::new(&seed, STATELESS_F_B, leansphincs_f::DEFAULT_KEPT_LEVEL);
    seed.fill(0);
    core::hint::black_box(&mut seed);
    key
}

/// The seed of a leanSPHINCS:160-v1 key that a device makes for itself, from the device's 32
/// random bytes: `leansphincs160_seed(&phrase_master(entropy)?, 0, 0)`.
///
/// The rule. A device's key is not a key of the wallet's recovery words. Its 32 random bytes are
/// the BIP-39 entropy of a 24-word phrase of the key's own, without a passphrase, and the key is
/// that phrase's default key: account 0, key 0. So every leanSPHINCS:160-v1 key of the wallet is a
/// key by the ERC's path, whether it comes from recovery words or from a device. The 32 bytes can
/// be written as 24 words ([`phrase::to_phrase`]), and a program that follows the same path makes
/// the key again from them.
///
/// This is another derivation than [`crate::derive`] and [`crate::hbkd`], which make a device's
/// keys of the older types from its random bytes: the same 32 bytes give unrelated keys there and
/// here. Each call makes BIP-39's seed again, one PBKDF2 of 2,048 rounds.
pub fn leansphincs160_device_seed(entropy: &[u8; 32]) -> Result<[u8; 32], Error> {
    Ok(leansphincs160_seed(&phrase_master(entropy)?, 0, 0))
}

/// The key of [`leansphincs160_device_seed`], made on this core as [`leansphincs160_key`] makes
/// one: `leansphincs160_key(&phrase_master(entropy)?, 0, 0)`. A device that stores the key's kept
/// nodes opens it again from the seed and those nodes ([`leansphincs160::Key::from_nodes`]).
pub fn leansphincs160_device_key(entropy: &[u8; 32]) -> Result<leansphincs160::Key, Error> {
    leansphincs160_key(&phrase_master(entropy)?, 0, 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hex::{decode, h32};
    use alloc::format;
    #[cfg(target_arch = "wasm32")]
    use wasm_bindgen_test::wasm_bindgen_test as test;

    /// BIP-39's seed of "all" twelve times without a passphrase: the master secret of SLIP-0021's
    /// example and of SLIP-0027's vectors.
    const ALL: &str = "c76c4ac4f4e4a00d6b274d5c39c700bb4a7ddc04fbc6f78e85ca75007b5b495f\
                       74a9043eeb77bdd53aa6fc3a0e31462270316fa04b8c19114c8798706cd02ac8";

    fn all() -> Node {
        Node::master(&decode(ALL).unwrap())
    }

    /// SLIP-0021's example, copied from its text.
    #[test]
    fn slip21_example() {
        let m = all();
        assert_eq!(m.key(), h32("dbf12b44133eaab506a740f6565cc117228cbf1dd70635cfa8ddfdc9af734756"));
        let n = m.child(b"SLIP-0021");
        assert_eq!(n.key(), h32("1d065e3ac1bbe5c7fad32cf2305f7d709dc070d672044a19e610c77cdf33de0d"));
        assert_eq!(
            n.child(b"Master encryption key").key(),
            h32("ea163130e35bbafdf5ddee97a17b39cef2be4b4f390180d65b54cf05c6a82fde")
        );
        assert_eq!(
            n.child(b"Authentication key").key(),
            h32("47194e938ab24cc82bfa25f6486ed54bebe79c40ae2a5a32ea6db294d81861a6")
        );
    }

    #[test]
    fn integer_labels_are_the_shortest_decimal() {
        for i in [0, 1, 9, 10, 60, 99, 100, 123_456_789, 999_999_999, 1_000_000_000, u32::MAX - 1, u32::MAX] {
            assert_eq!(decimal(i, &mut [0; 10]), format!("{i}").as_bytes());
        }
        let m = all();
        assert_eq!(m.index(0).key(), m.child(b"0").key());
        assert_eq!(m.index(u32::MAX).key(), m.child(b"4294967295").key());
        assert_ne!(m.index(0).key(), m.child(b"00").key());
        assert_ne!(m.index(0).key(), m.child(b"").key());
    }

    #[test]
    fn the_label_rule() {
        assert_eq!((FIRST_LABEL, COIN_TYPE, DEFAULT, LEANSPHINCS_160, SEED), ("SLIP-0028", 60, "default", "leanSPHINCS:160-v1", "seed"));
        for good in [DEFAULT, LEANSPHINCS_160, "mldsa65-v1", "example.org/account", "XMSSMT-SHA2_20/2_256", "!", "~"] {
            assert!(is_label(good), "{good}");
        }
        let longest = "a".repeat(MAX_LABEL);
        assert!(is_label(&longest));
        for bad in ["", " ", "a b", "tab\t", "line\n", "\x7f", "\x00", "é", &format!("{longest}a")] {
            assert!(!is_label(bad), "{bad:?}");
        }
    }

    #[test]
    fn a_key_pair_checks_its_labels() {
        let m = all();
        let key = |account_type: &str, scheme: &str| key_pair(&m, 2, account_type, scheme, 7).map(|n| n.key());
        let longest = "a".repeat(MAX_LABEL);
        let too_long = format!("{longest}a");
        assert!(key(DEFAULT, LEANSPHINCS_160).is_ok());
        assert!(key(&longest, "ML-DSA-65").is_ok() && key("mldsa65-v1", &longest).is_ok());
        for bad in ["", "a b", "é", too_long.as_str()] {
            assert!(key(bad, "ML-DSA-65").is_err(), "account type {bad:?}");
            assert!(key(DEFAULT, bad).is_err(), "scheme {bad:?}");
        }
        // exactly one label of the path is the scheme label
        for (account_type, scheme) in [("ML-DSA-65", "ML-DSA-65"), (DEFAULT, "SLIP-0028"), (DEFAULT, "60"), (DEFAULT, "2"), (DEFAULT, "7")] {
            assert!(key(account_type, scheme).is_err(), "{account_type} / {scheme}");
        }
        // another integer is not a label of this path
        assert!(key(DEFAULT, "3").is_ok());
        // the checked path is the labels walked one by one
        let by_hand = m.child(b"SLIP-0028").child(b"60").child(b"2").child(b"default").child(b"leanSPHINCS:160-v1").child(b"7");
        assert_eq!(key(DEFAULT, LEANSPHINCS_160).unwrap(), by_hand.key());
    }

    #[test]
    fn an_input_label_has_at_most_110_bytes() {
        let node = key_pair(&all(), 0, "example.org/account", "SLH-DSA-SHAKE-128s", 0).unwrap();
        assert_eq!(input_key(&node, "SK.seed").unwrap(), node.child(b"SK.seed").key());
        assert!(input_key(&node, &"s".repeat(MAX_LABEL)).is_ok());
        assert!(input_key(&node, &"s".repeat(MAX_LABEL + 1)).is_err());
        assert_ne!(input_key(&node, "SK.seed").unwrap(), input_key(&node, "SK.prf").unwrap());
    }

    /// The default key's seed is the general path's input value, and each of account and key index
    /// gives another seed.
    #[test]
    fn the_default_keys_seed_is_the_general_paths() {
        let m = all();
        let general = |account, key_index| input_key(&key_pair(&m, account, DEFAULT, LEANSPHINCS_160, key_index).unwrap(), SEED).unwrap();
        // the ERC's vector for these words
        assert_eq!(leansphincs160_seed(&m, 0, 0), h32("0ded0f54a797dfefacbde97900618c2635b3a933065701dbff3f26228c3d4d77"));
        let mut seen = alloc::vec::Vec::new();
        for (account, key_index) in [(0, 0), (0, 1), (1, 0), (1, 1), (u32::MAX, 0), (0, u32::MAX)] {
            let seed = leansphincs160_seed(&m, account, key_index);
            assert_eq!(seed, general(account, key_index));
            assert!(!seen.contains(&seed));
            seen.push(seed);
        }
    }

    #[test]
    fn a_phrases_master_is_its_bip39_seeds() {
        // "abandon" 11 times and "about": BIP-39's first 12-word phrase and its well-known seed
        let bip39 = decode(
            "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc1\
             9a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4",
        )
        .unwrap();
        assert_eq!(phrase_master_12(&[0; 16]).unwrap().key(), Node::master(&bip39).key());
        // 12 and 24 words of zeros are other phrases, so other nodes
        assert_ne!(phrase_master_12(&[0; 16]).unwrap().key(), phrase_master(&[0; 32]).unwrap().key());
        // and neither is the root of the earlier drafts
        assert_ne!(phrase_master(&[0; 32]).unwrap().0, crate::derive::erc8499::phrase_root(&[0; 32]).unwrap());
    }
}
