//! ERC-8499 key derivation and the parameters shared by Winterlock signers.

use crate::{Error, leansphincs, leansphincs_f};

/// secp256k1's group order n, big-endian: a private key is 1 to n - 1.
pub const SECP256K1_N: [u8; 32] = crate::hex::h32("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
/// The kept-subtree height of a leanSphincs key.
pub const STATELESS_B: u32 = leansphincs::DEFAULT_B;
/// The kept-subtree height of a leanSphincs-f key ([`erc8499::KEY_TYPE_F`]).
pub const STATELESS_F_B: u32 = leansphincs_f::DEFAULT_B;

/// Whether `key` is a secp256k1 private key: not zero, and below the group order n.
pub fn check_secp256k1_key(key: &[u8; 32]) -> Result<(), Error> {
    if key.iter().all(|&b| b == 0) {
        return Err(Error::Invalid("a secp256k1 private key can't be zero"));
    }
    // big-endian byte arrays compare as the numbers they spell
    if *key >= SECP256K1_N {
        return Err(Error::Invalid("a secp256k1 private key must be below the group order n"));
    }
    Ok(())
}

/// Winterlock's keys under ERC-8499. Use [`erc8499::Derivation`] with the persisted path.
/// The free root functions provide the direct path.
///
/// ```text
///   phrase root   R = HKDF-Extract("HBKD/v1", BIP-39 seed of 12 or 24 words, no passphrase)
///   device root   R = HKDF-Extract("HBKD/v1", 32 random bytes): a random root; a device has no phrase
///   key input     K = sub-root of R under "slip44:60" for every EVM chain, or R for legacy keys
///
///   manager key   stateless, 12-word phrase K, key type KEY_TYPE_F, L = 32, account 0
///   member key    stateless, 24-word phrase K, key type KEY_TYPE, L = 32, account 0
///   device key    stateless, device K, key type KEY_TYPE or KEY_TYPE_F, L = 32, account 0
///   tree secret   stateful, device K, tree_key_type(height), L = 32, account 0
///                 context supplied by the signing profile, instance = 32 random salt bytes
///   gas key       application secret, 24-word phrase K, label GAS_LABEL, L = 32, account 0
/// ```
///
/// The key types carry Winterlock's namespace. `KEY_TYPE` names leanSPHINCS over Keccak-256
/// with a kept subtree of height 10 ([`STATELESS_B`]). `KEY_TYPE_F` names leanSPHINCS-f
/// with a kept subtree of height 13 ([`STATELESS_F_B`]) and a separate seed.
/// A tree's key type binds WOTS parameter set D6 and the tree's height. The key log enforces
/// one signature per one-time key.
#[cfg(feature = "hbkd")]
pub mod erc8499 {
    use super::{STATELESS_B, STATELESS_F_B, check_secp256k1_key};
    use crate::{Error, hbkd, leansphincs, leansphincs_f, slip28};

    /// The key type of a leanSphincs key.
    pub const KEY_TYPE: &str = "winterlock.eth/leanSPHINCS-keccak/b10";
    /// The key type of a leanSphincs-f key. The kept-subtree height is in the name because it
    /// changes the public key; the level a signer stores ([`leansphincs_f::DEFAULT_KEPT_LEVEL`])
    /// does not.
    pub const KEY_TYPE_F: &str = "winterlock.eth/leanSPHINCS-f-keccak/b13";
    /// A tree's key type: this, then its height in decimal.
    pub const TREE_KEY_TYPE: &str = "winterlock.eth/wots-d6-keccak/tree-h";
    /// The length of the longest tree key type, a height of two digits: [`tree_key_type`]'s
    /// buffer.
    pub const TREE_KEY_TYPE_MAX: usize = TREE_KEY_TYPE.len() + 2;
    /// The gas key's application label.
    pub const GAS_LABEL: &str = "winterlock.eth/gas";
    /// The one account a phrase's member uses.
    pub const ACCOUNT: u32 = 0;
    /// Largest height for an ERC-8499 tree in this implementation.
    pub const MAX_TREE_HEIGHT: u32 = 40;

    /// A root: 64 bytes.
    pub type Root = [u8; hbkd::HASH_LEN];

    /// Every EVM chain shares this label. The chain ID still belongs in each tree's context.
    pub const EVM_LABEL: &str = "slip44:60";

    /// A persisted path, selected separately for each key holder. Never infer one from a chain ID.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Derivation {
        Direct,
        Evm,
        /// The path of the ERC as merged on 18 December 2026, for the first key of a wallet
        /// ([`crate::slip28::manager_key`]). It has no HKDF root, so nothing else comes from it.
        Slip28,
    }

    impl Derivation {
        /// Immutable identifiers for the draft revision and the full path to the key input.
        pub const fn id(self) -> &'static str {
            match self {
                Self::Direct => "erc8499:5e3b94f9487900962002d7daa7b3310e799a78e3:direct",
                Self::Evm => "erc8499:95080db7ff9030871dd8de2291bcab4810577681:slip44:60",
                Self::Slip28 => "erc8499:899c3000c277870836e9985f36102da250c09cb4:winterlock.eth/safe-v1",
            }
        }

        pub fn from_id(id: &str) -> Result<Self, Error> {
            [Self::Direct, Self::Evm, Self::Slip28].into_iter().find(|d| d.id() == id)
                .ok_or(Error::Invalid("unknown ERC-8499 derivation"))
        }

        fn key_root(self, mut root: Root) -> Result<Root, Error> {
            match self {
                Self::Direct => return Ok(root),
                Self::Evm => (),
                Self::Slip28 => {
                    root.fill(0);
                    core::hint::black_box(&mut root);
                    return Err(Error::Invalid("this ERC-8499 path has no HKDF root"));
                }
            }
            let k = hbkd::SubRoot::from_root(&root, EVM_LABEL);
            root.fill(0);
            core::hint::black_box(&mut root);
            Ok(*k?.as_bytes())
        }

        /// Input to the 24-word member and gas key derivations.
        pub fn phrase_root(self, seed: &[u8; 32]) -> Result<Root, Error> {
            self.key_root(phrase_root(seed)?)
        }

        /// Input to the 12-word key derivation.
        pub fn phrase_root_12(self, seed: &[u8; 16]) -> Result<Root, Error> {
            self.key_root(phrase_root_12(seed)?)
        }

        /// A 24-word seed's leanSphincs-f key under its recorded derivation.
        /// This fixes key identity independently of the owner's signing protocol.
        pub fn phrase_key(self, seed: &[u8; 32]) -> Result<leansphincs_f::Key, Error> {
            if self == Self::Slip28 {
                return slip28::manager_key(&slip28::phrase_master(seed)?, ACCOUNT, 0);
            }
            manager_key(self.phrase_root(seed)?)
        }

        /// The same for a 12-word seed. The two lengths never share a key: their words, and so
        /// their PBKDF2 inputs, differ.
        pub fn phrase_key_12(self, seed: &[u8; 16]) -> Result<leansphincs_f::Key, Error> {
            if self == Self::Slip28 {
                return slip28::manager_key(&slip28::phrase_master_12(seed)?, ACCOUNT, 0);
            }
            manager_key(self.phrase_root_12(seed)?)
        }

        /// Shared input to this device's stateless key and all of its tree secret seeds.
        pub fn device_root(self, random: &[u8; 32]) -> Result<Root, Error> {
            self.key_root(device_root(random))
        }
    }

    fn manager_key(mut root: Root) -> Result<leansphincs_f::Key, Error> {
        let key = stateless_f_key(&root);
        root.fill(0);
        core::hint::black_box(&mut root);
        key
    }

    /// The root of a recovery phrase from its seed (the phrase's BIP-39 entropy): PBKDF2 over
    /// its 24 words, no passphrase, then HKDF-Extract.
    pub fn phrase_root(seed: &[u8; 32]) -> Result<Root, Error> {
        hbkd::winterlock_root(seed, "")
    }

    /// The root of a 12-word phrase from its 16-byte seed: PBKDF2 over its 12 words, no passphrase,
    /// then HKDF-Extract. The manager uses the recorded derivation identifier.
    pub fn phrase_root_12(seed: &[u8; 16]) -> Result<Root, Error> {
        hbkd::winterlock_root_12(seed, "")
    }

    /// A device's random root from the 32 random bytes it keeps.
    pub fn device_root(random: &[u8; 32]) -> Root {
        hbkd::hkdf_extract(hbkd::SALT, random)
    }

    /// The leanSphincs seed of a root's stateless key: the member key of a phrase root, the
    /// device key of a device root.
    pub fn stateless_key_seed(root: &Root) -> Result<[u8; 32], Error> {
        let mut out = [0u8; 32];
        hbkd::stateless_seed_into(root, KEY_TYPE, ACCOUNT, &mut out)?;
        Ok(out)
    }

    /// A root's stateless key, made on this core.
    pub fn stateless_key(root: &Root) -> Result<leansphincs::Key, Error> {
        let mut seed = stateless_key_seed(root)?;
        let key = leansphincs::Key::new(&seed, STATELESS_B);
        seed.fill(0);
        key
    }

    /// The leanSphincs-f seed of a root's [`KEY_TYPE_F`] key.
    pub fn stateless_f_key_seed(root: &Root) -> Result<[u8; 32], Error> {
        let mut out = [0u8; 32];
        hbkd::stateless_seed_into(root, KEY_TYPE_F, ACCOUNT, &mut out)?;
        Ok(out)
    }

    /// A root's leanSphincs-f key, made on this core and stored from the default kept level.
    pub fn stateless_f_key(root: &Root) -> Result<leansphincs_f::Key, Error> {
        let mut seed = stateless_f_key_seed(root)?;
        let key = leansphincs_f::Key::new(&seed, STATELESS_F_B, leansphincs_f::DEFAULT_KEPT_LEVEL);
        seed.fill(0);
        key
    }

    /// The key type of a tree of `height`, 1 to [`MAX_TREE_HEIGHT`]: written into `buf`, which it
    /// borrows.
    pub fn tree_key_type(height: u32, buf: &mut [u8; TREE_KEY_TYPE_MAX]) -> Result<&str, Error> {
        if height == 0 || height > MAX_TREE_HEIGHT {
            return Err(Error::Invalid("a tree is 1 to 40 high"));
        }
        let p = TREE_KEY_TYPE.len();
        buf[..p].copy_from_slice(TREE_KEY_TYPE.as_bytes());
        let n = if height >= 10 {
            buf[p] = b'0' + (height / 10) as u8;
            buf[p + 1] = b'0' + (height % 10) as u8;
            2
        } else {
            buf[p] = b'0' + height as u8;
            1
        };
        core::str::from_utf8(&buf[..p + n]).map_err(|_| Error::Invalid("a key type is ASCII"))
    }

    /// Derive the secret with the authenticated context supplied by the profile.
    pub fn tree_secret_seed_in(root: &Root, context: &[u8; 32], height: u32, salt: &[u8; 32]) -> Result<[u8; 32], Error> {
        let mut kt = [0u8; TREE_KEY_TYPE_MAX];
        let key_type = tree_key_type(height, &mut kt)?;
        let mut out = [0u8; 32];
        hbkd::stateful_seed_into(root, key_type, context, salt, ACCOUNT, &mut out)?;
        Ok(out)
    }

    /// The gas account's private key of a phrase root. Refused if it is zero or not below n, which
    /// no root is known to give (the chance is about 2^-128).
    pub fn gas_key(root: &Root) -> Result<[u8; 32], Error> {
        let mut key = [0u8; 32];
        hbkd::app_secret_into(root, GAS_LABEL, ACCOUNT, &mut key)?;
        check_secp256k1_key(&key)?;
        Ok(key)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::hex::{decode, h32};
        #[cfg(target_arch = "wasm32")]
        use wasm_bindgen_test::wasm_bindgen_test as test;

        #[test]
        fn zero_seed_is_the_ercs_first_phrase() {
            // "abandon" 23 times and "art": the ERC's first test phrase, so its root; the member key's
            // seed is that root's under KEY_TYPE (erc8499.py and the ERC's reference code agree)
            let root = phrase_root(&[0; 32]).unwrap();
            assert_eq!(root[..], decode("31a48aa502c800ed2e98d6ea19e8121861876ac755601b53f3772c4c910cc292e8f1650268f6df3f7b7f030536b6b4e55a13b0d673b24e7e6a8fdecb9c5854ed").unwrap()[..]);
            assert_eq!(stateless_key_seed(&root).unwrap(), h32("eec0996b811c40a48fea0a279d0cec8f539040b3f9dce283bcb6bd950bb73d36"));
        }

        #[test]
        fn twelve_words_go_through_bip39() {
            // "abandon" 11 times and "about", BIP-39's first 12-word phrase: its PBKDF2 seed without a
            // passphrase is the well-known 5eb00bbd…, and the root is that seed's HKDF-Extract
            let bip39 = decode("5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4").unwrap();
            assert_eq!(phrase_root_12(&[0; 16]).unwrap(), hbkd::root(&bip39).unwrap());
            // 12 and 24 words of zeros are other phrases, so other roots
            assert_ne!(phrase_root_12(&[0; 16]).unwrap(), phrase_root(&[0; 32]).unwrap());
        }

        #[test]
        fn the_second_stateless_key_type() {
            assert_eq!(KEY_TYPE_F, "winterlock.eth/leanSPHINCS-f-keccak/b13");
            assert!(hbkd::is_key_type(KEY_TYPE_F));
            assert_eq!(STATELESS_F_B, 13);
            // the name's b is the key's
            assert!(KEY_TYPE_F.ends_with("/b13") && KEY_TYPE.ends_with("/b10") && STATELESS_B == 10);
            // another key type, another seed: the two keys of a root share nothing
            let root = phrase_root(&[0; 32]).unwrap();
            let f = stateless_f_key_seed(&root).unwrap();
            assert_eq!(f, h32("4d8736ca3fcf004604c9fa80bf90cc82461e2b01eccf1d9c9c3d8112690bc764"));
            assert_ne!(f, stateless_key_seed(&root).unwrap());
            assert_ne!(f, stateless_f_key_seed(&device_root(&[0; 32])).unwrap());
        }

        #[test]
        fn tree_key_types() {
            let mut b = [0u8; TREE_KEY_TYPE_MAX];
            assert_eq!(tree_key_type(1, &mut b).unwrap(), "winterlock.eth/wots-d6-keccak/tree-h1");
            assert_eq!(tree_key_type(9, &mut b).unwrap(), "winterlock.eth/wots-d6-keccak/tree-h9");
            assert_eq!(tree_key_type(10, &mut b).unwrap(), "winterlock.eth/wots-d6-keccak/tree-h10");
            assert_eq!(tree_key_type(40, &mut b).unwrap(), "winterlock.eth/wots-d6-keccak/tree-h40");
            assert_eq!(TREE_KEY_TYPE_MAX, "winterlock.eth/wots-d6-keccak/tree-h40".len());
            assert!(tree_key_type(0, &mut b).is_err());
            assert!(tree_key_type(41, &mut b).is_err());
            for h in 1..=40 {
                assert!(hbkd::is_key_type(tree_key_type(h, &mut b).unwrap()));
            }
            assert_eq!(1u64 << (MAX_TREE_HEIGHT - 1), winterlock_device::onetime::MAX_NONCES);
        }

        #[test]
        fn tree_secret_binds_root_context_height_and_salt() {
            let root = device_root(&[7; 32]);
            let context = [2; 32];
            let salt = [3; 32];
            let seed = tree_secret_seed_in(&root, &context, 6, &salt).unwrap();
            let mut changed = context;
            changed[31] ^= 1;
            assert_ne!(seed, tree_secret_seed_in(&root, &changed, 6, &salt).unwrap());
            assert_ne!(seed, tree_secret_seed_in(&root, &context, 7, &salt).unwrap());
            assert_ne!(seed, tree_secret_seed_in(&root, &context, 6, &[4; 32]).unwrap());
            assert_ne!(seed, tree_secret_seed_in(&device_root(&[8; 32]), &context, 6, &salt).unwrap());
            for height in [0, MAX_TREE_HEIGHT + 1] {
                assert!(tree_secret_seed_in(&root, &context, height, &salt).is_err());
            }
        }

        #[test]
        fn separate_roots_and_purposes() {
            let seed = [7; 32];
            let root = phrase_root(&seed).unwrap();
            assert_ne!(stateless_key_seed(&root).unwrap(), gas_key(&root).unwrap());
            assert_ne!(root, device_root(&seed));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn minus(mut v: [u8; 32], k: u8) -> [u8; 32] {
        // v - k for a small k, with borrow
        let mut borrow = k as u16;
        for b in v.iter_mut().rev() {
            let x = *b as u16;
            if x >= borrow {
                *b = (x - borrow) as u8;
                return v;
            }
            *b = (x + 256 - borrow) as u8;
            borrow = 1;
        }
        v
    }

    #[test]
    fn secp256k1_key_range() {
        let mut one = [0u8; 32];
        one[31] = 1;
        assert!(check_secp256k1_key(&one).is_ok());
        assert!(check_secp256k1_key(&minus(SECP256K1_N, 1)).is_ok());
        assert!(check_secp256k1_key(&[0; 32]).is_err());
        assert!(check_secp256k1_key(&SECP256K1_N).is_err());
        let mut above = SECP256K1_N;
        above[31] += 1;
        assert!(check_secp256k1_key(&above).is_err());
        assert!(check_secp256k1_key(&[0xff; 32]).is_err());
        // the high bytes alone decide when they differ from n's
        let mut high = [0u8; 32];
        high[..15].copy_from_slice(&SECP256K1_N[..15]);
        high[15] = 0xff;
        assert!(check_secp256k1_key(&high).is_err());
    }
}
