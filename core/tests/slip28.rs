//! ERC-8499's key paths (`winterlock_core::slip28`) against the ERC's own vectors and reference
//! code. Runs natively and under Node (WebAssembly).
//!
//! `vectors/slip28.json` is the ERC's `assets/erc-8499/vectors.json` and
//! `vectors/slip28_leansphincs160.json` its `assets/erc-8499/leansphincs-public-keys.json`, both
//! copied unchanged (CC0) from the ERC's change "Add the default label and a leanSPHINCS scheme"
//! (44b2516e, not merged when this was written). The ERC's `reference.py` writes the first, and
//! upstream's reference signer `evm/sphincs.py` (ethereum/lean-sphincs at 395169fc) made the
//! public keys of the second.
//!
//! The values written out below for other phrases, accounts and key indices are from the same two
//! programs, run for this test: `reference.py` (`ethereum_path`, `input_values`,
//! `wallet_identifier`) for the seeds, and `keygen(seed, 10)` of the reference signer, as this
//! repository vendors it, for the public keys.

#![cfg(feature = "hbkd")]

mod common;

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

use common::{arr, bytes, load, str_, uint};
use serde_json::Value;
use winterlock_core::hex::h32;
use winterlock_core::leansphincs160::{self as l, Profile};
use winterlock_core::slip28::{self, DEFAULT, LEANSPHINCS_160, Node, SEED};
use winterlock_core::{hbkd, hex, phrase};

const VECTORS: &str = include_str!("vectors/slip28.json");
const PUBLIC_KEYS: &str = include_str!("vectors/slip28_leansphincs160.json");

const ABANDON_24: &str = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon \
                          abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon art";
const ABANDON_12: &str = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
const ALL_12: &str = "all all all all all all all all all all all all";
const LEGAL_24: &str = "legal winner thank year wave sausage worth useful legal winner thank year wave sausage worth useful \
                        legal winner thank year wave sausage worth title";

/// The master node of an entry's words, through BIP-39's seed.
fn master(entry: &Value) -> Node {
    let words: Vec<&str> = str_(&entry["mnemonic"]).split(' ').collect();
    assert_eq!(str_(&entry["passphrase"]), "");
    let seed = hbkd::bip39_seed(&words, "").unwrap();
    if !entry["bip39_seed"].is_null() {
        assert_eq!(seed[..], bytes(&entry["bip39_seed"])[..]);
    }
    Node::master(&seed)
}

/// The labels of a row's path as bytes: text as it is, and hexadecimal at the positions that
/// `binary_labels` names.
fn labels(row: &Value) -> Vec<Vec<u8>> {
    let binary: Vec<u64> = row["binary_labels"].as_array().map(|a| a.iter().map(uint).collect()).unwrap_or_default();
    let path = row["path"].as_array().unwrap();
    path.iter().enumerate().map(|(i, x)| if binary.contains(&(i as u64)) { bytes(x) } else { str_(x).as_bytes().to_vec() }).collect()
}

/// The node at `labels` below `m`, one SLIP-0021 step for each.
fn walk(m: &Node, labels: &[Vec<u8>]) -> Node {
    let mut node = m.child(&labels[0]);
    for label in &labels[1..] {
        node = node.child(label);
    }
    node
}

/// A row's account, account type, scheme label and key index, from its six text labels.
fn key_path(row: &Value) -> (u32, &str, &str, u32) {
    let p: Vec<&str> = row["path"].as_array().unwrap().iter().map(str_).collect();
    assert_eq!((p.len(), p[0], p[1]), (6, "SLIP-0028", "60"), "{row}");
    (p[2].parse().unwrap(), p[3], p[4], p[5].parse().unwrap())
}

/// Every row of the ERC's vectors: the input values of each key pair, the wallet identifier and
/// the account secret.
#[test]
fn the_ercs_input_values() {
    let v = load(VECTORS);
    let entries = v.as_array().unwrap();
    assert_eq!(entries.len(), 2);
    let (mut values, mut lean, mut stateful) = (0, 0, 0);
    let mut schemes: Vec<String> = Vec::new();
    for entry in entries {
        let m = master(entry);
        // m / "SLIP-0021" / "Wallet identifier": a label with a space, outside "SLIP-0028"
        let identifier = m.child(b"SLIP-0021").child(b"Wallet identifier").key();
        assert_eq!(identifier, arr::<32>(&entry["wallet_identifier"]));
        assert_eq!(hex::encode(&identifier[..4]), str_(&entry["wallet_identifier_display"]));
        for row in entry["keys"].as_array().unwrap() {
            let scheme = str_(&row["scheme"]);
            if !schemes.iter().any(|s| s == scheme) {
                schemes.push(scheme.into());
            }
            let by_hand = walk(&m, &labels(row));
            let node = if row["binary_labels"].is_null() {
                let (account, account_type, path_scheme, key_index) = key_path(row);
                assert_eq!(path_scheme, scheme);
                let node = slip28::key_pair(&m, account, account_type, scheme, key_index).unwrap();
                assert_eq!(node.key(), by_hand.key(), "{row}");
                if scheme == LEANSPHINCS_160 {
                    assert_eq!(account_type, DEFAULT);
                    assert_eq!(slip28::leansphincs160_seed(&m, account, key_index), arr::<32>(&row["input_values"]["seed"]));
                    lean += 1;
                }
                node
            } else {
                // a stateful instance: a context and an instance of 32 bytes in the key index's place
                stateful += 1;
                by_hand
            };
            for (name, value) in row["input_values"].as_object().unwrap() {
                let value = bytes(value);
                assert_eq!(slip28::input_key(&node, name).unwrap()[..value.len()], value[..], "{row}");
                values += 1;
            }
        }
        for secret in entry["account_secrets"].as_array().unwrap() {
            assert_eq!(walk(&m, &labels(secret)).key(), arr::<32>(&secret["secret"]));
        }
    }
    schemes.sort();
    assert_eq!(schemes, ["LMS_SHA256_M32_H10_W4", "ML-DSA-65", "ML-KEM-768", "SLH-DSA-SHAKE-128s", "leanSPHINCS:160-v1"]);
    // for each phrase: 5 ML-DSA seeds, 3 SLH-DSA values, 2 ML-KEM values, 3 leanSPHINCS seeds, 2 LMS values
    assert_eq!((values, lean, stateful), (30, 6, 2));
}

/// The six public keys of the ERC's leanSPHINCS file, each from its words.
#[test]
fn the_ercs_leansphincs_public_keys() {
    let v = load(PUBLIC_KEYS);
    assert_eq!((str_(&v["scheme"]), str_(&v["profile"])), (LEANSPHINCS_160, "standard (b = 10)"));
    let mut keys = 0;
    for entry in v["vectors"].as_array().unwrap() {
        let m = master(entry);
        let identifier = m.child(b"SLIP-0021").child(b"Wallet identifier").key();
        assert_eq!(hex::encode(&identifier[..4]), str_(&entry["wallet_identifier_display"]));
        for case in entry["cases"].as_array().unwrap() {
            let (account, account_type, scheme, key_index) = key_path(case);
            assert_eq!((account_type, scheme), (DEFAULT, LEANSPHINCS_160));
            let key = slip28::leansphincs160_key(&m, account, key_index).unwrap();
            assert_eq!(hex::encode(&key.public_key()), str_(&case["public_key"]), "{case}");
            assert_eq!((key.profile(), key.kept_level()), (Profile::Standard, l::DEFAULT_KEPT_LEVEL));
            keys += 1;
        }
    }
    assert_eq!(keys, 6);
}

/// The test case in the ERC's text: "abandon" 23 times and "art", no passphrase, the labels
/// "SLIP-0028", "60", "0", "default", "leanSPHINCS:160-v1", "0", "seed".
#[test]
fn the_ercs_test_case() {
    let entropy = phrase::to_seed(ABANDON_24).unwrap();
    assert_eq!(entropy, [0; 32]);
    let m = slip28::phrase_master(&entropy).unwrap();
    let seed = slip28::leansphincs160_seed(&m, 0, 0);
    assert_eq!(seed, h32("780ad1491a2735664ceddb6077a3eb46a974ee8a07fa17b8beb7f1a763182e2a"));
    let labels = ["SLIP-0028", "60", "0", "default", "leanSPHINCS:160-v1", "0", "seed"].map(|s| s.as_bytes().to_vec());
    assert_eq!(walk(&m, &labels).key(), seed);
    assert_eq!(slip28::input_key(&slip28::key_pair(&m, 0, DEFAULT, LEANSPHINCS_160, 0).unwrap(), SEED).unwrap(), seed);
    let key = slip28::leansphincs160_key(&m, 0, 0).unwrap();
    assert_eq!(
        hex::encode(&key.public_key()),
        "c285e3b706252a6dc552f27363c3f22480ac3d5d1006ffed64e9401431b441f118845176b7afd8c5"
    );
    // the key is the seed's key of the standard profile, as the signer makes it
    assert_eq!(key.public_key(), l::Key::new(&seed, Profile::Standard, l::DEFAULT_KEPT_LEVEL).unwrap().public_key());
    assert_eq!(hex::encode(&m.child(b"SLIP-0021").child(b"Wallet identifier").key()[..4]), "e43d47b6");
}

/// A device's own key. Its 32 random bytes are the entropy of a 24-word phrase of the key's own,
/// and the key is that phrase's default key (account 0, key 0). For 32 zero bytes the phrase is
/// the one of the ERC's test case, so the key is the ERC's.
#[test]
fn a_devices_key_is_its_phrases_default_key() {
    use winterlock_core::derive::erc8499;
    for entropy in [[0u8; 32], [0x7f; 32], core::array::from_fn(|i| i as u8)] {
        let m = slip28::phrase_master(&entropy).unwrap();
        let seed = slip28::leansphincs160_device_seed(&entropy).unwrap();
        assert_eq!(seed, slip28::leansphincs160_seed(&m, 0, 0));
        // the older key types take the same bytes through another derivation: other seeds
        let root = erc8499::device_root(&entropy);
        assert_ne!(seed, erc8499::stateless_f_key_seed(&root).unwrap());
        assert_ne!(seed, erc8499::stateless_key_seed(&root).unwrap());
    }
    assert_eq!(
        slip28::leansphincs160_device_seed(&[0; 32]).unwrap(),
        h32("780ad1491a2735664ceddb6077a3eb46a974ee8a07fa17b8beb7f1a763182e2a")
    );
    let key = slip28::leansphincs160_device_key(&[0; 32]).unwrap();
    assert_eq!(
        hex::encode(&key.public_key()),
        "c285e3b706252a6dc552f27363c3f22480ac3d5d1006ffed64e9401431b441f118845176b7afd8c5"
    );
    // the same key as the long form makes: the public key and the nodes a device stores
    let long = slip28::leansphincs160_key(&slip28::phrase_master(&[0; 32]).unwrap(), 0, 0).unwrap();
    assert_eq!((key.public_key(), key.kept_nodes()), (long.public_key(), long.kept_nodes()));
    assert_eq!((key.profile(), key.kept_level(), key.kept_nodes_bytes().len()), (Profile::Standard, l::DEFAULT_KEPT_LEVEL, 10_240));
}

/// The entry points from a phrase as the core holds it, 24 words and 12 words, against the
/// reference code's seeds for the same words.
#[test]
fn phrases_as_the_core_holds_them() {
    let seeds = |m: &Node, want: &[(u32, u32, &str)]| {
        for &(account, key_index, seed) in want {
            assert_eq!(slip28::leansphincs160_seed(m, account, key_index), h32(seed), "account {account}, key {key_index}");
        }
    };
    let identifier = |m: &Node| hex::encode(&m.child(b"SLIP-0021").child(b"Wallet identifier").key());

    // 24 words, entropy of 32 zero bytes
    let m = slip28::phrase_master(&[0; 32]).unwrap();
    assert_eq!(phrase::to_phrase(&[0; 32]).join(" "), ABANDON_24);
    seeds(&m, &[
        (0, 0, "780ad1491a2735664ceddb6077a3eb46a974ee8a07fa17b8beb7f1a763182e2a"),
        (0, 1, "d9233eb2b9b39442805f58ae1a3fda0e0b6c3dd59a1e6ffe672a256042350fa7"),
        (1, 0, "e22e75d755a50e813c11f6c82f3b37742dec3bf85ac0233540ab20a70de85f4b"),
        (10, 123_456_789, "cebf46248d459bca83512c3d2e469515a51a6d27fc3d527dcad035343bfc716b"),
        (u32::MAX, u32::MAX, "e2a5490f3dc9880a524437ca289ad3dc051c83365baa9e84ed73b817d0a6ec66"),
    ]);
    assert_eq!(identifier(&m), "e43d47b63f0cb7fb507998e51df20a4d2651aa75ab45ad3a39b0008e9f6eefa8");

    // 24 words, entropy of 32 bytes 0x7f
    let entropy = phrase::to_seed(LEGAL_24).unwrap();
    assert_eq!(entropy, [0x7f; 32]);
    let m = slip28::phrase_master(&entropy).unwrap();
    seeds(&m, &[
        (0, 0, "d962bdb5625faf998bc2ba56cfe5817b9cf90fb70f0df807f079058ac473dddc"),
        (3, 2, "1ad63473998bff5cd709c1bed999559a3bd1e7a1d234d7e455eca8442f15aede"),
    ]);
    assert_eq!(identifier(&m), "8b52bc25630b75c062acf5411a38ac57ff6662d1a3d3295e86524a40c4d8665d");

    // 12 words, entropy of 16 zero bytes
    let m = slip28::phrase_master_12(&[0; 16]).unwrap();
    assert_eq!(phrase::to_phrase_12(&[0; 16]).join(" "), ABANDON_12);
    seeds(&m, &[
        (0, 0, "e7da1d4a8e52f882dbf22798b4429a7bb12e132b3ac2aeb75cf99fff38dda5b2"),
        (0, 1, "73ea7d6aec9e9a0e6f67d1a5a7582e8d15497d9c55f554b24715f275f607345f"),
        (1, 0, "7105c79b5eee0873597d1cd8a98e5fea172ce32577543d534e263f872ba0d1f6"),
        (10, 123_456_789, "3c3d39ddd8028e34f1c91540f1c6ffbb7322658e97921d997726e72d50763391"),
        (u32::MAX, u32::MAX, "2ad36d06672e55f2487a2d0dd612468e6448601c32f27b7d9a88be74b10b36e8"),
    ]);
    assert_eq!(identifier(&m), "1058bfd7e72b1e6ad54761594c91e5e0bda9c71b58d963acc9accbd478b3e522");
    assert_eq!(
        hex::encode(&slip28::leansphincs160_key(&m, 0, 0).unwrap().public_key()),
        "32739e24f8ba03f5f453928a68d6af0acc5c61aea218d4d804df2f5d3816a27301e56f800cab9b4f"
    );

    // 12 words that are not zeros: the second phrase of the ERC's vectors
    let entropy = phrase::to_seed_12(ALL_12).unwrap();
    let m = slip28::phrase_master_12(&entropy).unwrap();
    seeds(&m, &[
        (0, 0, "0ded0f54a797dfefacbde97900618c2635b3a933065701dbff3f26228c3d4d77"),
        (0, 1, "686ea22ce541b20a8eadbf36804c860098ee4e654e5067d83a57e235dbd2b940"),
        (1, 0, "d74ce3be567892efe89795047419fa2478019436711bdefdcea5b558880df193"),
        (10, 123_456_789, "b61825d701952e851e41c89f78d2c4085da49b0becfccbef63fe4afb705216bf"),
        (u32::MAX, u32::MAX, "b3a64e19ab484d15854bac6093db1f470273621e1579831354e2076725f3d8cd"),
    ]);
    assert_eq!(identifier(&m), "7db4931ea708c5af93da68700464a525eb7c92bb08183aaf9b5a9ff4d1e02030");
}

/// The first key of a wallet, from its words: the seeds are those of a few lines of Python over
/// `hmac` and `hashlib`, which also give the ERC's own value for the default key.
#[test]
fn the_first_key_of_a_wallet() {
    use winterlock_core::derive::erc8499::{Derivation, KEY_TYPE_F};
    assert_eq!((slip28::ACCOUNT_TYPE, slip28::LEANSPHINCS_F), ("winterlock.eth/safe-v1", KEY_TYPE_F));
    let long = slip28::phrase_master(&[0; 32]).unwrap();
    let short = slip28::phrase_master_12(&[0; 16]).unwrap();
    for (m, account, key_index, seed) in [
        (&long, 0, 0, "d5c5e3074ec68edce7987905c7dd27140319a0f693a7825a113da63656759769"),
        (&long, 0, 1, "ef9d24a6e219905ec01751efb681a813a3344be91256ceebc225cfcf08c17598"),
        (&long, 1, 0, "28e214c6bb45913db7993ad6b7b2efda9e7bc978932b001e8908f1d575dbabfc"),
        (&short, 0, 0, "bb9cc1a3cb5c1c72fd996c6f077cdb9f3beb61cea81b04fed69d95e2e21ea5c5"),
        (&short, 0, 1, "86809435cd44c67c6950fe52195ff17d0287f9f4cbd5e5ca72ccca541eae31af"),
        (&short, 1, 0, "377b99cc7900daccfa9e981781ac92d1c079fb588ce9e4a13792a055fa4aefff"),
    ] {
        assert_eq!(slip28::manager_seed(m, account, key_index), h32(seed), "account {account}, key {key_index}");
        // the labels pass the ERC's rule, and the checked path is the same
        let pair = slip28::key_pair(m, account, slip28::ACCOUNT_TYPE, slip28::LEANSPHINCS_F, key_index).unwrap();
        assert_eq!(slip28::input_key(&pair, SEED).unwrap(), h32(seed));
    }
    // the recorded derivation gives key 0 of account 0, and nothing else has this path
    let d = Derivation::Slip28;
    assert_eq!(Derivation::from_id(d.id()).unwrap(), d);
    let key = d.phrase_key(&[0; 32]).unwrap().public_key();
    assert_eq!(key, slip28::manager_key(&long, 0, 0).unwrap().public_key());
    assert_eq!(d.phrase_key_12(&[0; 16]).unwrap().public_key(), slip28::manager_key(&short, 0, 0).unwrap().public_key());
    for older in [Derivation::Direct, Derivation::Evm] {
        assert_ne!(older.phrase_key(&[0; 32]).unwrap().public_key(), key);
    }
    assert!(d.phrase_root(&[0; 32]).is_err() && d.phrase_root_12(&[0; 16]).is_err() && d.device_root(&[0; 32]).is_err());
}
