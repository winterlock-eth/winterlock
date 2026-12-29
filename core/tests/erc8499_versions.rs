//! Compatibility checks for #129 against published drafts and synthetic Winterlock examples.
#![cfg(feature = "hbkd")]

mod common;

use common::{arr, bytes, load, str_};
use sha2::{Digest, Sha256};
use winterlock_core::abi::create2;
use winterlock_core::flat_owner::{Context, tree_seeds};
use winterlock_core::derive::erc8499::{self as d, Derivation, EVM_LABEL};
use winterlock_core::hbkd::SubRoot;
use winterlock_core::{hbkd, hex, keccak::keccak256};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

const VECTORS: &str = include_str!("vectors/erc8499_versions.json");
const PATHS: [(Derivation, &str); 2] = [(Derivation::Direct, "direct"), (Derivation::Evm, "subroot")];
const EXAMPLE: &str = "example.org/stateless/v1";

#[test]
fn persisted_derivations_are_exact() {
    let v = load(VECTORS);
    assert_eq!(Derivation::Direct.id(), format!("erc8499:{}:direct", str_(&v["direct"]["commit"])));
    assert_eq!(Derivation::Evm.id(), format!("erc8499:{}:slip44:60", str_(&v["subroot"]["pr2370"]["commit"])));
    for (path, name) in PATHS {
        assert_eq!(Derivation::from_id(path.id()).unwrap(), path);
        assert!(Derivation::from_id(name).is_err());
    }
    for bad in ["", "slip44:60", &Derivation::Evm.id().replace(":60", ":1"), &format!("{} ", Derivation::Direct.id())] {
        assert!(Derivation::from_id(bad).is_err());
    }
}

#[test]
fn both_drafts_match_their_published_vectors() {
    let v = load(VECTORS);
    let twelve = "legal winner thank year wave sausage worth useful legal winner thank yellow";
    let roots = [
        hbkd::winterlock_root(&[0; 32], "").unwrap(),
        hbkd::winterlock_root(&[0; 32], "TREZOR").unwrap(),
        hbkd::root(&hbkd::bip39_seed(&twelve.split_whitespace().collect::<Vec<_>>(), "TREZOR").unwrap()).unwrap(),
        d::device_root(&std::array::from_fn(|i| i as u8 + 32)),
    ];
    let context = std::array::from_fn(|i| i as u8);
    for (version, name) in PATHS {
        let suite = &v[name];
        for (i, root) in roots.iter().enumerate() {
            let k = match version {
                Derivation::Direct => *root,
                Derivation::Evm => *SubRoot::from_root(root, EVM_LABEL).unwrap().as_bytes(),
                Derivation::Slip28 => unreachable!("not one of the two drafts"),
            };
            let case = &suite["cases"][i];
            if version == Derivation::Evm {
                assert_eq!(k, arr(&case["sub-root slip44:60"]));
            }
            let (n, key) = if i == 3 { (u32::MAX, "max account") } else { (0, "account 0") };
            assert_eq!(
                hbkd::stateless_seed(&k, EXAMPLE, 32, n).unwrap(),
                bytes(&case[format!("stateless, {key}")])
            );
            assert_eq!(
                hbkd::stateful_seed(&k, "example.org/one-time/v1", 32, &context, &[0xa5; 32], n).unwrap(),
                bytes(&case[format!("stateful, {key}")])
            );
            assert_eq!(
                hbkd::app_secret(&k, "example.app.gas", 32, n).unwrap(),
                bytes(&case[format!("app secret, {key}")])
            );
            if n == 0 {
                assert_eq!(
                    hbkd::stateless_seed(&k, EXAMPLE, 32, 1).unwrap(),
                    bytes(&case["stateless, account 1"])
                );
            }
            if i == 0 {
                assert_eq!(
                    hbkd::app_secret(&k, "example.app.gas", 48, 0).unwrap(),
                    bytes(&case["app secret, L = 48"])
                );
            }
        }
        // The core derives seeds only. Use the published full public key for the
        // fingerprint, checking its PK.seed component against our derivation.
        let k = version.phrase_root(&[0; 32]).unwrap();
        let slh = suite["slh"].as_array().unwrap();
        assert_eq!(slh.len(), 4);
        for case in slh {
            let seeds = hbkd::slh_dsa_seeds(&k, str_(&case["key type"]), 0).unwrap();
            let public = bytes(&case["public key"]);
            assert_eq!(seeds.seed(), bytes(&case["seed"]));
            assert_eq!(public.len(), 2 * seeds.n());
            assert_eq!(seeds.pk_seed(), &public[..seeds.n()]);
        }
        assert_eq!(slh[0]["key type"], "SLH-DSA-SHA2-128s");
        let digest = Sha256::digest(bytes(&slh[0]["public key"]));
        assert_eq!(hex::encode(&digest[..4]), suite["fingerprint"]);
    }
}

#[test]
fn label_namespace_and_depth() {
    let root = d::phrase_root(&[0; 32]).unwrap();
    let evm = SubRoot::from_root(&root, EVM_LABEL).unwrap();
    for (k, expected) in [
        (
            SubRoot::from_root(&root, "slip44:0").unwrap(),
            "9b495b151b34d458eb93a7bf3d1461f8a7f97b9ea52e3f2da6ba86bc4b33b541",
        ),
        (
            evm.child("example.org/signer/v1").unwrap(),
            "1e3d4aabb236fe071f5d270297f496c407167e0e3c77282dd1179b3294ef1eca",
        ),
    ] {
        assert_eq!(hex::encode(&hbkd::stateless_seed(k.as_bytes(), EXAMPLE, 32, 0).unwrap()), expected);
        assert!(k.child(EVM_LABEL).is_err());
    }
    for bad in [
        "",
        "ethereum",
        "/x",
        "example.org/a b",
        "a/é",
        "a/\n",
        "slip44:",
        "slip44:060",
        "slip44:+60",
        "slip44:0x3c",
        "slip44:2147483648",
        &format!("a/{}", "x".repeat(254)),
    ] {
        assert!(SubRoot::from_root(&root, bad).is_err(), "{bad:?}");
    }
    assert!(SubRoot::from_root(&root, "slip44:2147483647").is_ok());
    assert!(SubRoot::from_root(&root, &format!("a/{}", "x".repeat(253))).is_ok());
    assert!(evm.child(EVM_LABEL).is_err());
    assert!(evm.child("slip44:0").is_err());
}

#[test]
fn same_evm_identity_separate_tree_contexts_and_creation_inputs() {
    let v = load(VECTORS);
    let random = d::device_root(&[7; 32]);
    let mut variants = Vec::new();
    for (version, name) in PATHS {
        let w = &v[name]["winterlock"];
        let key = version.phrase_key_12(&[0; 16]).unwrap().public_key();
        assert_eq!(key, arr(&w["key"]));
        let manifest = load(include_str!("../../contracts/flat-owner.json"));
        let deployer = arr(&manifest["deployer"]);
        let salt = arr(&manifest["member"]["salt"]);
        let prefix = bytes(&manifest["member"]["initCodePrefix"]);
        let init = [prefix.as_slice(), &key].concat();
        let owner = create2(&deployer, &salt, &keccak256(&init));
        assert_eq!(owner, arr(&w["owner"]));
        let other_salt = create2(&deployer, &[0x33; 32], &keccak256(&init));
        let other_factory = create2(&[0x44; 20], &salt, &keccak256(&init));
        variants.extend([owner, other_salt, other_factory]);

        let device = version.device_root(&[7; 32]).unwrap();
        assert_eq!(d::stateless_f_key(&device).unwrap().public_key(), arr(&w["device"]));
        let mut contexts = Vec::new();
        for chain in [1, 10, 42161] {
            let issuer = Context { chain, owner, plan: [0x11; 32], row: 1, stamp: [0x55; 32] };
            let (public, tree) = tree_seeds(&device, &issuer, 2, &[0x22; 20], 0, 10, &[0xa5; 32]).unwrap();
            let expected = &w[chain.to_string()];
            let ctx = arr(&expected["context"]);
            assert_eq!(tree, d::tree_secret_seed_in(&device, &ctx, 10, &[0xa5; 32]).unwrap());
            assert_eq!(public, arr(&expected["public"]));
            assert_eq!(tree, arr(&expected["tree"]));
            assert!(!contexts.contains(&ctx));
            contexts.push(ctx);
            // Vary only the sub-root, holding the owner and context constant.
            if version == Derivation::Evm {
                assert_ne!(tree, d::tree_secret_seed_in(&random, &ctx, 10, &[0xa5; 32]).unwrap());
            }
        }
    }
    variants.sort_unstable();
    variants.dedup();
    assert_eq!(variants.len(), 6);
}

#[test]
fn manager_keys_of_24_and_12_words() {
    let v = load(VECTORS);
    let manifest = load(include_str!("../../contracts/flat-owner.json"));
    let deployer = arr(&manifest["deployer"]);
    let salt = arr(&manifest["member"]["salt"]);
    let prefix = bytes(&manifest["member"]["initCodePrefix"]);
    let mut keys = Vec::new();
    for (version, name) in PATHS {
        let w = &v[name]["winterlock"];
        for case in w["managers"].as_array().unwrap() {
            let seed = bytes(&case["entropy"]);
            let (root, key) = match seed.len() {
                32 => {
                    let seed = seed.try_into().unwrap();
                    (version.phrase_root(&seed).unwrap(), version.phrase_key(&seed).unwrap())
                }
                16 => {
                    let seed = seed.try_into().unwrap();
                    (version.phrase_root_12(&seed).unwrap(), version.phrase_key_12(&seed).unwrap())
                }
                n => panic!("{n} bytes"),
            };
            assert_eq!(d::stateless_f_key_seed(&root).unwrap(), arr(&case["f_seed"]));
            let key = key.public_key();
            assert_eq!(key, arr(&case["key"]));
            assert_eq!(create2(&deployer, &salt, &keccak256(&[prefix.as_slice(), &key].concat())), arr(&case["owner"]));
            keys.push(key);
        }
        // the 12-word case above is the member of the vectors' other examples
        assert_eq!(w["managers"][0]["key"], w["key"]);
    }
    assert_eq!(keys.len(), 6);
    keys.sort_unstable();
    keys.dedup();
    assert_eq!(keys.len(), 6);
}

#[test]
fn legacy_member_type_and_gas_follow_the_same_path() {
    let v = load(VECTORS);
    for (version, name) in PATHS {
        let w = &v[name]["winterlock"];
        let phrase = version.phrase_root(&[0; 32]).unwrap();
        let device = version.device_root(&[7; 32]).unwrap();
        assert_eq!(d::gas_key(&phrase).unwrap(), arr(&w["gas"]));
        assert_eq!(d::stateless_key_seed(&phrase).unwrap(), arr(&w["member_b10_seed"]));
        assert_eq!(d::stateless_key_seed(&device).unwrap(), arr(&w["device_b10_seed"]));
    }
}

// Recovery policy model, after validating original owner and key history.
// Return a borrow of the existing record. Selection cannot create an empty
// wallet, copy or alter log state, or decide that a device may resume signing.
#[derive(Debug, PartialEq)]
struct Record {
    version: Derivation,
    original_owner: [u8; 20],
    used_leaves: Vec<u64>,
}

#[derive(Debug, PartialEq)]
enum Stop {
    UnknownVersion,
    NoMatch,
    Ambiguous,
}

fn identify<'a>(tag: Option<&str>, owner: Option<[u8; 20]>, verified: &'a [Record]) -> Result<&'a Record, Stop> {
    let version = tag.map(Derivation::from_id).transpose().map_err(|_| Stop::UnknownVersion)?;
    let mut matching = verified
        .iter()
        .filter(|r| version.is_none_or(|v| v == r.version) && owner.is_none_or(|o| o == r.original_owner));
    let only = matching.next().ok_or(Stop::NoMatch)?;
    if matching.next().is_some() {
        return Err(Stop::Ambiguous);
    }
    Ok(only)
}

#[test]
fn recovery_requires_one_verified_identity_and_keeps_its_state() {
    let v = load(VECTORS);
    let old = arr(&v["direct"]["winterlock"]["owner"]);
    let new = arr(&v["subroot"]["winterlock"]["owner"]);
    let records = [
        Record {
            version: Derivation::Direct,
            original_owner: old,
            used_leaves: vec![0, 3, 5],
        },
        Record {
            version: Derivation::Evm,
            original_owner: new,
            used_leaves: vec![2],
        },
    ];
    let legacy = identify(None, None, &records[..1]).unwrap();
    assert!(std::ptr::eq(legacy, &records[0]));
    assert_eq!(legacy.used_leaves, [0, 3, 5]);
    assert_eq!(identify(None, None, &records), Err(Stop::Ambiguous));
    assert_eq!(identify(None, Some(old), &records), Ok(legacy));
    assert_eq!(identify(Some(Derivation::Evm.id()), Some(new), &records), Ok(&records[1]));
    assert_eq!(identify(Some(Derivation::Evm.id()), Some(old), &records), Err(Stop::NoMatch));
    assert_eq!(identify(Some("unknown"), Some(old), &records), Err(Stop::UnknownVersion));
    assert_eq!(identify(None, None, &[]), Err(Stop::NoMatch));
}
