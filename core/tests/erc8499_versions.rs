//! Offline compatibility check for #129. Candidate derivation exists only in
//! this integration test. Inputs are published test phrases and synthetic bytes.
#![cfg(feature = "hbkd")]

mod common;

use common::{arr, bytes, load, str_};
use sha2::{Digest, Sha256};
use winterlock_core::abi::create2;
use winterlock_core::admin::{self, KeyRef};
use winterlock_core::admin_owner::{TreePlace, tree_place_digest};
use winterlock_core::derive::erc8499::{self as d, Root};
use winterlock_core::{hbkd, hex, keccak::keccak256};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

const VECTORS: &str = include_str!("vectors/erc8499_versions.json");
const EVM: &str = "slip44:60";
const EXAMPLE: &str = "example.org/stateless/v1";

// Carry depth because the draft forbids a second chain label anywhere below a sub-root.
enum Parent {
    Root(Root),
    Child(Root),
}

impl Parent {
    fn child(&self, label: &str) -> Option<Root> {
        if !(1..=255).contains(&label.len()) || !label.bytes().all(|b| b.is_ascii_graphic()) {
            return None;
        }
        let parent = match self {
            Self::Root(k) | Self::Child(k) => k,
        };
        if !label.split_once('/').is_some_and(|(definer, _)| !definer.is_empty()) {
            let digits = label.strip_prefix("slip44:")?;
            let n = digits.parse::<u32>().ok()?;
            if !matches!(self, Self::Root(_)) || n >= (1 << 31) || digits != n.to_string() {
                return None;
            }
        }
        let mut info = vec![4, 0, 64, label.len() as u8];
        info.extend_from_slice(label.as_bytes());
        let mut out = [0; 64];
        hbkd::hkdf_expand_into(parent, &info, &mut out).unwrap();
        Some(out)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Version {
    Direct,
    Subroot,
}

impl Version {
    fn evm(self, root: Root) -> Root {
        match self {
            Self::Direct => root,
            Self::Subroot => Parent::Root(root).child(EVM).unwrap(),
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Direct => "direct",
            Self::Subroot => "subroot",
        }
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
    for version in [Version::Direct, Version::Subroot] {
        let suite = &v[version.name()];
        for (i, root) in roots.iter().enumerate() {
            let k = version.evm(*root);
            let case = &suite["cases"][i];
            if version == Version::Subroot {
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
        let k = version.evm(roots[0]);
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
    let root = Parent::Root(d::phrase_root(&[0; 32]).unwrap());
    let evm = Parent::Child(root.child(EVM).unwrap());
    for (parent, label, expected) in [
        (
            &root,
            "slip44:0",
            "9b495b151b34d458eb93a7bf3d1461f8a7f97b9ea52e3f2da6ba86bc4b33b541",
        ),
        (
            &evm,
            "example.org/signer/v1",
            "1e3d4aabb236fe071f5d270297f496c407167e0e3c77282dd1179b3294ef1eca",
        ),
    ] {
        let k = parent.child(label).unwrap();
        assert_eq!(hex::encode(&hbkd::stateless_seed(&k, EXAMPLE, 32, 0).unwrap()), expected);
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
        assert!(root.child(bad).is_none(), "{bad:?}");
    }
    assert!(root.child("slip44:2147483647").is_some());
    assert!(root.child(&format!("a/{}", "x".repeat(253))).is_some());
    assert!(evm.child(EVM).is_none());
    assert!(evm.child("slip44:0").is_none());
}

#[test]
fn same_evm_identity_separate_tree_contexts_and_creation_inputs() {
    let v = load(VECTORS);
    let phrase = d::phrase_root_12(&[0; 16]).unwrap();
    let random = d::device_root(&[7; 32]);
    let mut variants = Vec::new();
    for version in [Version::Direct, Version::Subroot] {
        let w = &v[version.name()]["winterlock"];
        let key = d::stateless_f_key(&version.evm(phrase)).unwrap();
        let k = KeyRef::f(key.public_key());
        assert_eq!(k.key, arr(&w["key"]));
        let owner = admin::owner_address(&k).unwrap();
        assert_eq!(owner, arr(&w["owner"]));
        if version == Version::Direct {
            assert_eq!(admin::admin_key(&[0; 16]).unwrap().public_key(), k.key);
        }
        let predict = |first, code| {
            create2(
                &admin::DEPLOYER,
                &admin::OWNER_SALT,
                &keccak256(&admin::owner_init_code(&first, &code)),
            )
        };
        let verifier_only = predict(KeyRef { verifier: [0x33; 20], ..k }, admin::OWNER_CODE);
        let implementation_only = predict(k, [0x44; 20]);
        assert_eq!(verifier_only, arr(&w["verifier_only"]));
        assert_eq!(implementation_only, arr(&w["implementation_only"]));
        variants.extend([owner, verifier_only, implementation_only]);

        let device = version.evm(random);
        assert_eq!(d::stateless_f_key(&device).unwrap().public_key(), arr(&w["device"]));
        let mut contexts = Vec::new();
        for chain in [1, 10, 42161] {
            let at = TreePlace {
                chain,
                owner,
                safe: [0x22; 20],
                slot: 1,
                setting: 1,
                start: 0,
            };
            let ctx = tree_place_digest(&at);
            let tree = d::tree_secret_seed_in(&device, &ctx, 10, &[0xa5; 32]).unwrap();
            let expected = &w[chain.to_string()];
            assert_eq!(ctx, arr(&expected["context"]));
            assert_eq!(tree, arr(&expected["tree"]));
            assert!(!contexts.contains(&ctx));
            contexts.push(ctx);
            // Vary only the sub-root, holding the owner and context constant.
            if version == Version::Subroot {
                assert_ne!(tree, d::tree_secret_seed_in(&random, &ctx, 10, &[0xa5; 32]).unwrap());
            }
        }
    }
    variants.sort_unstable();
    variants.dedup();
    assert_eq!(variants.len(), 6);
}

// Recovery policy model, after validating original owner and key history.
// Return a borrow of the existing record. Selection cannot create an empty
// wallet, copy or alter log state, or decide that a device may resume signing.
#[derive(Debug, PartialEq)]
struct Record {
    version: Version,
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
    let version = match tag {
        None => None,
        Some("direct") => Some(Version::Direct),
        Some("subroot") => Some(Version::Subroot),
        Some(_) => return Err(Stop::UnknownVersion),
    };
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
            version: Version::Direct,
            original_owner: old,
            used_leaves: vec![0, 3, 5],
        },
        Record {
            version: Version::Subroot,
            original_owner: new,
            used_leaves: vec![2],
        },
    ];
    let legacy = identify(None, None, &records[..1]).unwrap();
    assert!(std::ptr::eq(legacy, &records[0]));
    assert_eq!(legacy.used_leaves, [0, 3, 5]);
    assert_eq!(identify(None, None, &records), Err(Stop::Ambiguous));
    assert_eq!(identify(None, Some(old), &records), Ok(legacy));
    assert_eq!(identify(Some("subroot"), Some(new), &records), Ok(&records[1]));
    assert_eq!(identify(Some("subroot"), Some(old), &records), Err(Stop::NoMatch));
    assert_eq!(identify(Some("unknown"), Some(old), &records), Err(Stop::UnknownVersion));
    assert_eq!(identify(None, None, &[]), Err(Stop::NoMatch));
}
