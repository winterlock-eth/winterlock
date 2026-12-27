//! The experimental leanSPHINCS:160-v1 signer against upstream's Python reference signer, byte for
//! byte: the vectors of signer/tools/leansphincs160_vectors.py, upstream's ten valid vectors, and
//! the proofs the contracts' tests use (contracts/script/leansphincs160-vectors.py made them with
//! the same reference signer). Runs natively and under Node (WebAssembly). The test of the
//! automated profile is native only and not run by default: its key takes about eight minutes of
//! processor time.

mod common;

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

use common::*;
use serde_json::Value;
use winterlock_core::keccak::keccak256;
use winterlock_core::leansphincs160::{self as l, Key, Profile};
use winterlock_core::{Error, hex, leansphincs, leansphincs_f};

const LEVEL: u32 = l::DEFAULT_KEPT_LEVEL;

/// The key of a seed, standard profile, stored from the default level.
fn key(seed: &Value) -> Key {
    Key::new(&arr(seed), Profile::Standard, LEVEL).unwrap()
}

/// The key signs `m` as the reference signer did, and the signature's parts are the vector's.
fn check_signature(key: &Key, m: &[u8; 40], s: &Value) {
    let sig = key.sign(m).unwrap();
    assert_eq!(sig.len(), l::SIG_BYTES);
    assert_eq!(hex::encode0x(&sig), str_(&s["sig"]), "{}", s["label"]);
    assert!(l::verify(&key.public_key(), m, &sig));
    if s["tries"].is_null() {
        return;
    }
    assert_eq!(key.grind_range(m, 0, l::ATTEMPTS), Some(uint(&s["tries"]) - 1));
    let counters: Vec<u64> = s["counters"].as_array().unwrap().iter().map(uint).collect();
    assert_eq!(l::signature_counters(&sig).unwrap().map(|c| c as u64).to_vec(), counters);
    let (index, indices) = l::digest(&sig[..20].try_into().unwrap(), &key.public_key(), m);
    assert_eq!(index as u64, uint(&s["index"]));
    let fors: Vec<u64> = s["fors_indices"].as_array().unwrap().iter().map(uint).collect();
    assert_eq!(indices.map(|x| x as u64).to_vec(), fors);
    // the top leaf is a kept one
    assert!(index >> 10 < 1 << key.profile().b());
}

/// `x` cut or filled with zero bytes to `n` bytes.
fn resized(x: &[u8], n: usize) -> Vec<u8> {
    let mut v = x.to_vec();
    v.resize(n, 0);
    v
}

#[test]
fn constants() {
    assert_eq!((l::NB, l::PK_BYTES, l::MSG_BYTES, l::SIG_BYTES, l::PROOF_BYTES), (20, 40, 40, 6772, 6812));
    assert_eq!((l::K, l::A, l::V, l::W, l::TARGET, l::LAYERS), (17, 10, 40, 16, 375, [5, 5, 20]));
    assert_eq!(l::ATTEMPTS, 1 << 32);
    assert_eq!((Profile::Standard.b(), Profile::Standard.limit(), l::STANDARD_LIMIT), (10, 130_687, 130_687));
    assert_eq!((Profile::Automated.b(), Profile::Automated.limit(), l::AUTOMATED_LIMIT), (20, 33_981_680, 33_981_680));
}

#[test]
fn keys_and_signatures() {
    let v = load(LEANSPHINCS160);
    assert_eq!((str_(&v["scheme"]), str_(&v["profile"]), uint(&v["b"])), ("leanSPHINCS:160-v1", "standard", 10));
    let keys = v["keys"].as_array().unwrap();
    assert_eq!(keys.len(), 5);
    assert_eq!(arr::<32>(&keys[0]["seed"]), [0u8; 32]);
    assert_eq!(arr::<32>(&keys[1]["seed"]), [0xFFu8; 32]);
    let mut signatures = 0;
    for c in keys {
        let key = key(&c["seed"]);
        assert_eq!(hex::encode0x(&key.public_key()), str_(&c["pk"]), "{}", c["label"]);
        assert_eq!(key.public_key()[..20], key.p());
        assert_eq!(key.public_key()[20..], key.root());
        // the stored level of the kept part of the top tree is the reference signer's
        assert_eq!((key.profile(), key.kept_level(), key.kept_nodes().len()), (Profile::Standard, 1, 512));
        assert_eq!(key.kept_nodes_bytes().len(), 10_240);
        assert_eq!(keccak256(&key.kept_nodes_bytes()), arr::<32>(&c["kept"][LEVEL as usize]));
        for s in c["signatures"].as_array().unwrap() {
            let m: [u8; 40] = arr(&s["message"]);
            check_signature(&key, &m, s);
            // the last ten surrogates of the signature are the key's
            let sig = bytes(&s["sig"]);
            assert_eq!(sig[sig.len() - 200..], bytes(&c["surrogates"])[..]);
            signatures += 1;
        }
    }
    assert_eq!(signatures, 20);
}

/// The level a signer stores changes neither the key nor a signature: only what a signature
/// computes anew. And the split of making a key: the kept nodes in two ranges, joined.
#[test]
fn every_kept_level_gives_the_same_bytes() {
    let v = load(LEANSPHINCS160);
    let c = &v["keys"][2];
    let seed: [u8; 32] = arr(&c["seed"]);
    let s = &c["signatures"][1];
    let m: [u8; 40] = arr(&s["message"]);
    for level in [0, 2, 3, 9, 10] {
        let plan = l::plan(&seed, Profile::Standard, level).unwrap();
        assert_eq!((plan.profile, plan.level, plan.count), (Profile::Standard, level, 1 << (10 - level)));
        let mut ns = vec![[0u8; 20]; plan.count as usize];
        let cut = plan.count as usize / 3;
        let (a, b) = ns.split_at_mut(cut);
        l::nodes(&plan.p, &seed, level, cut as u32, b);
        l::nodes(&plan.p, &seed, level, 0, a);
        assert_eq!(keccak256(&ns.concat()), arr::<32>(&c["kept"][level as usize]), "level {level}");
        let key = Key::from_nodes(&seed, Profile::Standard, level, ns.clone()).unwrap();
        assert_eq!(hex::encode0x(&key.public_key()), str_(&c["pk"]), "level {level}");
        assert_eq!((key.kept_level(), key.kept_nodes()), (level, &ns[..]));
        assert_eq!(key.p(), plan.p);
        assert_eq!(hex::encode0x(&key.sign(&m).unwrap()), str_(&s["sig"]), "level {level}");
    }
    assert!(Key::new(&seed, Profile::Standard, 11).is_err());
    assert!(l::plan(&seed, Profile::Standard, 11).is_err());
    assert!(l::plan(&seed, Profile::Automated, 21).is_err());
    // the profile is part of the key: another P for the same seed
    assert_ne!(l::plan(&seed, Profile::Automated, 20).unwrap().p, l::plan(&seed, Profile::Standard, 10).unwrap().p);
}

/// The signature of `m` at candidate `i` with the FORS trees and the one-time keys each made in two
/// parts, split at `trees` and `leaves`.
fn in_parts(key: &Key, m: &[u8; 40], i: u64, trees: usize, leaves: usize) -> Vec<u8> {
    let n = key.leaves_per_signature();
    let mut fors = key.fors_part(m, i, 0..trees).unwrap();
    let rest = key.fors_part(m, i, trees..l::K).unwrap();
    assert_eq!((fors.len(), rest.len()), (trees * l::FORS_PART, (l::K - trees) * l::FORS_PART));
    fors.extend(rest);
    let mut ns = key.leaves_part(m, i, 0..leaves).unwrap();
    ns.extend(key.leaves_part(m, i, leaves..n).unwrap());
    assert_eq!(ns.len(), n);
    key.finish(m, i, &fors, ns).unwrap()
}

/// A signature made in parts is the reference signer's and `sign`'s, byte for byte: every key and
/// signature of the vectors, with another split each time, also where one side is empty.
#[test]
fn a_signature_in_parts() {
    assert_eq!(l::FORS_PART, 240);
    let v = load(LEANSPHINCS160);
    let splits = [(0, 0), (17, 66), (9, 33), (1, 65), (16, 1), (8, 32), (17, 3), (5, 64)];
    let mut n = 0;
    for c in v["keys"].as_array().unwrap() {
        let key = key(&c["seed"]);
        assert_eq!(key.leaves_per_signature(), 66);
        for s in c["signatures"].as_array().unwrap() {
            let m: [u8; 40] = arr(&s["message"]);
            let i = key.grind_range(&m, 0, l::ATTEMPTS).unwrap();
            let (trees, leaves) = splits[n % splits.len()];
            let sig = in_parts(&key, &m, i, trees, leaves);
            assert_eq!(hex::encode0x(&sig), str_(&s["sig"]), "{} split at {trees}, {leaves}", s["label"]);
            assert_eq!(sig, key.sign(&m).unwrap());
            n += 1;
        }
    }
    assert_eq!(n, 20);
    // every split of the FORS trees, and a part in the middle
    let c = &v["keys"][2];
    let key = key(&c["seed"]);
    let m: [u8; 40] = arr(&c["signatures"][1]["message"]);
    let i = key.grind_range(&m, 0, l::ATTEMPTS).unwrap();
    let all = key.fors_part(&m, i, 0..l::K).unwrap();
    for cut in 0..=l::K {
        let two = [key.fors_part(&m, i, 0..cut).unwrap(), key.fors_part(&m, i, cut..l::K).unwrap()].concat();
        assert_eq!(two, all, "split at {cut}");
        assert!(key.fors_part(&m, i, cut..cut).unwrap().is_empty());
    }
    assert_eq!(key.fors_part(&m, i, 4..7).unwrap(), all[4 * 240..7 * 240]);
}

/// The level a signer stores changes how many one-time keys the parts are, and no byte.
#[test]
fn parts_at_every_kept_level() {
    let v = load(LEANSPHINCS160);
    let c = &v["keys"][4];
    let seed: [u8; 32] = arr(&c["seed"]);
    for (level, n) in [(0, 65), (1, 66), (2, 68), (3, 72), (10, 1088)] {
        let key = Key::new(&seed, Profile::Standard, level).unwrap();
        assert_eq!(key.leaves_per_signature(), n);
        let s = &c["signatures"][level as usize % 4];
        let m: [u8; 40] = arr(&s["message"]);
        let i = key.grind_range(&m, 0, l::ATTEMPTS).unwrap();
        assert_eq!(hex::encode0x(&in_parts(&key, &m, i, 11, n / 2)), str_(&s["sig"]), "level {level}");
    }
}

/// The hash input of node `i` at height `z` of FORS tree 0, under hypertree leaf `index`: P, the
/// address and `x`.
fn fors_input(p: &[u8], index: u32, z: u32, i: u32, x: &[u8]) -> Vec<u8> {
    let tree = (index as u64 >> 5).to_be_bytes();
    let (keypair, z, i) = ((index & 31).to_be_bytes(), z.to_be_bytes(), i.to_be_bytes());
    [p, &[0], &tree, &[3], &keypair, &z, &i, x].concat()
}

/// What the parts refuse, and what a wrong part of the right length gives: mostly no signature,
/// but not always. The last cases are why `finish` takes only what the key's own parts returned.
#[test]
fn wrong_parts() {
    let v = load(LEANSPHINCS160);
    let c = &v["keys"][3];
    let key = key(&c["seed"]);
    let pk = key.public_key();
    let m: [u8; 40] = arr(&c["signatures"][2]["message"]);
    let i = key.grind_range(&m, 0, l::ATTEMPTS).unwrap();
    let n = key.leaves_per_signature();
    let (fors, ns) = (key.fors_part(&m, i, 0..l::K).unwrap(), key.leaves_part(&m, i, 0..n).unwrap());
    let good = key.finish(&m, i, &fors, ns.clone()).unwrap();
    assert_eq!(hex::encode0x(&good), str_(&c["signatures"][2]["sig"]));
    // ranges past the end or the wrong way round, and lengths
    for (start, end) in [(0, l::K + 1), (l::K + 1, l::K + 1), (3, 2)] {
        assert!(key.fors_part(&m, i, start..end).is_err(), "{start}..{end}");
    }
    for (start, end) in [(0, n + 1), (n + 1, n + 1), (3, 2)] {
        assert!(key.leaves_part(&m, i, start..end).is_err(), "{start}..{end}");
    }
    assert!(key.finish(&m, i, &fors[..fors.len() - 240], ns.clone()).is_err());
    assert!(key.finish(&m, i, &fors[1..], ns.clone()).is_err());
    assert!(key.finish(&m, i, &[&fors[..], &[0]].concat(), ns.clone()).is_err());
    assert!(key.finish(&m, i, &fors, ns[1..].to_vec()).is_err());
    // a changed byte in an opened secret, a path or a root of the FORS parts
    for at in [0, 20, 219, 220, 239, 8 * 240 + 100, 16 * 240, fors.len() - 1] {
        let mut bad = fors.clone();
        bad[at] ^= 1;
        assert!(!l::verify(&pk, &m, &key.finish(&m, i, &bad, ns.clone()).unwrap()), "FORS byte {at}");
    }
    // two trees in the wrong order
    let swapped = [&fors[240..480], &fors[..240], &fors[480..]].concat();
    assert!(!l::verify(&pk, &m, &key.finish(&m, i, &swapped, ns.clone()).unwrap()));
    // a changed one-time key. The top tree's do not hash to the kept node. A lower tree's gives no
    // signature if it is the signing one. If it is another, the path and the root above it are
    // wrong in the same way: the signature verifies and is not the right one
    let (index, indices) = l::digest(&good[..20].try_into().unwrap(), &pk, &m);
    let signing = [index as usize & 31, 32 + (index as usize >> 5 & 31)];
    for j in 0..n {
        let mut bad = ns.clone();
        bad[j][7] ^= 0x10;
        match key.finish(&m, i, &fors, bad) {
            Ok(sig) => assert!(j < 64 && sig != good && l::verify(&pk, &m, &sig) != signing.contains(&j), "key {j}"),
            Err(e) => assert_eq!((j >= 64, e), (true, Error::SelfCheck("a kept node of the stateless key"))),
        }
    }
    // the same in a FORS tree: a changed path node, here the highest, and the root that fits it
    let mut bad = fors.clone();
    bad[219] ^= 1;
    let mut opened = keccak256(&fors_input(&pk[..20], index, 0, indices[0] as u32, &bad[..20]));
    for z in 1..=10u32 {
        let (mine, sibling) = (&opened[..20], &bad[20 * z as usize..][..20]);
        let two = if indices[0] >> (z - 1) & 1 == 0 { [mine, sibling].concat() } else { [sibling, mine].concat() };
        opened = keccak256(&fors_input(&pk[..20], index, z, indices[0] as u32 >> z, &two));
    }
    assert!(!l::verify(&pk, &m, &key.finish(&m, i, &bad, ns.clone()).unwrap()));
    bad[220..240].copy_from_slice(&opened[..20]);
    let sig = key.finish(&m, i, &bad, ns.clone()).unwrap();
    assert!(sig != good && l::verify(&pk, &m, &sig));
    // a candidate that does not hit, and one past the last: every part refuses it
    for miss in [i + 1, l::ATTEMPTS, u64::MAX] {
        assert_eq!(key.grind_range(&m, miss, 1), None);
        assert!(key.fors_part(&m, miss, 0..1).is_err());
        assert!(key.leaves_part(&m, miss, 0..1).is_err());
        assert!(key.finish(&m, miss, &fors, ns.clone()).is_err());
    }
    // the next candidate that hits: the parts of the first one do not fit it, and its own parts
    // give a second signature of the message, which `sign` never makes
    let next = key.grind_range(&m, i + 1, l::ATTEMPTS).unwrap();
    match key.finish(&m, next, &fors, ns.clone()) {
        Ok(sig) => assert!(!l::verify(&pk, &m, &sig)),
        Err(e) => assert_eq!(e, Error::SelfCheck("a kept node of the stateless key")),
    }
    let second = in_parts(&key, &m, next, 8, 30);
    assert!(l::verify(&pk, &m, &second) && second != good);
}

/// Making a key over two cores: its kept nodes in two halves at the same time (natively), as the
/// board makes them, and the same key from them.
#[test]
fn a_key_from_two_halves() {
    let v = load(LEANSPHINCS160);
    let c = &v["keys"][1];
    let seed: [u8; 32] = arr(&c["seed"]);
    let plan = l::plan(&seed, Profile::Standard, LEVEL).unwrap();
    let mut ns = vec![[0u8; 20]; plan.count as usize];
    let half = ns.len() / 2;
    let (a, b) = ns.split_at_mut(half);
    let mut here = || l::nodes(&plan.p, &seed, LEVEL, 0, a);
    let mut there = || l::nodes(&plan.p, &seed, LEVEL, half as u32, b);
    two_cores(&mut here, &mut there);
    let key = Key::from_nodes(&seed, Profile::Standard, LEVEL, ns).unwrap();
    assert_eq!(hex::encode0x(&key.public_key()), str_(&c["pk"]));
    let one = Key::new(&seed, Profile::Standard, LEVEL).unwrap();
    assert_eq!((key.public_key(), key.kept_nodes()), (one.public_key(), one.kept_nodes()));
    let s = &c["signatures"][0];
    check_signature(&key, &arr(&s["message"]), s);
}

/// What a wrong cache does: another public key, and no signature.
#[test]
fn wrong_kept_nodes() {
    let v = load(LEANSPHINCS160);
    let c = &v["keys"][3];
    let seed: [u8; 32] = arr(&c["seed"]);
    let good = key(&c["seed"]);
    let m: [u8; 40] = arr(&c["signatures"][0]["message"]);
    assert!(Key::from_nodes(&seed, Profile::Standard, LEVEL, vec![[0; 20]; 511]).is_err());
    assert!(Key::from_nodes(&seed, Profile::Standard, LEVEL, vec![[0; 20]; 1024]).is_err());
    let again = Key::from_nodes(&seed, Profile::Standard, LEVEL, good.kept_nodes().to_vec()).unwrap();
    assert_eq!(again.public_key(), good.public_key());
    check_signature(&again, &m, &c["signatures"][0]);
    let wrong: Vec<[u8; 20]> = good.kept_nodes().iter().map(|n| n.map(|x| !x)).collect();
    let bad = Key::from_nodes(&seed, Profile::Standard, LEVEL, wrong).unwrap();
    assert_ne!(bad.public_key(), good.public_key());
    assert_eq!(bad.sign(&m), Err(Error::SelfCheck("a kept node of the stateless key")));
    assert_eq!(bad.member_proof(&[7; 32]), Err(Error::SelfCheck("a kept node of the stateless key")));
    // the nodes of another seed's key
    let other = Key::from_nodes(&[9; 32], Profile::Standard, LEVEL, good.kept_nodes().to_vec()).unwrap();
    assert_ne!(other.public_key(), good.public_key());
    assert_eq!(other.sign(&m), Err(Error::SelfCheck("a kept node of the stateless key")));
}

/// The automated profile (b = 20) against the reference signer: one key and two signatures. The
/// key is 2^20 one-time keys, about 644 million permutations, so this test is not run by default:
/// `cargo test --test leansphincs160_vectors -- --ignored`, about eight minutes of processor time.
/// It computes the kept nodes of level 5 in ranges on all cores, as a platform would, and signs
/// from them.
#[cfg(not(target_arch = "wasm32"))]
#[test]
#[ignore = "the key of the automated profile is 2^20 one-time keys: about eight minutes of processor time"]
fn automated_profile() {
    let v = load(LEANSPHINCS160_AUTOMATED);
    assert_eq!((str_(&v["scheme"]), str_(&v["profile"]), uint(&v["b"])), ("leanSPHINCS:160-v1", "automated", 20));
    assert_eq!(v["keys"].as_array().unwrap().len(), 1);
    let c = &v["keys"][0];
    let seed: [u8; 32] = arr(&c["seed"]);
    // every leaf of the top tree is kept: 21 levels and no surrogates
    assert_eq!((c["kept"].as_array().unwrap().len(), str_(&c["surrogates"])), (21, "0x"));
    let level = 5;
    let plan = l::plan(&seed, Profile::Automated, level).unwrap();
    assert_eq!(plan.count, 1 << 15);
    let mut ns = vec![[0u8; 20]; plan.count as usize];
    let per = ns.len().div_ceil(std::thread::available_parallelism().map_or(1, |n| n.get()));
    std::thread::scope(|scope| {
        for (i, part) in ns.chunks_mut(per).enumerate() {
            let (p, seed) = (&plan.p, &seed);
            scope.spawn(move || l::nodes(p, seed, level, (i * per) as u32, part));
        }
    });
    assert_eq!(keccak256(&ns.concat()), arr::<32>(&c["kept"][level as usize]));
    let key = Key::from_nodes(&seed, Profile::Automated, level, ns).unwrap();
    assert_eq!(hex::encode0x(&key.public_key()), str_(&c["pk"]));
    assert_eq!((key.profile(), key.kept_level(), key.kept_nodes().len()), (Profile::Automated, level, 1 << 15));
    let signatures = c["signatures"].as_array().unwrap();
    assert_eq!(signatures.len(), 2);
    for s in signatures {
        // no search for the randomizer: the first one is taken
        assert_eq!(uint(&s["tries"]), 1);
        check_signature(&key, &arr(&s["message"]), s);
    }
}

#[test]
fn upstream_vectors_verify() {
    let v = load(L160_UPSTREAM);
    assert_eq!(str_(&v["commit"]), "395169fc92c7c378aa7f39ef9c06af38a2ace67c");
    let vs = v["vectors"].as_array().unwrap();
    assert_eq!(vs.len(), 10);
    for c in vs {
        let (pk, m, sig) = (bytes(&c["pk"]), bytes(&c["message"]), bytes(&c["sig"]));
        assert!(l::verify(&pk, &m, &sig), "{}", c["label"]);
        // not the member's form: these messages end in eight bytes that are not zero
        let digest: [u8; 32] = m[..32].try_into().unwrap();
        assert_ne!(l::message(&digest)[..], m[..]);
        let proof = l::proof(&pk[..].try_into().unwrap(), &sig).unwrap();
        assert!(!l::verify_proof(&keccak256(&pk), &digest, &proof), "{}", c["label"]);
    }
    // a valid vector of upstream's older 18-byte set: other lengths, refused
    let old = &v["eighteen"];
    let (pk, m, sig) = (bytes(&old["pk"]), bytes(&old["message"]), bytes(&old["sig"]));
    assert_eq!((pk.len(), m.len(), sig.len()), (36, 36, 5646));
    assert!(!l::verify(&pk, &m, &sig));
}

/// Every bit of the key and of the message, bits all over the signature, and wrong lengths.
#[test]
fn refuses_changes() {
    let v = load(L160_UPSTREAM);
    for c in [&v["vectors"][0], &v["vectors"][6]] {
        let (pk, m, sig) = (bytes(&c["pk"]), bytes(&c["message"]), bytes(&c["sig"]));
        assert!(l::verify(&pk, &m, &sig));
        for bit in 0..320 {
            let mut bad = pk.clone();
            bad[bit / 8] ^= 1 << (bit % 8);
            assert!(!l::verify(&bad, &m, &sig), "key bit {bit}");
            let mut bad = m.clone();
            bad[bit / 8] ^= 1 << (bit % 8);
            assert!(!l::verify(&pk, &bad, &sig), "message bit {bit}");
        }
        // every seventh byte of the signature, each bit in turn, and its two ends
        for pos in (0..sig.len()).step_by(7).chain([sig.len() - 1]) {
            let mut bad = sig.clone();
            bad[pos] ^= 1 << (pos % 8);
            assert!(!l::verify(&pk, &m, &bad), "signature byte {pos}");
        }
        // the first and the last byte of each part: R, a FORS opening, and each layer's counter,
        // chain values and path
        let mut at = 20 + 17 * 220;
        let mut parts = vec![0, 19, 20, 20 + 219, at - 1];
        for height in [5, 5, 20] {
            parts.extend([at, at + 3, at + 4, at + 4 + 799, at + 804, at + 804 + 20 * height - 1]);
            at += 804 + 20 * height;
        }
        assert_eq!(at, sig.len());
        for pos in parts {
            for bit in [1u8, 0x80] {
                let mut bad = sig.clone();
                bad[pos] ^= bit;
                assert!(!l::verify(&pk, &m, &bad), "signature byte {pos}");
            }
        }
        // wrong lengths
        for n in [0, 1, 20, 32, 39, 41, 80] {
            assert!(!l::verify(&resized(&pk, n), &m, &sig), "key of {n} bytes");
            assert!(!l::verify(&pk, &resized(&m, n), &sig), "message of {n} bytes");
        }
        for n in [0, 1, 6771, 6773, 6812, 13_544] {
            let other = resized(&sig, n);
            assert!(!l::verify(&pk, &m, &other), "signature of {n} bytes");
            assert_eq!(l::signature_counters(&other), None);
            assert!(l::proof(&pk[..].try_into().unwrap(), &other).is_err());
        }
        // the key's halves the other way round, and the other key types
        let swapped = [&pk[20..], &pk[..20]].concat();
        assert!(!l::verify(&swapped, &m, &sig));
        assert!(!l::verify(&pk, &m, &vec![0u8; l::SIG_BYTES]));
        assert!(!l::verify(&pk, &m, &vec![0u8; leansphincs::SIG_BYTES]));
        assert!(!l::verify(&pk, &m, &vec![0u8; leansphincs_f::SIG_BYTES]));
    }
    // two of upstream's vectors share a key: the signature of one message is not one of the other
    let (a, b) = (&v["vectors"][0], &v["vectors"][1]);
    assert_eq!(a["pk"], b["pk"]);
    assert!(!l::verify(&bytes(&a["pk"]), &bytes(&a["message"]), &bytes(&b["sig"])));
}

/// The member's form against the contracts' adapter fixture: key material keccak256(pk), message
/// digest ‖ 0^8, proof pk ‖ signature. The signer makes the fixture's proofs from its seeds and
/// digests.
#[test]
fn adapter_fixture() {
    let v = load(L160_ADAPTER);
    let vs = v["vectors"].as_array().unwrap();
    assert_eq!(vs.len(), 4);
    for c in vs {
        let key = key(&c["seed"]);
        let pk = key.public_key();
        assert_eq!(hex::encode0x(&pk), str_(&c["pk"]), "{}", c["label"]);
        let digest: [u8; 32] = arr(&c["digest"]);
        let m = l::message(&digest);
        assert_eq!((&m[..32], &m[32..]), (&digest[..], &[0u8; 8][..]));
        check_signature(&key, &m, c);
        let proof = key.member_proof(&digest).unwrap();
        assert_eq!(proof.len(), l::PROOF_BYTES);
        assert_eq!(hex::encode0x(&proof), format!("{}{}", str_(&c["pk"]), &str_(&c["sig"])[2..]), "{}", c["label"]);
        assert_eq!(proof, l::proof(&pk, &bytes(&c["sig"])).unwrap());
        let material = l::key_material(&pk);
        assert_eq!(material, keccak256(&bytes(&c["pk"])));
        assert!(l::verify_proof(&material, &digest, &proof));
        // what the adapter refuses: another digest, other key material, another length, a changed key
        let mut other = digest;
        other[31] ^= 1;
        assert!(!l::verify_proof(&material, &other, &proof));
        let mut wrong = material;
        wrong[0] ^= 0x80;
        assert!(!l::verify_proof(&wrong, &digest, &proof));
        assert!(!l::verify_proof(&material, &digest, &proof[..proof.len() - 1]));
        assert!(!l::verify_proof(&material, &digest, &[&proof[..], &[0]].concat()));
        assert!(!l::verify_proof(&material, &digest, &proof[40..]));
        let mut changed = proof.clone();
        changed[39] ^= 1;
        assert!(!l::verify_proof(&material, &digest, &changed));
        assert!(!l::verify_proof(&keccak256(&changed[..40]), &digest, &changed));
    }
    // a message whose tail is not zero: the signer makes the fixture's signature, the verifier
    // takes it, and it is no proof of the digest
    let tails = v["tail"].as_array().unwrap();
    assert_eq!(tails.len(), 1);
    let c = &tails[0];
    let key = key(&c["seed"]);
    let m: [u8; 40] = arr(&c["message"]);
    assert_ne!(m[32..], [0u8; 8]);
    check_signature(&key, &m, c);
    let digest: [u8; 32] = m[..32].try_into().unwrap();
    let proof = l::proof(&key.public_key(), &bytes(&c["sig"])).unwrap();
    assert!(!l::verify_proof(&l::key_material(&key.public_key()), &digest, &proof));
}

/// The proofs of the contracts' tests on local Safes (the rehearsal and the exit to Safe's
/// signer): the signer makes each of them from the fixture's seed and digest.
#[test]
fn rehearsal_and_exit_fixtures() {
    for (fixture, count) in [(L160_REHEARSAL, 10), (L160_EXIT, 10)] {
        let v = load(fixture);
        let keys: Vec<(&String, Key)> = v["keys"]
            .as_object()
            .unwrap()
            .iter()
            .map(|(name, c)| {
                let key = key(&c["seed"]);
                assert_eq!(hex::encode0x(&key.public_key()), str_(&c["pk"]), "{name}");
                (name, key)
            })
            .collect();
        let signatures = v["signatures"].as_array().unwrap();
        assert_eq!(signatures.len(), count);
        for s in signatures {
            let label = str_(&s["label"]);
            let (_, key) = keys.iter().find(|(name, _)| label.split('/').next() == Some(name.as_str())).unwrap();
            let digest: [u8; 32] = arr(&s["digest"]);
            let proof = key.member_proof(&digest).unwrap();
            assert_eq!(hex::encode0x(&proof[40..]), str_(&s["sig"]), "{label}");
            assert_eq!(proof[..40], key.public_key());
        }
    }
}
