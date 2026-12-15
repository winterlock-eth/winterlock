use super::*;
use crate::{flat_create, flat_identity, flat_release, flat_reserve, flat_review_request};
use winterlock_core::leansphincs_f;

// Independent viem CREATE2 + formal/flat-owner/receipts.mjs reconstruction
// and core-wasm FlatManagerKey, using the rehearsal's public 0x55 fixture.
const PUBLIC: Word = h32("4642e6158201ec0ec52e4df2b6ea5528d9d0390859f7dd6181aa5561543ba7f5");
const OWNER: Address = h20("726B66c8830f81E02E8d7e16006701B10423f4Ea");
const PLAN: Word = h32("39f51c9c3ca10a2cc3e4918c9ecfba08809d084cbb0f55edfaa630c997354666");
const STAMP: Word = h32("d521c2230eaf4d05637b7ef001604ca570722071b564b87cf1dcc7bdb6a48ae0");
const INSTALLED: Word = h32("bff1be94da89edad3c16da967c20748456927b56b9af766317e6cd84dad7c69d");
const CONFIGURE: Word = h32("548dc5b441724b29e4f20fc3854f07726d2f062b2bebb08633fa122dc2cdcc96");
const GRANT: Word = h32("25b2a1543f74186876fa6dfd391526a2346bf74e3f236b266aec29a9ddc91149");
const REGISTRATION: &str = "0x15267a7207d3425ccc142b97673e32c9ce917cad68cd6ac22097409b85b9e162";
const MATERIAL: Word = [0xcc; 32];
const SAFE: Address = [0xbb; 20];

fn request(mode: char, tree: &[u8]) -> String {
    let root = [word_u64(31337), word_address(&OWNER), PLAN, ZERO, STAMP];
    format!(
        "WLF2:P:{mode}:{}:{}:{}:{}",
        hex::encode(&PUBLIC),
        hex::encode(root.as_flattened()),
        hex::encode(&SAFE),
        hex::encode(tree)
    )
}

#[test]
fn pins_match_the_local_only_manifest() {
    let json: serde_json::Value = serde_json::from_str(MANIFEST).unwrap();
    let decode = |v: &serde_json::Value| hex::decode(v.as_str().unwrap()).unwrap();
    assert_eq!(json["status"], "local-only");
    assert_eq!(decode(&json["deployer"]), DEPLOYER);
    assert_eq!(decode(&json["member"]["salt"]), SALT);
    assert_eq!(decode(&json["profiles"]["d6"]["id"]), D6);
    assert_eq!(decode(&json["profiles"]["leanSphincsF"]["id"]), MANAGER);
    assert_eq!(
        keccak256(&decode(&json["member"]["initCodePrefix"])),
        PREFIX_HASH
    );
    let example = &json["member"]["example"];
    assert_eq!(
        member(&decode(&example["material"]).try_into().unwrap())
            .unwrap()
            .as_slice(),
        decode(&example["address"])
    );
}

#[test]
fn registration_and_digests_match_for_either_custody_mode() {
    let hot = manager_review(PUBLIC.to_vec(), vec![], request('H', &MATERIAL)).unwrap();
    let cold = manager_review(
        PUBLIC.to_vec(),
        MATERIAL.to_vec(),
        request('C', &MATERIAL).to_uppercase(),
    )
    .unwrap();
    assert!(!hot.cold && hot.binding.is_empty());
    assert!(cold.cold && cold.binding.starts_with("WLF1:B:"));
    assert_eq!(cold.binding.len(), 433);
    assert!(cold.binding.contains(&hex::encode(&INSTALLED)));
    for d in [hot, cold] {
        assert_eq!(d.owner, checksummed(&OWNER));
        assert_eq!(d.safe, checksummed(&SAFE));
        assert_eq!(d.material, hex::encode0x(&MATERIAL));
        assert_eq!(d.registration, REGISTRATION);
        assert_eq!(d.records, [CONFIGURE, GRANT].concat());
    }
}

#[test]
fn cold_registration_binds_only_the_prepared_tree_and_safe() {
    let fresh = flat_create((0..48).collect()).unwrap();
    let tree = flat_identity(fresh.clone()).unwrap();
    let d = manager_review(PUBLIC.to_vec(), tree.clone(), request('C', &tree)).unwrap();
    let bound = flat_reserve(fresh, d.binding.clone()).unwrap();
    let released = flat_release(bound.clone(), d.binding.clone()).unwrap();
    assert_eq!(d.registration, hex::encode0x(&released));
    let mut tx = [0u8; 221];
    tx[..20].fill(0xdd);
    tx[51] = 1;
    let pay = format!(
        "{}:0:{}",
        d.binding.replace("WLF1:B:", "WLF1:T:"),
        hex::encode(&tx)
    );
    assert_eq!(
        flat_review_request(bound.clone(), pay.clone())
            .unwrap()
            .fingerprint,
        d.registration
    );
    assert!(
        flat_review_request(
            bound.clone(),
            pay.replace(&hex::encode(&SAFE), &hex::encode(&[0x11; 20]))
        )
        .is_err()
    );
    assert!(
        flat_review_request(
            bound,
            pay.replacen(&hex::encode(&tree), &hex::encode(&MATERIAL), 1)
        )
        .is_err()
    );
}

#[test]
fn reject_altered_context_or_mode_before_approval() {
    let cold = request('C', &MATERIAL);
    let hot = request('H', &MATERIAL);
    let reject = |text| assert!(manager_review(PUBLIC.to_vec(), MATERIAL.to_vec(), text).is_err());
    reject(hot.clone());
    reject(cold.replace(":C:", ":X:"));
    reject(cold.replace("WLF2", "WLF1"));
    reject(cold.replace("WLF2:P:", "WLF2:T:"));
    // Neither a reset operation nor a different plan with the same manager
    // can be reviewed as the initial configuration and grant.
    reject(cold.replace("WLF2:P:", "WLF2:R:"));
    for era in [2, u64::MAX] {
        let next = hash(&[word_u64(era), ZERO, MANAGER, PUBLIC]);
        let redirected = cold.replace(&hex::encode(&PLAN), &hex::encode(&next));
        assert_ne!(redirected, cold);
        reject(redirected);
    }
    reject(format!("{cold} "));
    reject(request('C', &ZERO));
    reject(cold.replace(&hex::encode(&SAFE), &hex::encode(&OWNER)));
    reject(cold.replace(&hex::encode(&SAFE), &hex::encode(&[0; 20])));
    assert!(manager_review(PUBLIC.to_vec(), vec![], cold.clone()).is_err());
    assert!(manager_review(PUBLIC.to_vec(), vec![1; 32], cold.clone()).is_err());
    assert!(manager_review(vec![1; 32], vec![], hot).is_err());
    // Manager public material, each context word, and local tree.
    for offset in [9, 74, 138, 202, 266, 330, 436] {
        let mut bytes = cold.as_bytes().to_vec();
        bytes[offset] = if bytes[offset] == b'1' { b'0' } else { b'1' };
        reject(String::from_utf8(bytes).unwrap());
    }
}

#[test]
fn typed_proofs_require_exact_records_and_verify_in_order() {
    let seed = vec![0x55; 16];
    assert!(manager_public(vec![1; 15]).is_err());
    assert_eq!(manager_public(seed.clone()).unwrap(), PUBLIC);
    let hot = request('H', &MATERIAL);
    let wrong = [GRANT, CONFIGURE].concat();
    assert!(manager_sign(seed.clone(), vec![], hot.clone(), wrong).is_err());
    let proof = manager_sign(seed, vec![], hot, [CONFIGURE, GRANT].concat()).unwrap();
    assert_eq!(proof.len(), 9320);
    let (a, b) = proof.split_at(SIG_BYTES);
    assert!(leansphincs_f::verify(&PUBLIC, &CONFIGURE, a));
    assert!(leansphincs_f::verify(&PUBLIC, &GRANT, b));
}
