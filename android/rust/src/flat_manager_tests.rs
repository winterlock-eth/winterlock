use super::*;
use crate::{flat_create, flat_identity, flat_release, flat_reserve, flat_review_request};
use winterlock_core::leansphincs_f;

// Independent viem CREATE2 + formal/flat-owner/receipts.mjs reconstruction
// and core-wasm FlatManagerKey, using the rehearsal's public 0x55 fixture.
// The digests follow FlatOwner.configureDigest and editDigest for DEADLINE.
const PUBLIC: Word = h32("f62339ba6ce8ed5e122563fcbf43969397145e53f52f7c02d36840871b2e92b8");
const OWNER: Address = h20("d8ec7d09dD50193555D1f34b335dd82A240C711b");
const PLAN: Word = h32("f0d50caec74ffb63e0ce66410277de3ef2e61ce954232f51a4db0bccc8ba848e");
const STAMP: Word = h32("387a3bb4dc043cd37dad9c6f64dceef09b9aa4664d1373fe696d51308ea951ed");
const INSTALLED: Word = h32("8dfd63518a5bcb66ae67c995f599a01bf817d451bdd70d8b61b2130fb81e706d");
const NOW: u64 = 1_900_000_000;
const DEADLINE: u64 = 1_900_003_600;
const CONFIGURE: Word = h32("0402eab59d5ed7f6d1809a96c1e3ad87914e86eaa5b422caf3365e134feef9c1");
const GRANT: Word = h32("b5e4dfe6045b86fde32f29807556e0d5f0b7d79c9314848a1ce45cb01d5729c9");
const REGISTRATION: &str = "0xa9c20c7db20d9fc3f2e9ac3487a3a7b5d2b20e4bf07fbbec36e8290a13edb2f1";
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
    let hot = manager_review(PUBLIC.to_vec(), vec![], request('H', &MATERIAL), NOW).unwrap();
    let cold = manager_review(
        PUBLIC.to_vec(),
        MATERIAL.to_vec(),
        request('C', &MATERIAL).to_uppercase(),
        NOW,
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
        assert_eq!(d.deadline, DEADLINE);
    }
}

#[test]
fn the_phone_clock_sets_the_deadline() {
    assert_eq!(DEADLINE_WINDOW, 3600);
    let review = |now| manager_review(PUBLIC.to_vec(), vec![], request('H', &MATERIAL), now);
    for now in [0, 1, NOW, u64::MAX - DEADLINE_WINDOW] {
        assert_eq!(review(now).unwrap().deadline, now + DEADLINE_WINDOW);
    }
    // Every second of the deadline changes both digests.
    let later = review(NOW + 1).unwrap();
    assert_eq!(later.deadline, DEADLINE + 1);
    assert_ne!(later.records[..32], CONFIGURE);
    assert_ne!(later.records[32..], GRANT);
    assert_eq!(later.registration, REGISTRATION);
    assert!(review(u64::MAX - DEADLINE_WINDOW + 1).is_err());
    assert!(review(u64::MAX).is_err());
}

#[test]
fn cold_registration_binds_only_the_prepared_tree_and_safe() {
    let fresh = flat_create((0..48).collect()).unwrap();
    let tree = flat_identity(fresh.clone()).unwrap();
    let d = manager_review(PUBLIC.to_vec(), tree.clone(), request('C', &tree), NOW).unwrap();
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
    let reject =
        |text| assert!(manager_review(PUBLIC.to_vec(), MATERIAL.to_vec(), text, NOW).is_err());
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
    assert!(manager_review(PUBLIC.to_vec(), vec![], cold.clone(), NOW).is_err());
    assert!(manager_review(PUBLIC.to_vec(), vec![1; 32], cold.clone(), NOW).is_err());
    assert!(manager_review(vec![1; 32], vec![], hot, NOW).is_err());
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
    let records = [CONFIGURE, GRANT].concat();
    let sign =
        |records: &[u8], at| manager_sign(seed.clone(), vec![], hot.clone(), records.into(), at);
    assert!(sign(&[GRANT, CONFIGURE].concat(), DEADLINE).is_err());
    // The records bind the deadline. Signing refuses any other one.
    for other in [0, DEADLINE - 1, DEADLINE + 1, DEADLINE + 3600, u64::MAX] {
        assert!(sign(&records, other).is_err());
    }
    let proof = sign(&records, DEADLINE).unwrap();
    assert_eq!(proof.len(), 9328);
    let (a, rest) = proof.split_at(SIG_BYTES);
    let (b, deadline) = rest.split_at(SIG_BYTES);
    assert_eq!(deadline, [0, 0, 0, 0, 0x71, 0x3f, 0xc1, 0x10]);
    assert_eq!(deadline, DEADLINE.to_be_bytes());
    assert!(leansphincs_f::verify(&PUBLIC, &CONFIGURE, a));
    assert!(leansphincs_f::verify(&PUBLIC, &GRANT, b));
    // A retry with the recorded deadline returns the same reply.
    assert_eq!(sign(&records, DEADLINE).unwrap(), proof);
    // A later review signs its own later deadline instead.
    let later = manager_review(PUBLIC.to_vec(), vec![], hot.clone(), NOW + 60).unwrap();
    assert!(sign(&later.records, DEADLINE).is_err());
    let moved = sign(&later.records, later.deadline).unwrap();
    assert_eq!(moved[2 * SIG_BYTES..], (DEADLINE + 60).to_be_bytes());
    let (configure, signed) = (later.records[..32].try_into().unwrap(), &moved[..SIG_BYTES]);
    assert!(leansphincs_f::verify(&PUBLIC, &configure, signed));
}
