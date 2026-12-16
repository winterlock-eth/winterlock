use super::*;
use crate::{flat_create, flat_identity, flat_release, flat_reserve, flat_review_request};
use winterlock_core::leansphincs_f;

// Independent viem CREATE2 + formal/flat-owner/receipts.mjs reconstruction
// and core-wasm FlatManagerKey, using the rehearsal's public 0x55 fixture.
// The digests follow FlatOwner.configureDigest and editDigest for DEADLINE.
const PUBLIC: Word = h32("4642e6158201ec0ec52e4df2b6ea5528d9d0390859f7dd6181aa5561543ba7f5");
const OWNER: Address = h20("2EC70510731c1cb02457F410Eae5CB96B96770a6");
const PLAN: Word = h32("39f51c9c3ca10a2cc3e4918c9ecfba08809d084cbb0f55edfaa630c997354666");
const STAMP: Word = h32("2c9b005c3b9578a97e2e34274bfa90bdd548a43f53a4f974cd515eb4e135049c");
const INSTALLED: Word = h32("916cbcc45cf27609e0dd01d494c0576b0945e5dfd641402742550a69e0edccea");
const NOW: u64 = 1_900_000_000;
const DEADLINE: u64 = 1_900_003_600;
const CONFIGURE: Word = h32("547c20b36f4ac0e9babdb81672ff0669d5a6e07375a13a9fc9029b5d614a5ab2");
const GRANT: Word = h32("d2e699277136f6587878f5821a8c7f069d97940b9f80f43ed8de20585c3c495f");
const REGISTRATION: &str = "0xd634e0dabc11c97784ee01a5d9737178a2b8a4d1c7212739c431cd5c3c4139c1";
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
