//! Flat owner statements signed by a leanSPHINCS:160-v1 key: `Context::sign_operation_160` and
//! `Context::sign_vote_160`. Experimental: tested, not proved. Runs natively and under Node
//! (WebAssembly).
//!
//! The first three tests use a made-up context, the one of tests/flat_owner.rs. The last test
//! takes the statements of the contracts' tests on local Safes
//! (contracts/test/flat/LeanSphincs160.t.sol and LeanSphincs160Exit.t.sol). Those tests record in
//! their fixtures what each digest is made of, and they give the fixtures' signatures, which
//! upstream's reference signer made, to the member and to the Safe. Here the same inputs must
//! give the same digests, proofs and envelopes, byte for byte.
//!
//! The keys are the fixtures' public test keys: never use them for anything else. The limits are
//! small and made up.

mod common;

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

use common::{L160_EXIT, L160_REHEARSAL, arr, bytes, load, str_};
use serde_json::Value;
use winterlock_core::abi::{word_address, word_u64 as w};
use winterlock_core::flat_owner::{Context, Vote};
use winterlock_core::leansphincs160::{self as l, Key, Profile};
use winterlock_core::leansphincs160_budget::replay;
use winterlock_core::safe::{self, SafeTx};
use winterlock_core::stateless::budget::{Budget, read};
use winterlock_core::{Error, U256};

const ROW: u128 = (1 << 96) + 3;
const SAFE: [u8; 20] = [0x22; 20];
const C: Context = Context { chain: 31337, owner: [0x11; 20], plan: [0x33; 32], row: ROW, stamp: [0x44; 32] };
const PROFILE: [u8; 32] = [0x66; 32];
const DEADLINE: u64 = 1_900_000_000;

const RECORD_FIRST: Error = Error::Invalid("flat owner: the digest is not in the key's records yet: record it first");
const SPENT: Error = Error::Invalid("flat owner: the key has given all its signatures");
const OTHER_KEY: Error = Error::Invalid("flat owner: acceptance is for a different key");

/// A key of a fixture, standard profile.
fn key(v: &Value, name: &str) -> Key {
    let key = Key::new(&arr(&v["keys"][name]["seed"]), Profile::Standard, l::DEFAULT_KEPT_LEVEL).unwrap();
    assert_eq!(key.public_key()[..], bytes(&v["keys"][name]["pk"])[..]);
    key
}

/// The exit test's device key.
fn device() -> Key {
    key(&load(L160_EXIT), "device")
}

/// The body of an edit or of a possession that installs the key with this material.
fn edit(material: [u8; 32]) -> Vec<u8> {
    let target = U256::from_u128(ROW + 1).0;
    [target, [0x55; 32], w(2), w(6), PROFILE, material, word_address(&SAFE), w(0), w(0), w(24), w(DEADLINE)].concat()
}

/// The body of a release or of an acceptance that names the key with this material as successor.
fn reset(material: [u8; 32]) -> Vec<u8> {
    [[0x55; 32], w(2), w(6), w(9), U256::from_u128(ROW + 1).0, PROFILE, material, w(DEADLINE)].concat()
}

fn transaction() -> SafeTx {
    SafeTx { to: [0x99; 20], value: U256::from_u64(300), data: vec![0xaa, 0xbb, 0xcc], nonce: U256::from_u64(8), ..Default::default() }
}

/// A budget whose records are these digests, the last one last.
fn recorded(limit: u64, digests: &[[u8; 32]]) -> Budget {
    replay(limit, &digests.concat()).unwrap()
}

/// A proof of possession (op 2) is the key's member proof of the operation's digest, and the
/// acceptance of a reset (op 5) follows the same rule: the body names this key's material, which
/// is keccak256 of its public key.
#[test]
fn possession_and_acceptance_by_a_160_key() {
    let key = device();
    let pk = key.public_key();
    let material = l::key_material(&pk);
    // the issuer's operation and the key's own: an edit and its possession, a release and its acceptance
    for (issue, own, body, other) in [(1, 2, edit(material), edit([4; 32])), (4, 5, reset(material), reset([4; 32]))] {
        let digest = C.operation_digest(own, &body).unwrap();
        let proof = C.sign_operation_160(&key, &recorded(3, &[digest]), own, &body).unwrap();
        assert_eq!(proof.len(), l::PROOF_BYTES);
        assert_eq!(proof, key.member_proof(&digest).unwrap());
        assert_eq!(proof[..l::PK_BYTES], pk);
        assert!(l::verify_proof(&material, &digest, &proof));
        // the same body under the issuer's operation has another digest
        let issued = C.operation_digest(issue, &body).unwrap();
        assert!(!l::verify_proof(&material, &issued, &proof));
        // a body that names another key's material is refused, with its digest recorded
        let foreign = C.operation_digest(own, &other).unwrap();
        assert_eq!(C.sign_operation_160(&key, &recorded(3, &[foreign]), own, &other), Err(OTHER_KEY));
        // the first 32 bytes of the public key are not the key's material
        let mut raw = body.clone();
        let at = if own == 2 { 5 * 32 } else { 6 * 32 };
        raw[at..at + 32].copy_from_slice(&pk[..32]);
        let digest = C.operation_digest(own, &raw).unwrap();
        assert_eq!(C.sign_operation_160(&key, &recorded(3, &[digest]), own, &raw), Err(OTHER_KEY));
        // as the issuer, the key signs a body that names any key
        let issued = C.operation_digest(issue, &other).unwrap();
        let proof = C.sign_operation_160(&key, &recorded(3, &[issued]), issue, &other).unwrap();
        assert!(l::verify_proof(&material, &issued, &proof));
    }
    // a body that the operation does not take: no digest, so no signature
    assert!(C.sign_operation_160(&key, &Budget::new(3), 6, &edit(material)).is_err());
    assert!(C.sign_operation_160(&key, &Budget::new(3), 2, &edit(material)[..351]).is_err());
}

/// A vote's envelope, part by part: the row, the selector, the Safe, the transaction's ten words or the
/// message's hash, the proof's length and the proof.
#[test]
fn a_vote_envelope() {
    let key = device();
    let pk = key.public_key();
    let tx = transaction();
    let message = [0x88u8; 32];
    for (vote, selector, payload) in [
        (Vote::Transaction(&tx), 0, tx.encode().to_vec()),
        (Vote::Message(&message), 2, safe::message_hash(&message).to_vec()),
    ] {
        let digest = C.vote_digest(&SAFE, &vote, 0).unwrap();
        let envelope = C.sign_vote_160(&key, &recorded(3, &[digest]), &SAFE, &vote).unwrap();
        assert_eq!(envelope.len(), 32 + 32 + 32 + payload.len() + 32 + l::PROOF_BYTES);
        let (row, rest) = envelope.split_at(32);
        let (kind, rest) = rest.split_at(32);
        let (account, rest) = rest.split_at(32);
        let (body, rest) = rest.split_at(payload.len());
        let (length, proof) = rest.split_at(32);
        assert_eq!(row, U256::from_u128(ROW).0);
        assert_eq!(kind, w(selector));
        assert_eq!(account[..12], [0; 12]);
        assert_eq!(account[12..], SAFE);
        assert_eq!(body, payload);
        assert_eq!(length, w(6812));
        assert_eq!(proof.len(), l::PROOF_BYTES);
        assert_eq!(proof[..l::PK_BYTES], pk);
        assert_eq!(proof, key.member_proof(&digest).unwrap());
        assert!(l::verify_proof(&l::key_material(&pk), &digest, proof));
        // no proof for the bare hash of the Safe, which Safe's own signer would take
        let bare = match vote {
            Vote::Transaction(t) => t.hash(C.chain, &SAFE),
            Vote::Message(m) => safe::safe_message_hash(C.chain, &SAFE, m),
        };
        assert_ne!(bare, digest);
        assert!(!l::verify_proof(&l::key_material(&pk), &bare, proof));
    }
    // no account, and no signature for it
    assert!(C.sign_vote_160(&key, &Budget::new(3), &[0; 20], &Vote::Transaction(&tx)).is_err());
}

/// The key signs only through its budget: a digest that is not the one recorded last gets an
/// error and no signature, the recorded digest signs again with the same bytes and no new record,
/// and at the limit every other digest is refused.
#[test]
fn only_through_the_budget() {
    let key = device();
    let body = edit(l::key_material(&key.public_key()));
    let digest = C.operation_digest(2, &body).unwrap();
    let tx = transaction();
    let vote = Vote::Transaction(&tx);
    let voted = C.vote_digest(&SAFE, &vote, 0).unwrap();

    // nothing recorded
    let mut b = Budget::new(2);
    assert_eq!(C.sign_operation_160(&key, &b, 2, &body), Err(RECORD_FIRST));
    assert_eq!(C.sign_vote_160(&key, &b, &SAFE, &vote), Err(RECORD_FIRST));
    // the digest recorded: it signs, and again with the same bytes and the same budget
    read(&mut b, &digest).unwrap();
    let first = C.sign_operation_160(&key, &b, 2, &body).unwrap();
    assert_eq!(C.sign_operation_160(&key, &b, 2, &body).unwrap(), first);
    assert_eq!(b, Budget { limit: 2, count: 1, last: Some(digest) });
    // another digest needs its own record
    assert_eq!(C.sign_vote_160(&key, &b, &SAFE, &vote), Err(RECORD_FIRST));
    read(&mut b, &voted).unwrap();
    let envelope = C.sign_vote_160(&key, &b, &SAFE, &vote).unwrap();
    assert_eq!(envelope[envelope.len() - l::PROOF_BYTES..], key.member_proof(&voted).unwrap()[..]);
    // the budget is at its limit: the digest recorded before the last one is refused, and so is a new one
    assert_eq!(b, Budget { limit: 2, count: 2, last: Some(voted) });
    assert_eq!(C.sign_operation_160(&key, &b, 2, &body), Err(SPENT));
    let message = Vote::Message(&[0x88; 32]);
    assert_eq!(C.sign_vote_160(&key, &b, &SAFE, &message), Err(SPENT));
    // the last digest still signs
    assert_eq!(C.sign_vote_160(&key, &b, &SAFE, &vote).unwrap(), envelope);
    // a budget that no records of this key give
    let above = Budget { limit: l::STANDARD_LIMIT + 1, count: 1, last: Some(digest) };
    assert!(C.sign_operation_160(&key, &above, 2, &body).is_err());
}

/// The statements of the contracts' tests, from the inputs those tests recorded: the context
/// (chain, member, plan hash, the signer's row and stamp), and the operation with its body or the
/// Safe with its transaction. `Context` makes the member's digest, and the key makes the proof
/// that the reference signer made, in the envelope that the Safe was given.
#[test]
fn the_statements_of_the_contracts_tests() {
    for (fixture, names, want) in [(L160_REHEARSAL, &["device", "manager"][..], (4, 4, 2)), (L160_EXIT, &["device"][..], (2, 6, 2))] {
        let v = load(fixture);
        // each key with its records: a digest is appended before the key signs it
        let mut keys: Vec<(&str, Key, Vec<u8>)> = names.iter().map(|&name| (name, key(&v, name), Vec::new())).collect();
        let signatures = v["signatures"].as_array().unwrap();
        let limit = signatures.len() as u64;
        let (mut operations, mut votes, mut bare) = (0, 0, 0);
        for s in signatures {
            let label = str_(&s["label"]);
            let (_, key, records) = keys.iter_mut().find(|(name, _, _)| label.split('/').next() == Some(*name)).expect(label);
            if s["context"].is_null() {
                // a Safe transaction hash itself, for Safe's own signer: no statement of the member
                assert!(label.contains("/safe-hash-") || label.contains("/payment-"), "{label}");
                bare += 1;
                continue;
            }
            let c = Context::decode(&bytes(&s["context"])).unwrap();
            assert_eq!(c.chain, 31337, "{label}");
            let digest: [u8; 32] = arr(&s["digest"]);
            let pk = key.public_key();
            let proof = [&pk[..], &bytes(&s["sig"])[..]].concat();
            assert_eq!(proof.len(), l::PROOF_BYTES);
            if !s["op"].is_null() {
                let (op, body) = (bytes(&s["op"]), bytes(&s["body"]));
                assert_eq!(op.len(), 1);
                assert_eq!(c.operation_digest(op[0], &body).unwrap(), digest, "{label}");
                assert_eq!(c.sign_operation_160(key, &replay(limit, records).unwrap(), op[0], &body), Err(RECORD_FIRST), "{label}");
                records.extend_from_slice(&digest);
                let made = c.sign_operation_160(key, &replay(limit, records).unwrap(), op[0], &body).unwrap();
                assert_eq!(made, proof, "{label}");
                if label.contains("/possession") {
                    assert_eq!((op[0], &body[5 * 32..6 * 32]), (2, &l::key_material(&pk)[..]), "{label}");
                }
                operations += 1;
            } else {
                let account: [u8; 20] = arr(&s["safe"]);
                let tx = safe::decode_tx(&bytes(&s["tx"])).unwrap();
                let vote = Vote::Transaction(&tx);
                assert_eq!(c.vote_digest(&account, &vote, 0).unwrap(), digest, "{label}");
                assert_eq!(c.sign_vote_160(key, &replay(limit, records).unwrap(), &account, &vote), Err(RECORD_FIRST), "{label}");
                records.extend_from_slice(&digest);
                let envelope = c.sign_vote_160(key, &replay(limit, records).unwrap(), &account, &vote).unwrap();
                let head = bytes(&s["head"]);
                assert_eq!(head.len(), 448);
                assert_eq!(envelope, [&head[..], &proof[..]].concat(), "{label}");
                // the swap of the exit test carries calldata, the payments none
                assert_eq!(tx.data.is_empty(), !label.contains("/swap-"), "{label}");
                votes += 1;
            }
            assert!(l::verify_proof(&l::key_material(&pk), &digest, &proof), "{label}");
        }
        assert_eq!((operations, votes, bare), want);
        // every statement of a key is one record of it
        assert_eq!(keys.iter().map(|(_, _, records)| records.len()).sum::<usize>(), 32 * (operations + votes));
    }
}
