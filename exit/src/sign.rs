//! The two things the keys sign, each only after its digest is in the key's records: the payment
//! key's vote on a Safe transaction, and the registration of the payment key at a member.

use winterlock_core::flat_owner::{Context, Vote};
use winterlock_core::leansphincs160_budget::DEVICE_LIMIT;
use winterlock_core::safe::SafeTx;
use winterlock_core::stateless::DEVICE_KEY_BUDGET;

use crate::abi::{self, Address, Word};
use crate::act::Registration;
use crate::keys::Keys;
use crate::records::Records;

/// The statements of a member: a grant by a manager, and a key's own proof that it holds its key.
const EDIT: u8 = 1;
const POSSESS: u8 = 2;

/// What the payment key signs to approve `tx` for `safe`: the member's `approvalDigest`.
pub fn vote_digest(context: &Context, safe: &Address, tx: &SafeTx) -> Result<Word, String> {
    context.vote_digest(safe, &Vote::Transaction(tx), 0).map_err(|e| e.to_string())
}

/// The member's part of the Safe's signatures for `tx`: the envelope of the payment key's vote.
/// The vote's digest is recorded for the key first.
pub fn vote(keys: &Keys, records: &Records, context: &Context, safe: &Address, tx: &SafeTx) -> Result<Vec<u8>, String> {
    let digest = vote_digest(context, safe, tx)?;
    let reserved = records.reserve(&keys.material(), DEVICE_LIMIT, &digest)?;
    context.sign_vote_160(&keys.pays, &reserved.budget, safe, &Vote::Transaction(tx)).map_err(|e| e.to_string())
}

/// What the manager's key and the payment key sign for a registration: the member's `editDigest`
/// without and with `possession`.
pub fn registration_digests(registration: &Registration) -> Result<(Word, Word), String> {
    let digest = |op| registration.context.operation_digest(op, &registration.body).map_err(|e| e.to_string());
    Ok((digest(EDIT)?, digest(POSSESS)?))
}

/// The call to the member that registers the payment key: `edit` with the manager's grant and the
/// key's own proof. Each digest is recorded for its key first.
pub fn registration(keys: &Keys, records: &Records, registration: &Registration) -> Result<Vec<u8>, String> {
    let r = registration;
    if r.key.material != keys.material() {
        return Err("The registration is for another key than these words' payment key.".into());
    }
    let (grant, possession) = registration_digests(r)?;
    // The first key has no budget argument in the core: its record is written here, and the
    // machine's decision is the same one.
    let granted = {
        let _reserved = records.reserve(&keys.manager.public_key(), DEVICE_KEY_BUDGET, &grant)?;
        r.context.sign_operation(&keys.manager, EDIT, &r.body).map_err(|e| e.to_string())?
    };
    let possessed = {
        let reserved = records.reserve(&keys.material(), DEVICE_LIMIT, &possession)?;
        r.context.sign_operation_160(&keys.pays, &reserved.budget, POSSESS, &r.body).map_err(|e| e.to_string())?
    };
    // The manager at row 0 is the one that is left to manage afterwards.
    Ok(abi::edit(r.context.row, r.target, &r.key, r.deadline, &granted, &possessed, 0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{SENTINEL, as_address, words};
    use crate::act::{self, Public, What};
    use crate::keys::tests::ABANDON_12;
    use crate::records::tests::Folder;
    use crate::state::tests::{SAFE, member_state, safe_state, state};
    use crate::state::SafeState;
    use serde_json::Value;
    use winterlock_core::hex::decode;
    use winterlock_core::leansphincs160::{self, Profile};
    use winterlock_core::stateless::KeyType;
    use winterlock_core::{leansphincs_f, safe};

    fn fixture() -> Value {
        serde_json::from_str(include_str!("../../contracts/test/fixtures/leansphincs-160-exit.json")).unwrap()
    }

    fn bytes(value: &Value) -> Vec<u8> {
        decode(value.as_str().unwrap()).unwrap()
    }

    /// The words' keys with the payment key of the contracts' exit test in the place of their own.
    fn keys_of_the_fixture(fixture: &Value) -> Keys {
        let seed: [u8; 32] = bytes(&fixture["keys"]["device"]["seed"]).try_into().unwrap();
        let pays = leansphincs160::Key::new(&seed, Profile::Standard, leansphincs160::DEFAULT_KEPT_LEVEL).unwrap();
        assert_eq!(pays.public_key()[..], bytes(&fixture["keys"]["device"]["pk"])[..]);
        Keys { pays, ..Keys::from_line(ABANDON_12.as_bytes()).unwrap() }
    }

    /// The approvals of the contracts' exit test (contracts/test/flat/LeanSphincs160Exit.t.sol):
    /// a payment and the swapOwner call that replaces the member, each for Safe 1.4.1 and 1.5.0.
    /// The test gives the fixture's signatures, which upstream's reference signer made, to a
    /// member and to its Safe. From the same context and transaction this tool makes the same
    /// digest and the same envelope, byte for byte.
    #[test]
    fn approvals_of_the_contracts_exit_test() {
        let fixture = fixture();
        let keys = keys_of_the_fixture(&fixture);
        let folder = Folder::new();
        let records = Records::new(folder.0.clone());
        let mut approvals = 0;
        for entry in fixture["signatures"].as_array().unwrap().iter().filter(|e| e.get("safe").is_some()) {
            let label = entry["label"].as_str().unwrap();
            let context = Context::decode(&bytes(&entry["context"])).unwrap();
            let account: Address = bytes(&entry["safe"]).try_into().unwrap();
            let tx = safe::decode_tx(&bytes(&entry["tx"])).unwrap();
            let digest = vote_digest(&context, &account, &tx).unwrap();
            assert_eq!(digest[..], bytes(&entry["digest"])[..], "{label}");
            let envelope = vote(&keys, &records, &context, &account, &tx).unwrap();
            let expected = [bytes(&entry["head"]), keys.pays.public_key().to_vec(), bytes(&entry["sig"])].concat();
            assert_eq!(envelope, expected, "{label}");
            assert!(act::is_vote_on(&envelope, &account, &tx), "{label}");
            approvals += 1;

            // The swap is the transaction that swap-owner plans for a Safe with these owners.
            if label.starts_with("device/swap") {
                let [prev, old, new] = words::<3>(&tx.data[4..]).unwrap().map(|w| as_address(&w).unwrap());
                assert_eq!(old, context.owner, "{label}");
                let owners = if prev == SENTINEL { vec![old] } else { vec![prev, old] };
                let held = SafeState { address: account, version: "1.4.1".into(), owners, threshold: 1, nonce: tx.nonce.to_u64().unwrap() };
                let planned = act::plan(&What::SwapOwner { new_owner: new }, &held, &old).unwrap();
                assert_eq!(planned.tx, tx, "{label}");
            }
        }
        assert!(approvals >= 4, "{approvals}");
        // every digest that signed is in the key's file, in order
        let file = std::fs::read(records.path(&keys.material())).unwrap();
        assert_eq!(file.len() % 32, 0);
        assert!(file.len() / 32 >= 2 && file.len() / 32 <= approvals);
    }

    #[test]
    fn a_vote_is_recorded_before_it_is_signed() {
        let keys = Keys::from_line(ABANDON_12.as_bytes()).unwrap();
        let folder = Folder::new();
        let records = Records::new(folder.0.join("records"));
        let context = Context { chain: 11_155_111, owner: [0x11; 20], plan: [0x33; 32], row: 3 << 64, stamp: [0x44; 32] };
        let tx = SafeTx { to: [0x99; 20], nonce: 8u64.into(), ..Default::default() };
        let digest = vote_digest(&context, &SAFE, &tx).unwrap();
        let envelope = vote(&keys, &records, &context, &SAFE, &tx).unwrap();
        assert_eq!(std::fs::read(records.path(&keys.material())).unwrap(), digest);
        // the proof is the key's, for the member's digest
        assert_eq!(envelope.len(), 448 + leansphincs160::PROOF_BYTES);
        assert!(leansphincs160::verify_proof(&keys.material(), &digest, &envelope[448..]));
        // the same transaction again is no second record
        assert_eq!(vote(&keys, &records, &context, &SAFE, &tx).unwrap(), envelope);
        assert_eq!(std::fs::read(records.path(&keys.material())).unwrap().len(), 32);
        // records that can't be written: no signature
        std::fs::write(folder.0.join("file"), b"x").unwrap();
        let nowhere = Records::new(folder.0.join("file").join("records"));
        assert!(vote(&keys, &nowhere, &context, &SAFE, &tx).unwrap_err().ends_with("Nothing is signed."));
        // a file that holds the key's limit already: no signature
        std::fs::write(records.path(&keys.material()), vec![7u8; 32 * DEVICE_LIMIT as usize]).unwrap();
        assert!(vote(&keys, &records, &context, &SAFE, &tx).unwrap_err().contains("which is its limit here"));
    }

    #[test]
    fn a_registration_is_signed_by_both_keys() {
        let keys = Keys::from_line(ABANDON_12.as_bytes()).unwrap();
        let first = keys.manager.public_key();
        let words = Public { first, pays: keys.material() };
        let member = member_state(first, vec![]);
        let held = state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]);
        let planned = act::registration(&held, &member, &words, &SAFE, true, false).unwrap();
        let folder = Folder::new();
        let records = Records::new(folder.0.clone());
        let call = registration(&keys, &records, &planned).unwrap();

        let (grant, possession) = registration_digests(&planned).unwrap();
        assert_ne!(grant, possession);
        assert_eq!(std::fs::read(records.path(&first)).unwrap(), grant);
        assert_eq!(std::fs::read(records.path(&keys.material())).unwrap(), possession);
        // the call carries the grant, which the first key's verifier takes, and the key's own proof
        let sig = KeyType::LeanSphincsF.sig_bytes();
        let grant_at = 4 + 11 * 32 + 3 * 32;
        assert!(KeyType::LeanSphincsF.verify(&first, &grant, &call[grant_at..grant_at + sig]));
        let proof_at = grant_at + sig.div_ceil(32) * 32 + 32;
        let proof = &call[proof_at..proof_at + leansphincs160::PROOF_BYTES];
        assert!(leansphincs160::verify_proof(&keys.material(), &possession, proof));
        assert_eq!(call, abi::edit(0, planned.target, &planned.key, planned.deadline, &call[grant_at..grant_at + sig], proof, 0));
        assert_eq!(leansphincs_f::SIG_BYTES, sig);

        // a registration of another key is not signed
        let mut other = planned.clone();
        other.key.material = [9; 32];
        assert!(registration(&keys, &records, &other).unwrap_err().contains("another key"));
        assert_eq!(std::fs::read(records.path(&first)).unwrap().len(), 32);
    }
}
