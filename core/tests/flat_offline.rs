//! Public test fixtures. No authority, storage or entropy comes from a host.
#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

use winterlock_core::flat_offline::{Device, HEADER, USE};
use winterlock_core::flat_owner::{Context, Vote};
use winterlock_core::safe::{Operation, SafeTx};
use winterlock_core::{U256, wots};

const SAFE: [u8; 20] = [0x55; 20];
const SECRET: [u8; 32] = [7; 32];
const CTX: Context = Context {
    chain: 31337,
    owner: [1; 20],
    plan: [2; 32],
    row: (1 << 64) + 1,
    stamp: [3; 32],
};

fn tree() -> wots::Tree {
    wots::Tree::create(&[4; 16], &SECRET, 2, &wots::Prf::SIGNER).unwrap()
}

fn payment(nonce: u64) -> SafeTx {
    SafeTx {
        to: [0x77; 20],
        value: U256::from_u64(100),
        nonce: U256::from_u64(nonce),
        ..Default::default()
    }
}

#[test]
fn journal_binds_the_device_placement_and_approval() {
    let tree = tree();
    let device = Device::new(CTX, SAFE, 7, &tree).unwrap();
    let live = device.registration();
    for other in [
        Context {
            chain: 31338,
            ..CTX
        },
        Context {
            owner: [8; 20],
            ..CTX
        },
        Context {
            row: CTX.row + 1,
            ..CTX
        },
        Context {
            plan: [9; 32],
            ..CTX
        },
        Context {
            stamp: [10; 32],
            ..CTX
        },
    ] {
        let replacement = Device::new(other, SAFE, 7, &tree).unwrap();
        assert!(replacement.review(live, 7, payment(7), &live).is_err());
        let next = replacement
            .review(
                replacement.registration(),
                7,
                payment(7),
                &replacement.registration(),
            )
            .unwrap();
        assert!(next.reserve(&live).is_err());
    }
    assert_ne!(
        Device::new(CTX, SAFE, 8, &tree).unwrap().registration(),
        live
    );
    assert_ne!(
        Device::new(CTX, [6; 20], 7, &tree).unwrap().registration(),
        live
    );
    assert!(Device::new(CTX, CTX.owner, 7, &tree).is_err());
    assert!(Device::new(CTX, SAFE, 1 << 32, &tree).is_err());
    let other = wots::Tree::create(&[11; 16], &SECRET, 2, &wots::Prf::SIGNER).unwrap();
    assert_ne!(
        Device::new(CTX, SAFE, 7, &other).unwrap().registration(),
        live
    );
    assert!(device.review(live, 7, payment(8), &live).is_err());
    assert!(device.review(live, 6, payment(6), &live).is_err());
    assert!(device.review(live, 9, payment(9), &live).is_err());
}

#[test]
fn no_calldata_delegatecall_owner_zero_target_or_refund() {
    let tree = tree();
    let device = Device::new(CTX, SAFE, 7, &tree).unwrap();
    let refuse = |edit: fn(&mut SafeTx)| {
        let mut tx = payment(7);
        edit(&mut tx);
        assert!(
            device
                .review(device.registration(), 7, tx, &device.registration())
                .is_err()
        );
    };
    refuse(|tx| tx.to = [0; 20]);
    refuse(|tx| tx.to = CTX.owner);
    refuse(|tx| tx.to = SAFE);
    refuse(|tx| tx.value = U256::ZERO);
    refuse(|tx| tx.operation = Operation::DelegateCall);
    refuse(|tx| tx.data.push(1));
    refuse(|tx| tx.base_gas = U256::from_u64(1));
    refuse(|tx| tx.safe_tx_gas = U256::from_u64(1));
    refuse(|tx| tx.gas_price = U256::from_u64(1));
    refuse(|tx| tx.gas_token = [5; 20]);
    refuse(|tx| tx.refund_receiver = [5; 20]);
    refuse(|tx| {
        tx.to = SAFE;
        tx.value = U256::ZERO;
        tx.data.push(1);
    });
}

#[test]
fn both_nonces_require_readback_and_reject_damaged_or_conflicting_history() {
    let tree = tree();
    let device = Device::new(CTX, SAFE, 7, &tree).unwrap();
    let live = device.registration();
    let pay = device.review(live, 7, payment(7), &live).unwrap();
    assert_eq!(pay.transaction(), &payment(7));
    assert_eq!(pay.account().safe, SAFE);
    assert!(!pay.is_cancellation());
    let first = pay.reserve(&live).unwrap();
    assert_eq!(first.len(), HEADER + USE);
    assert!(pay.sign(&live, &SECRET).is_err());
    assert!(pay.sign(&first, &[9; 32]).is_err());
    let sig = pay.sign(&first, &SECRET).unwrap();
    let mut different = payment(7);
    different.to = [0x66; 20];
    assert!(device.review(live, 7, different.clone(), &first).is_err());
    let other = device.review(live, 7, different, &live).unwrap();
    assert!(other.reserve(&first).is_err());
    assert!(other.sign(&first, &SECRET).is_err());

    let cancel = device
        .review(
            live,
            7,
            SafeTx {
                to: SAFE,
                nonce: payment(7).nonce,
                ..Default::default()
            },
            &first,
        )
        .unwrap();
    assert!(cancel.is_cancellation() && cancel.second() && !cancel.repeat());
    let stale = device
        .review(live, 7, cancel.transaction().clone(), &live)
        .unwrap();
    assert!(!stale.second());
    assert!(stale.reserve(&first).is_err());
    let both = cancel.reserve(&first).unwrap();
    assert!(cancel.sign(&first, &SECRET).is_err());
    assert_eq!(cancel.sign(&both, &SECRET).unwrap()[63], 1);
    assert!(pay.sign(&both, &SECRET).is_err());
    let retry = device.review(live, 7, payment(7), &both).unwrap();
    assert!(retry.repeat() && !retry.second());
    assert_eq!(retry.reserve(&both).unwrap(), both);
    assert_eq!(retry.sign(&both, &SECRET).unwrap(), sig);

    let next = device.review(live, 8, payment(8), &both).unwrap();
    let all = next.reserve(&both).unwrap();
    let digest = CTX
        .vote_digest(&SAFE, &Vote::Transaction(next.transaction()), 0)
        .unwrap();
    let envelope = next.sign(&all, &SECRET).unwrap();
    let (signature, path) = envelope[448 + 64..].split_at(wots::SIG_BYTES);
    assert_eq!(
        wots::verify_root(&tree.seed, 2, &digest, signature, path),
        Some(tree.root)
    );
    let mut broken = all.clone();
    broken[HEADER + USE * 2 - 1] ^= 1;
    let mut orphan = all.clone();
    orphan.drain(HEADER..HEADER + USE);
    let mut duplicate = all.clone();
    duplicate.extend_from_slice(&first[HEADER..]);
    let mut outside = all.clone();
    outside[HEADER + 7] = 4;
    for invalid in [
        broken,
        orphan,
        duplicate,
        outside,
        all[..all.len() - 1].to_vec(),
    ] {
        assert!(device.review(live, 8, payment(8), &invalid).is_err());
        assert!(next.reserve(&invalid).is_err());
        assert!(next.sign(&invalid, &SECRET).is_err());
    }
}
