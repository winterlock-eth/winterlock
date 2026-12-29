//! Expected digests independently encoded using viem's encodeAbiParameters and
//! hashTypedData for SafeTx and SafeMessage. The high row bits exercise both
//! group and local row encoding. Inputs below are public test material.
#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

use winterlock_core::abi::{word_address, word_u64 as w};
use winterlock_core::flat_owner::{Context, Vote};
use winterlock_core::hex::h32;
use winterlock_core::safe::SafeTx;
use winterlock_core::{U256, leansphincs_f};

const ROW: u128 = (1 << 96) + 3;
const SAFE: [u8; 20] = [0x22; 20];
const C: Context = Context {
    chain: 31337,
    owner: [0x11; 20],
    plan: [0x33; 32],
    row: ROW,
    stamp: [0x44; 32],
};
const PROFILE: [u8; 32] = [0x66; 32];
const DEADLINE: u64 = 1_900_000_000;

fn edit(key: [u8; 32]) -> Vec<u8> {
    [
        U256::from_u128(ROW + 1).0,
        [0x55; 32],
        w(2),
        w(6),
        PROFILE,
        key,
        word_address(&SAFE),
        w(0),
        w(0),
        w(24),
        w(DEADLINE),
    ]
    .concat()
}

fn transaction() -> SafeTx {
    SafeTx {
        to: [0x99; 20],
        value: U256::from_u64(300),
        data: vec![0xaa, 0xbb, 0xcc],
        nonce: U256::from_u64(8),
        ..Default::default()
    }
}

#[test]
fn all_operations_and_safe_domains() {
    let c = [w(C.chain), word_address(&C.owner), C.plan, U256::from_u128(ROW).0, C.stamp].concat();
    assert_eq!(Context::decode(&c).unwrap(), C);
    assert_eq!(C.domain(), h32("733bc7d025e16f5c5e633c9609df8cdc4a7826957b80113992a4597acfcbb8aa"));
    let grant = edit([0x77; 32]);
    let reset = [[0x55; 32], w(2), w(6), w(9), U256::from_u128(ROW + 1).0, PROFILE, [0x77; 32], w(DEADLINE)].concat();
    for (op, body, expected) in [
        (
            0,
            [PROFILE, w(1), w(DEADLINE)].concat(),
            "ddabdf474fc250c457ab03099b6de3cdb450e3ee4dd0b90de2e992dab4b71581",
        ),
        (1, grant.clone(), "567e4050294596c33b5524fb47050a17cebff654e31185937cd993236e42d60b"),
        (2, grant, "2b6e4f0275e1cbc18f681b5bf10b2a7fdf3c3ad66f8b70872e098a9c25ccae19"),
        (
            3,
            [w(11), w(2), w(DEADLINE)].concat(),
            "95ed9659f9624adc256bfe0307cbcbc57cc9b935b420b4c711582dee63e6273c",
        ),
        (4, reset.clone(), "91086013e000c32649065b56095b61b1261a21e8ab2ee9e0f985daaee95056a2"),
        (5, reset, "b216eac3fa6e976ae90a0a9b7e338bc58e5ecb0419dbe468976207836305b564"),
    ] {
        assert_eq!(C.operation_digest(op, &body).unwrap(), h32(expected));
    }
    let tx = transaction();
    let vote = Vote::Transaction(&tx);
    assert_eq!(
        C.vote_digest(&SAFE, &vote, 0).unwrap(),
        h32("12a1fc2e313a4d1462f8f8824674a13e4d08394e6a3396e5714e300267b3898c")
    );
    assert_eq!(
        C.vote_digest(&SAFE, &vote, 1).unwrap(),
        h32("3daa6e881071611b9a3c152ffb8c50409cf46e3670bb591a42621fb66bd4f612")
    );
    let message = Vote::Message(&[0x88; 32]);
    assert_eq!(
        C.vote_digest(&SAFE, &message, 0).unwrap(),
        h32("2ceca3207e0e123cce588c8bc07fa6e551e8ede041d3ccd724d956e3a6e77007")
    );
    assert!(C.vote_digest(&SAFE, &message, 1).is_err());
}

#[test]
fn no_noncanonical_abi_or_raw_votes() {
    let mut c = [w(C.chain), word_address(&C.owner), C.plan, U256::from_u128(ROW).0, C.stamp].concat();
    assert!(Context::decode(&c[..159]).is_err());
    c[96] = 1;
    assert!(Context::decode(&c).is_err());
    let mut grant = edit([0x77; 32]);
    assert!(C.operation_digest(6, &grant).is_err());
    assert!(C.operation_digest(1, &grant[..351]).is_err());
    // A statement without its deadline word, and a deadline beyond uint64.
    assert!(C.operation_digest(1, &grant[..320]).is_err());
    assert!(C.operation_digest(0, &[PROFILE, w(1)].concat()).is_err());
    let mut late = grant.clone();
    late[320 + 23] = 1;
    assert!(C.operation_digest(1, &late).is_err());
    grant[319] = 32; // scoped recovery
    assert!(C.operation_digest(1, &grant).is_err());
    grant[192..224].fill(0);
    assert!(C.operation_digest(1, &grant).is_ok());
    grant[319] |= 8;
    assert!(C.operation_digest(1, &grant).is_err());
    grant[319] = 8;
    grant[0] = 1; // uint128 overflow
    assert!(C.operation_digest(1, &grant).is_err());
    assert!(C.operation_digest(0, &[PROFILE, w(2), w(DEADLINE)].concat()).is_err());
}

#[test]
fn real_proofs_and_exact_envelope_lengths() {
    let key = leansphincs_f::Key::new(&[9; 32], 13, 3).unwrap();
    let pk = key.public_key();
    let grant = edit(pk);
    let proof = C.sign_operation(&key, 2, &grant).unwrap();
    assert!(leansphincs_f::verify(&pk, &C.operation_digest(2, &grant).unwrap(), &proof));
    assert!(!leansphincs_f::verify(&pk, &C.operation_digest(1, &grant).unwrap(), &proof));
    assert!(C.sign_operation(&key, 2, &edit([4; 32])).is_err());
    let tx = transaction();
    for (vote, kind, header) in [(Vote::Transaction(&tx), 0, 448), (Vote::Message(&[0x88; 32]), 2, 160)] {
        let bytes = C.sign_vote(&key, &SAFE, &vote).unwrap();
        assert_eq!(bytes.len(), header + leansphincs_f::SIG_BYTES);
        assert_eq!(&bytes[..32], &U256::from_u128(ROW).0);
        assert_eq!(&bytes[32..64], &w(kind));
        assert_eq!((&bytes[64..76], &bytes[76..96]), (&[0u8; 12][..], &SAFE[..]));
        assert_eq!(&bytes[header - 32..header], &w(leansphincs_f::SIG_BYTES as u64));
        assert!(leansphincs_f::verify(
            &pk,
            &C.vote_digest(&SAFE, &vote, 0).unwrap(),
            &bytes[header..]
        ));
    }
}

#[cfg(feature = "hbkd")]
#[test]
fn tree_reserves_the_approval_and_retries_the_original_leaf() {
    use winterlock_core::derive::erc8499;
    use winterlock_core::flat_owner::tree_seeds;
    use winterlock_core::keylog::{self, MemoryLog, TreeRef, onetime};
    use winterlock_core::wots;
    let root = erc8499::device_root(&[7; 32]);
    let issuer = Context {
        row: 0,
        stamp: [0x10; 32],
        ..C
    };
    let seeds = |c, salt| tree_seeds(&root, c, ROW, &SAFE, 7, 2, &[salt; 32]).unwrap();
    let (seed, sk) = seeds(&issuer, 1);
    for (other, secret) in [
        seeds(&issuer, 2),
        seeds(
            &Context {
                chain: C.chain + 1,
                ..issuer
            },
            1,
        ),
    ] {
        assert_ne!(other, seed);
        assert_ne!(secret, sk);
    }
    let tree = wots::Tree::create(&seed, &sk, 2, &wots::Prf::SIGNER).unwrap();
    let reference = TreeRef {
        chain: C.chain,
        safe: SAFE,
        root: tree.root,
        start: 7,
        height: 2,
    };
    let mut store = MemoryLog::default();
    let mut state = onetime::Tree::new(7, 2).unwrap();
    let first = transaction();
    let second = SafeTx {
        value: U256::ZERO,
        ..first.clone()
    };
    let third = SafeTx {
        data: vec![],
        ..first.clone()
    };
    for (which, tx) in [(0, &first), (1, &second)] {
        let (u, already) = C.tree_use(&SAFE, tx, &state).unwrap();
        assert!(!already);
        assert_eq!(u.index, 2 + which as u64);
        assert_eq!(u.digest, C.vote_digest(&SAFE, &Vote::Transaction(tx), which).unwrap());
        assert_ne!(u.digest, tx.hash(C.chain, &SAFE));
        let record = keylog::record_sign(&mut store, &reference, 8, which, &u.digest).unwrap();
        onetime::read(&mut state, &u).unwrap();
        assert_eq!(C.tree_use(&SAFE, tx, &state).unwrap(), (u, true));
        let sig = C.sign_tree(&SAFE, tx, &tree, &sk, &record).unwrap();
        assert_eq!(sig.len(), 448 + 64 + wots::SIG_BYTES + 48);
        assert_eq!(&sig[448..472], &tree.root);
        assert_eq!(&sig[496..512], &seed);
        assert_eq!(
            wots::verify_root(
                &seed,
                u.index,
                &u.digest,
                &sig[512..512 + wots::SIG_BYTES],
                &sig[512 + wots::SIG_BYTES..]
            ),
            Some(tree.root)
        );
        assert!(C.sign_tree(&SAFE, &third, &tree, &sk, &record).is_err());
        let stale = Context { stamp: [0x77; 32], ..C };
        assert!(stale.sign_tree(&SAFE, tx, &tree, &sk, &record).is_err());
    }
    assert!(C.tree_use(&SAFE, &first, &state).unwrap().1);
    assert!(C.tree_use(&SAFE, &third, &state).is_err());
}
