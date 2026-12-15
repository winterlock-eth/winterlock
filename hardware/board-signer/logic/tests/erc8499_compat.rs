//! Offline key helpers exercised with the public BIP-39 zero entropy phrase.
//! No board requests accept keys or messages to sign.
use winterlock_board::{
    Platform, keys,
    ui::{Frame, Screen},
};
use winterlock_core::hex::encode0x;

struct Parallel;
impl Platform for Parallel {
    fn random(&mut self, _: &mut [u8]) {
        panic!("no randomness needed")
    }
    fn show(&mut self, _: &Screen, _: &Frame) {
        panic!("no UI needed")
    }
    fn send(&mut self, _: &[u8]) {
        panic!("no wire output")
    }
    fn both(&mut self, a: &mut (dyn FnMut() + Send), b: &mut (dyn FnMut() + Send)) {
        std::thread::scope(|s| {
            s.spawn(b);
            a();
        });
    }
}

#[test]
fn both_paths_match_pinned_keys_and_single_core_signatures() {
    // Public keys from the ERC-8499 compatibility vectors, zero entropy.
    for (path, expected) in [
        (
            keys::Derivation::Direct,
            "0x252523a048f3eb56a99ed9bd419eb6bb3728efb3ee562e000ff384a60d10f119",
        ),
        (
            keys::Derivation::Evm,
            "0xe565a484c4ec5553cda38e94213afb464fcc283b21ccd723bc2cf1831d713b7e",
        ),
    ] {
        let root = keys::phrase_root(&[0; 16], path).unwrap();
        let nodes = keys::key_nodes(&mut Parallel, &root);
        assert_eq!(nodes.len(), keys::KEY_NODES);
        let key = keys::key_from_nodes(&root, nodes).unwrap();
        assert_eq!(encode0x(&key.public_key()), expected);
        let message = [47; 32];
        assert_eq!(
            keys::sign_spread(&mut Parallel, &key, &message).unwrap(),
            key.sign(&message).unwrap()
        );
    }
}

#[test]
fn words_check_the_checksum_and_pin_checks_depend_on_length_and_salt() {
    let seed = keys::seed_12(&keys::mix_seed(&[1; 32], &[2; 32]));
    let mut words = keys::phrase_indices_12(&seed);
    assert_eq!(keys::seed_of_indices_12(&words).unwrap(), seed);
    words[11] ^= 1;
    assert!(keys::seed_of_indices_12(&words).is_err());
    words[11] = u16::MAX;
    assert!(keys::seed_of_indices_12(&words).is_err());
    let check = keys::pin_check(&[0; 32], &[0; 4]);
    assert_ne!(check, keys::pin_check(&[0; 32], &[0; 5]));
    assert_ne!(check, keys::pin_check(&[1; 32], &[0; 4]));
}
