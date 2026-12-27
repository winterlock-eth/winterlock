//! The board's payment key and the values it computes from it and from the PIN.
use winterlock_board::platform::Secret;
use winterlock_board::ui::{Frame, Screen};
use winterlock_board::{Platform, keys};
use winterlock_core::stateless::budget::Budget;
use winterlock_core::{hex, slip28};

struct Quiet;
impl Platform for Quiet {
    fn random(&mut self, _: &mut [u8]) {
        panic!("no randomness needed")
    }
    fn show(&mut self, _: &Screen, _: &Frame) {}
    fn send(&mut self, _: &[u8]) {}
    fn both(&mut self, here: &mut (dyn FnMut() + Send), there: &mut (dyn FnMut() + Send)) {
        // the other core first
        there();
        here();
    }
}

/// The key of 32 zero bytes, whose public key is among the ERC's vectors
/// (core/tests/vectors/slip28_leansphincs160.json), and its check code, computed once with another
/// program. The order in which the cores make the nodes doesn't matter.
#[test]
fn a_known_key_and_its_check_code() {
    let entropy = Secret([0; 32]);
    let mut rounds = Vec::new();
    let key = keys::make(&mut Quiet, &entropy, |_, r| rounds.push(r)).unwrap();
    assert_eq!(rounds, (1..=keys::ROUNDS).collect::<Vec<_>>());
    let pk = key.public_key();
    assert_eq!(
        pk,
        slip28::leansphincs160_device_key(&[0; 32])
            .unwrap()
            .public_key()
    );
    assert_eq!(
        hex::encode(&pk),
        "c285e3b706252a6dc552f27363c3f22480ac3d5d1006ffed64e9401431b441f118845176b7afd8c5"
    );
    assert_eq!(
        keys::check_code(&pk).join(" "),
        "security bar forum ethics member device submit home"
    );
    let opened = keys::open(&entropy, key.kept_nodes().to_vec(), &pk).unwrap();
    let budget = Budget {
        limit: 1,
        count: 1,
        last: Some([1; 32]),
    };
    assert_eq!(
        keys::sign(&mut Quiet, &opened, &budget, &[1; 32]),
        keys::sign(&mut Quiet, &key, &budget, &[1; 32])
    );
    let mut wrong = key.kept_nodes().to_vec();
    wrong[511][19] ^= 1;
    assert!(keys::open(&entropy, wrong, &pk).is_none());
}

#[test]
fn pin_checks_depend_on_length_and_salt() {
    let check = keys::pin_check(&[0; 32], &[0; 4]);
    assert_ne!(check, keys::pin_check(&[0; 32], &[0; 5]));
    assert_ne!(check, keys::pin_check(&[1; 32], &[0; 4]));
}
