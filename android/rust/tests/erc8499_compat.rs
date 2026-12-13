// Public BIP-39 zero entropy test phrase. Check the same path the Kotlin app calls.
use winterlock_admin::{AdminKey, seed_of_words};

#[test]
fn existing_admin_restore_keeps_the_direct_root_owner() {
    let v: serde_json::Value = serde_json::from_str(include_str!("../../../core/tests/vectors/erc8499_versions.json")).unwrap();
    let phrase = "abandon ".repeat(11) + "about";
    let view = AdminKey::from_seed(seed_of_words(phrase).unwrap()).unwrap().view();
    let expected = &v["direct"]["winterlock"];
    assert_eq!(view.key, expected["key"]);
    assert_eq!(view.owner.to_lowercase(), expected["owner"]);
}
