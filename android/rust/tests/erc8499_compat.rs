// Public BIP-39 zero entropy test phrase. Check the same path the Kotlin app calls.
use winterlock_admin::{AdminKey, companion_identity, new_companion, new_evm_companion, recover_admin_keys, seed_of_words};

#[test]
fn existing_admin_restore_keeps_the_direct_root_owner() {
    let v: serde_json::Value = serde_json::from_str(include_str!("../../../core/tests/vectors/erc8499_versions.json")).unwrap();
    let phrase = "abandon ".repeat(11) + "about";
    let view = AdminKey::from_seed(seed_of_words(phrase).unwrap()).unwrap().view();
    let expected = &v["direct"]["winterlock"];
    assert_eq!(view.key, expected["key"]);
    assert_eq!(view.owner.to_lowercase(), expected["owner"]);
}

#[test]
fn fresh_phone_shows_both_addresses_for_the_same_backup() {
    let v: serde_json::Value = serde_json::from_str(include_str!("../../../core/tests/vectors/erc8499_versions.json")).unwrap();
    let phrase = "abandon ".repeat(11) + "about";
    let keys = recover_admin_keys(seed_of_words(phrase).unwrap(), vec![]).unwrap();
    assert_eq!(keys.len(), 2);
    assert!(keys[0].is_evm());
    assert!(!keys[1].is_evm());
    for (key, path) in keys.iter().zip(["subroot", "direct"]) {
        let expected = &v[path]["winterlock"];
        assert_eq!(key.view().key, expected["key"]);
        assert_eq!(key.view().owner.to_lowercase(), expected["owner"]);
    }
}

#[test]
fn legacy_admin_can_have_either_payment_key_but_cannot_open_an_unknown_version() {
    let v: serde_json::Value = serde_json::from_str(include_str!("../../../core/tests/vectors/erc8499_versions.json")).unwrap();
    let admin = AdminKey::from_seed(vec![0; 16]).unwrap();
    for (state, path, version) in [
        (new_companion(admin.clone(), vec![7; 32]).unwrap(), "direct", 1),
        (new_evm_companion(admin.clone(), vec![7; 32]).unwrap(), "subroot", 2),
    ] {
        let mut saved: serde_json::Value = serde_json::from_slice(&state).unwrap();
        assert_eq!(saved["version"], version);
        let id = companion_identity(admin.clone(), state).unwrap();
        assert_eq!(id.key, v[path]["winterlock"]["device"]);
        saved["version"] = 99.into();
        assert!(companion_identity(admin.clone(), serde_json::to_vec(&saved).unwrap()).is_err());
    }
}
