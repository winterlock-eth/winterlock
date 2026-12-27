//! The check code of a payment key against vectors that another program made
//! (tests/vectors/key_check_code.py). Every device and the wallet must show the same words.
use serde_json::Value;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;
use winterlock_core::{hex, leansphincs160 as l, phrase};

#[test]
fn check_codes_match_the_vectors() {
    let v: Value = serde_json::from_str(include_str!("vectors/key_check_code.json")).unwrap();
    let cases = v["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 12);
    for c in cases {
        let text = |k: &str| c[k].as_str().unwrap();
        let material: [u8; 32] = hex::decode_array(text("material")).unwrap();
        if let Some(key) = c["publicKey"].as_str() {
            assert_eq!(l::key_material(&hex::decode_array(key).unwrap()), material);
        }
        let words = l::check_code(&material);
        assert_eq!(words.join(" "), text("words"), "{}", c["name"]);
        assert!(words.iter().all(|w| phrase::index_of(w).is_some()));
        // another key, other words: one changed bit of the material changes the code
        let mut other = material;
        other[31] ^= 1;
        assert_ne!(l::check_code(&other), words);
    }
}
