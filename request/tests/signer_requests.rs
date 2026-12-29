//! The parser against requests and digests that viem made (fixtures/signer_requests.mjs).
use serde_json::Value;
use winterlock_request::{
    BLOCK_ROWS, By, DEVICE, DEVICES, GUARDIAN, MAX_BYTES, Profile, Request, WORDS, device_row, pays_own_safe,
    tokens::{TOKENS, Token, token},
};
use winterlock_core::hex;

const FIXTURE: &str = include_str!("../../android/rust/fixtures/signer_requests.json");

fn text<'a>(v: &'a Value, k: &str) -> &'a str {
    v[k].as_str().unwrap_or_else(|| panic!("{k} in {}", v["name"]))
}

fn bytes(v: &Value, k: &str) -> Vec<u8> {
    hex::decode(text(v, k)).unwrap()
}

/// Typed data on a device built without it, which refuses kind 12 for that reason alone.
fn unshown(request: &[u8]) -> bool {
    cfg!(not(feature = "typed-data")) && request.get(4) == Some(&0x12)
}

#[test]
fn accepted_requests_give_the_same_digests() {
    let f: Value = serde_json::from_str(FIXTURE).unwrap();
    let now = f["now"].as_u64().unwrap();
    assert_eq!(f["maxBytes"], MAX_BYTES as u64);
    let cases = f["accepted"].as_array().unwrap();
    for case in cases {
        let raw = bytes(case, "request");
        if unshown(&raw) {
            assert!(Request::parse(&raw, Some(now)).unwrap_err().contains("can't show typed data"), "{}", case["name"]);
            continue;
        }
        let r = Request::parse(&raw, Some(now)).unwrap_or_else(|e| panic!("{}: {e}", case["name"]));
        assert_eq!(hex::encode0x(&r.owner), text(&f, "owner").to_lowercase());
        assert_eq!(hex::encode0x(&r.own_safe.unwrap()), text(&f, "safe").to_lowercase());
        if case["vote"].is_string() {
            assert_eq!(r.vote_digest().unwrap().1.as_slice(), bytes(case, "vote"), "{}", case["name"]);
            assert!(r.statements(None, None).is_err() && !r.registers_words());
        } else {
            let given = |k: &str| case[k].is_string().then(|| bytes(case, k).try_into().unwrap());
            let (made, words) = (given("made"), given("words"));
            let by = |s: By| match s {
                By::Signer => "signer",
                By::Made => "made",
                By::Words => "words",
            };
            let got: Vec<_> =
                r.statements(made, words).unwrap().iter().map(|s| (by(s.by).to_owned(), s.op, s.digest.to_vec())).collect();
            let want: Vec<_> = case["statements"].as_array().unwrap().iter()
                .map(|s| (text(s, "by").to_owned(), s["op"].as_u64().unwrap() as u8, bytes(s, "digest"))).collect();
            assert_eq!(got, want, "{}", case["name"]);
            if case["registration"].is_string() {
                let material = made.unwrap_or_else(|| {
                    let at = raw.len() - 8 - if words.is_some() { 48 } else { 0 } - 1 - 20 - 32;
                    raw[at..at + 32].try_into().unwrap()
                });
                assert_eq!(r.registration(material).unwrap().as_slice(), bytes(case, "registration"));
            }
            // A key the phone must make can't be left out, and one it doesn't make can't be added.
            assert!(r.statements(if made.is_some() { None } else { Some([9; 32]) }, words).is_err());
            assert!(r.statements(made, if words.is_some() { None } else { Some([9; 32]) }).is_err());
            assert_eq!(r.registers_words(), words.is_some());
            if words.is_some() {
                assert!(r.statements(made, Some(r.genesis)).is_err());
                assert!(made.is_none() || r.statements(made, made).is_err());
            }
        }
        // No cut or extended request passes.
        for n in 0..raw.len() {
            assert!(Request::parse(&raw[..n], Some(now)).is_err(), "{} cut at {n}", case["name"]);
        }
        assert!(Request::parse(&[raw.as_slice(), &[0]].concat(), Some(now)).is_err());
    }
}

#[test]
fn refused_requests_say_why() {
    let f: Value = serde_json::from_str(FIXTURE).unwrap();
    let now = f["now"].as_u64().unwrap();
    for case in f["refused"].as_array().unwrap() {
        let raw = bytes(case, "request");
        let why = Request::parse(&raw, Some(now)).expect_err(&format!("{} must be refused", case["name"]));
        // Without typed data, a kind 12 request that gets as far as its JSON is refused for that.
        let known = why.contains(text(case, "why")) || (unshown(&raw) && why.contains("can't show typed data"));
        assert!(known, "{}: {why}", case["name"]);
    }
}

/// A device without a clock reads votes, and requests for a key of its own whatever their deadline.
/// It refuses everything a manager, a guardian or a successor signs, whose deadline must hold.
#[test]
fn without_a_clock_only_a_payment_signers_requests_pass() {
    let f: Value = serde_json::from_str(FIXTURE).unwrap();
    let now = f["now"].as_u64().unwrap();
    let mut kinds = std::collections::BTreeSet::new();
    for case in f["accepted"].as_array().unwrap() {
        let raw = bytes(case, "request");
        if unshown(&raw) {
            continue;
        }
        match raw[4] {
            kind @ (0x09 | 0x10..=0x12) => {
                assert_eq!(Request::parse(&raw, None), Request::parse(&raw, Some(now)), "{}", case["name"]);
                kinds.insert(kind);
            }
            _ => assert_eq!(Request::parse(&raw, None), Err("This device has no clock, so it can't approve that."), "{}", case["name"]),
        }
    }
    assert!([0x09, 0x10, 0x11].iter().all(|k| kinds.contains(k)));
    // Every other rule holds without a clock.
    for case in f["refused"].as_array().unwrap() {
        let raw = bytes(case, "request");
        let late = raw.get(4) == Some(&0x09) && text(case, "why") == "expired";
        assert_eq!(Request::parse(&raw, None).is_ok(), late, "{}", case["name"]);
    }
}

/// A device that makes its key for kind 09 finds it at the place kind 01 would give it.
#[test]
fn a_keys_place_is_the_same_for_a_grant_and_an_enrolment() {
    let f: Value = serde_json::from_str(FIXTURE).unwrap();
    let now = f["now"].as_u64().unwrap();
    let place = |name: &str| {
        let case = f["accepted"].as_array().unwrap().iter().find(|c| c["name"] == name).unwrap();
        Request::parse(&bytes(case, "request"), Some(now)).unwrap().place()
    };
    let first = place("payment key of a device without the words on 11155111").unwrap();
    assert_eq!(first, place("first payment key of type 4").unwrap());
    assert_eq!(first, place("first payment key of type 4, allowing the type").unwrap());
    let others = [
        "payment key of a device without the words on 84532",
        "payment key of type 1 of a device without the words",
        "payment key of a device without the words, after a retirement",
        "payment key of a device without the words for a shared Safe",
    ];
    assert_eq!(others.map(|n| place(n).unwrap()).iter().chain([&first]).collect::<std::collections::BTreeSet<_>>().len(), 5);
    assert!(place("retire the payment keys").is_err());
}

#[test]
fn each_device_has_a_block_of_rows() {
    let mut seen = std::collections::BTreeSet::new();
    for device in 0..DEVICES {
        for at in 0..BLOCK_ROWS {
            let row = DEVICE + (device << 32) + at;
            assert_eq!(device_row(row), Some((device as u8, at as u8)));
            assert_eq!(pays_own_safe(row), at == 0);
            assert!(row >> 64 == 1 && row < GUARDIAN && seen.insert(row));
        }
        for outside in [BLOCK_ROWS, (1 << 32) - 1] {
            assert_eq!(device_row(DEVICE + (device << 32) + outside), None);
        }
    }
    assert_eq!(WORDS, GUARDIAN + DEVICE);
    for outside in [0, 1, DEVICE - 1, DEVICE + (DEVICES << 32), GUARDIAN - 1, GUARDIAN, WORDS, u128::MAX] {
        assert_eq!(device_row(outside), None);
        assert!(!pays_own_safe(outside));
    }
}

#[test]
fn the_tokens_are_the_shared_list() {
    let shared: Value = serde_json::from_str(include_str!("../../contracts/flat-tokens.json")).unwrap();
    let mut listed = Vec::new();
    for (chain, tokens) in shared.as_object().unwrap() {
        for t in tokens.as_array().unwrap() {
            let (chain, address) = (chain.parse().unwrap(), hex::decode_array(text(t, "address")).unwrap());
            let decimals = t["decimals"].as_u64().unwrap() as usize;
            let found = *token(chain, &address).unwrap_or_else(|| panic!("{t} on {chain}"));
            assert_eq!(found, Token { chain, address, symbol: found.symbol, decimals });
            assert_eq!(found.symbol, text(t, "symbol"));
            // The same address on another chain is another contract.
            assert_eq!(token(chain + 1, &address), None);
            listed.push(found);
        }
    }
    assert_eq!(listed.len(), TOKENS.len());
}

#[test]
fn pins_match_the_manifest() {
    let m: Value = serde_json::from_str(include_str!("../../contracts/flat-owner.json")).unwrap();
    for (name, p) in [
        ("leanSphincsF", Profile::LeanSphincsF),
        ("leanSphincsOriginal", Profile::LeanSphincs),
        ("d6", Profile::D6),
    ] {
        assert_eq!(hex::encode0x(&p.id()), text(&m["profiles"][name], "id"));
    }
    // The experimental type has a manifest of its own.
    let m: Value = serde_json::from_str(include_str!("../../contracts/flat-leansphincs-160.json")).unwrap();
    assert_eq!(hex::encode0x(&Profile::LeanSphincs160.id()), text(&m["profile"], "id"));
    assert_eq!([Profile::LeanSphincsF, Profile::LeanSphincs, Profile::D6, Profile::LeanSphincs160].map(Profile::code), [1, 2, 3, 4]);
}
