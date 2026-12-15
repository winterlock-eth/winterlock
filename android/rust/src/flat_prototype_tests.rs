use super::*;

const SAFE: Address = [0xbb; 20];
const OWNER: Address = [0xaa; 20];
const PAYEE: Address = [0xcc; 20];

fn context() -> [u8; 160] {
    let mut ctx = [0; 160];
    ctx[24..32].copy_from_slice(&CHAIN.to_be_bytes());
    ctx[44..64].copy_from_slice(&OWNER);
    ctx[64..96].fill(1);
    ctx[112..128].copy_from_slice(&ROW.to_be_bytes());
    ctx[128..].fill(2);
    ctx
}

fn setup() -> (Vec<u8>, String) {
    let state = flat_create((0..48).collect()).unwrap();
    let public = hex::encode(&flat_identity(state.clone()).unwrap());
    let tuple = format!(
        "{public}:{}:{}",
        hex::encode(&context()),
        hex::encode(&SAFE)
    );
    (state, tuple)
}

fn payment(tuple: &str, nonce: u8, amount: u8) -> String {
    let mut tx = [0; 221];
    tx[..20].copy_from_slice(if amount == 0 { &SAFE } else { &PAYEE });
    tx[51] = amount;
    tx[220] = nonce;
    format!("WLF1:T:{tuple}:{nonce}:{}", hex::encode(&tx))
}

fn refuse(state: &[u8], request: String) {
    assert!(flat_review_request(state.to_vec(), request.clone()).is_err());
    assert!(flat_reserve(state.to_vec(), request.clone()).is_err());
    assert!(flat_release(state.to_vec(), request).is_err());
}

#[test]
fn bind_once_and_refuse_changed_registration() {
    let (fresh, tuple) = setup();
    let bind = format!("WLF1:B:{tuple}");
    assert!(!flat_bound(fresh.clone()).unwrap());
    refuse(&fresh, payment(&tuple, 0, 1));
    let shown = flat_review_request(fresh.clone(), bind.to_uppercase()).unwrap();
    assert!(shown.binding && !shown.repeat);
    assert_eq!(shown.safe, checksummed(&SAFE));
    assert_eq!(shown.owner, checksummed(&OWNER));
    assert_eq!(
        shown.material,
        hex::encode0x(&flat_identity(fresh.clone()).unwrap())
    );
    assert!(flat_release(fresh.clone(), bind.clone()).is_err());
    let bound = flat_reserve(fresh, bind.clone()).unwrap();
    assert!(flat_bound(bound.clone()).unwrap());
    assert_eq!(
        hex::encode0x(&flat_release(bound.clone(), bind.clone()).unwrap()),
        shown.fingerprint
    );
    assert!(
        flat_review_request(bound.clone(), bind.clone())
            .unwrap()
            .repeat
    );
    let mut ctx = context();
    for i in [44, 64, 128] {
        ctx[i] ^= 1;
        let other = tuple.replace(&hex::encode(&context()), &hex::encode(&ctx));
        refuse(&bound, format!("WLF1:B:{other}"));
        refuse(&bound, payment(&other, 0, 1));
        ctx[i] ^= 1;
    }
    refuse(
        &bound,
        bind.replace(&hex::encode(&SAFE), &hex::encode(&PAYEE)),
    );
}

#[test]
fn exact_payment_and_cancel_retries_need_committed_readback() {
    let (fresh, tuple) = setup();
    let bind = format!("WLF1:B:{tuple}");
    let mut state = flat_reserve(fresh, bind.clone()).unwrap();
    for nonce in [0, 1] {
        let pay = payment(&tuple, nonce, 42);
        let cancel = payment(&tuple, nonce, 0);
        let shown = flat_review_request(state.clone(), pay.clone()).unwrap();
        assert!(!shown.binding && !shown.repeat && !shown.cancel);
        assert_eq!(shown.nonce, u64::from(nonce));
        assert_eq!(shown.recipient, checksummed(&PAYEE));
        assert_eq!(shown.amount, "42");
        assert!(flat_release(state.clone(), pay.clone()).is_err());
        state = flat_reserve(state, pay.clone()).unwrap();
        let proof = flat_release(state.clone(), pay.clone()).unwrap();
        assert!(!proof.is_empty());
        assert!(
            flat_review_request(state.clone(), pay.clone())
                .unwrap()
                .repeat
        );
        assert_eq!(flat_reserve(state.clone(), pay.clone()).unwrap(), state);
        assert_eq!(
            flat_release(state.clone(), pay.to_uppercase()).unwrap(),
            proof
        );
        refuse(&state, payment(&tuple, nonce, 43));
        let shown = flat_review_request(state.clone(), cancel.clone()).unwrap();
        assert!(shown.cancel && !shown.repeat);
        assert_eq!(shown.recipient, checksummed(&SAFE));
        assert_eq!(shown.amount, "0");
        assert!(flat_release(state.clone(), cancel.clone()).is_err());
        state = flat_reserve(state, cancel.clone()).unwrap();
        assert!(
            flat_review_request(state.clone(), cancel.clone())
                .unwrap()
                .repeat
        );
        assert_ne!(flat_release(state.clone(), cancel).unwrap(), proof);
        assert_eq!(flat_reserve(state.clone(), bind.clone()).unwrap(), state);
    }
    assert_eq!(State::open(&state).unwrap().journal.len(), HEADER + 4 * USE);
}

#[test]
fn reject_noncanonical_fields_and_unsupported_transactions() {
    let (fresh, tuple) = setup();
    let bind = format!("WLF1:B:{tuple}");
    for text in [
        format!("{bind} "),
        bind.replace("WLF1", "WLF2"),
        bind.replacen(":B:", ":B:0x", 1),
        bind.replacen(":B:", ":T:", 1),
        bind.replace(&tuple[..64], &"ff".repeat(32)),
    ] {
        refuse(&fresh, text);
    }
    for i in [0, 31, 32, 127] {
        let mut ctx = context();
        ctx[i] ^= 1;
        refuse(
            &fresh,
            bind.replace(&hex::encode(&context()), &hex::encode(&ctx)),
        );
    }
    let bound = flat_reserve(fresh, bind).unwrap();
    let pay = payment(&tuple, 0, 1);
    refuse(&bound, pay.replace(":0:", ":1:"));
    refuse(&bound, payment(&tuple, 2, 1));
    refuse(&bound, format!("{pay}00"));
    for field in [52, 84, 116, 148, 168, 188] {
        let mut bad = pay.clone();
        let offset = pay.len() - 442 + field * 2;
        bad.replace_range(offset..offset + 2, "01");
        refuse(&bound, bad);
    }
}

#[test]
fn truncated_or_corrupt_state_never_becomes_fresh() {
    for entropy in [vec![0; 48], vec![1; 47], vec![1; 49]] {
        assert!(flat_create(entropy).is_err());
    }
    let (fresh, tuple) = setup();
    let bound = flat_reserve(fresh, format!("WLF1:B:{tuple}")).unwrap();
    let mut state = flat_reserve(bound, payment(&tuple, 0, 42)).unwrap();
    for len in 0..state.len() {
        assert!(flat_bound(state[..len].to_vec()).is_err());
    }
    for i in 0..state.len() {
        state[i] ^= 1;
        assert!(flat_identity(state.clone()).is_err());
        state[i] ^= 1;
    }
}
