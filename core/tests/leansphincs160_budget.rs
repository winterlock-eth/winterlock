//! The budget of a leanSPHINCS:160-v1 key (`winterlock_core::leansphincs160_budget`): the caller's
//! loop to the limit, the two forms of a signature, what is refused, and the records read again
//! after a restart. Runs natively and under Node (WebAssembly).
//!
//! The limits here are small and made up, so that a test reaches them. The key is the public test
//! key of the contracts' exit test (contracts/test/fixtures/leansphincs-160-exit.json), whose
//! signatures upstream's reference signer made: never use it for anything else.

mod common;

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

use common::{L160_EXIT, arr, bytes, load, str_, two_cores};
use winterlock_core::Error;
use winterlock_core::leansphincs160::{self as l, Key, Profile};
use winterlock_core::leansphincs160_budget::{DEVICE_LIMIT, Signed, Step, replay, sign, sign_spread};
use winterlock_core::stateless::budget::{Budget, Decision, Digest, decide, read};

/// The exit test's key, standard profile.
fn key() -> Key {
    let v = load(L160_EXIT);
    let key = Key::new(&arr(&v["keys"]["device"]["seed"]), Profile::Standard, l::DEFAULT_KEPT_LEVEL).unwrap();
    assert_eq!(key.public_key()[..], bytes(&v["keys"]["device"]["pk"])[..]);
    key
}

/// A device: its key's durable records and the budget it holds in memory.
struct Device {
    key: Key,
    records: Vec<u8>,
    budget: Budget,
}

impl Device {
    fn new(key: Key, limit: u64) -> Device {
        Device { key, records: Vec::new(), budget: Budget::new(limit) }
    }

    /// The caller's loop: asks until the answer is a signature or a refusal, and appends each
    /// record the answer names before it asks again.
    fn ask(&mut self, digest: &Digest) -> Option<Signed> {
        loop {
            let before = decide(&self.budget, digest);
            match sign(&self.key, &self.budget, digest).unwrap() {
                Step::Spent => {
                    assert_eq!(before, Decision::Spent);
                    return None;
                }
                Step::Write(d) => {
                    assert_eq!((before, d), (Decision::Write(*digest), *digest));
                    self.records.extend_from_slice(&d);
                    read(&mut self.budget, &d).unwrap();
                }
                Step::Signed(s) => {
                    assert_eq!(before, Decision::Sign);
                    return Some(s);
                }
            }
        }
    }
}

fn digest(i: u8) -> Digest {
    [i; 32]
}

#[test]
fn the_loop_to_a_small_limit() {
    let mut d = Device::new(key(), 3);
    let first = d.ask(&digest(1)).expect("the first digest");
    assert_eq!((d.budget.count, d.records.len()), (1, 32));
    // the digest recorded last signs again: no record, and the same bytes
    assert_eq!(d.ask(&digest(1)), Some(first.clone()));
    assert_eq!((d.budget.count, d.records.len()), (1, 32));
    assert!(d.ask(&digest(2)).is_some());
    // a digest recorded before the last one is a new record
    assert_eq!(d.ask(&digest(1)), Some(first));
    assert_eq!((d.budget.count, d.budget.last), (3, Some(digest(1))));
    assert_eq!(d.records, [digest(1), digest(2), digest(1)].concat());
    // spent: no new digest, and no earlier one that is not the last
    assert_eq!(d.ask(&digest(3)), None);
    assert_eq!(d.ask(&digest(2)), None);
    assert_eq!(sign(&d.key, &d.budget, &digest(3)), Ok(Step::Spent));
    // the last digest still signs
    assert!(d.ask(&digest(1)).is_some());
    assert_eq!((d.budget.count, d.records.len()), (3, 96));
}

/// One budget for a member's digests and for the Safe transaction hash that Safe's own signer
/// takes, with the bytes of the contracts' exit test: the member's proof is the public key and the
/// fixture's signature, and the bare signature is the fixture's.
#[test]
fn the_two_forms_under_one_budget() {
    let v = load(L160_EXIT);
    let signatures = v["signatures"].as_array().unwrap();
    assert_eq!(signatures.len(), 10);
    let mut d = Device::new(key(), signatures.len() as u64);
    let pk = d.key.public_key();
    let (mut member, mut safe) = (0, 0);
    for s in signatures {
        let (label, hash, want) = (str_(&s["label"]), arr::<32>(&s["digest"]), bytes(&s["sig"]));
        let signed = d.ask(&hash).expect(label);
        assert_eq!((signed.signature().len(), signed.member_proof().len()), (l::SIG_BYTES, l::PROOF_BYTES));
        assert_eq!(signed.signature(), want, "{label}");
        assert_eq!(signed.member_proof(), [&pk[..], &want[..]].concat(), "{label}");
        assert_eq!(signed.clone().into_member_proof(), signed.member_proof());
        // what the adapter checks for a member, and what upstream's verifier checks for Safe's signer
        assert!(l::verify_proof(&l::key_material(&pk), &hash, signed.member_proof()));
        assert!(l::verify(&pk, &l::message(&hash), signed.signature()));
        // the unguarded signer makes the same bytes
        assert_eq!(signed.signature(), d.key.sign(&l::message(&hash)).unwrap());
        if label.starts_with("device/payment-") {
            safe += 1;
        } else {
            member += 1;
        }
    }
    // eight digests of the member and two Safe transaction hashes: ten records, and the budget is spent
    assert_eq!((member, safe, d.budget.count, d.records.len()), (8, 2, 10, 320));
    assert_eq!(d.ask(&digest(9)), None);
}

#[test]
fn only_the_recorded_digest_signs() {
    let key = key();
    let mut b = Budget::new(5);
    // nothing recorded: a record first, whatever the digest
    assert_eq!(sign(&key, &b, &digest(1)), Ok(Step::Write(digest(1))));
    read(&mut b, &digest(1)).unwrap();
    // another digest than the recorded one gets no signature
    assert_eq!(sign(&key, &b, &digest(2)), Ok(Step::Write(digest(2))));
    let mut near = digest(1);
    near[31] ^= 1;
    assert_eq!(sign(&key, &b, &near), Ok(Step::Write(near)));
    assert!(matches!(sign(&key, &b, &digest(1)), Ok(Step::Signed(_))));
    // asking does not change the budget: the caller's write and read do
    assert_eq!(b, Budget { limit: 5, count: 1, last: Some(digest(1)) });
    // a budget that no records of this key give
    for bad in [
        Budget::new(l::STANDARD_LIMIT + 1),
        Budget { limit: l::AUTOMATED_LIMIT, count: 1, last: Some(digest(1)) },
        Budget { limit: 5, count: 6, last: Some(digest(1)) },
        Budget { limit: 5, count: 0, last: Some(digest(1)) },
    ] {
        assert!(sign(&key, &bad, &digest(1)).is_err(), "{bad:?}");
    }
    // the profile's own limit is one
    let full = Budget { limit: l::STANDARD_LIMIT, count: l::STANDARD_LIMIT, last: Some(digest(1)) };
    assert_eq!(key.profile().limit(), l::STANDARD_LIMIT);
    assert!(matches!(sign(&key, &full, &digest(1)), Ok(Step::Signed(_))));
    assert_eq!(sign(&key, &full, &digest(2)), Ok(Step::Spent));
    let last = Budget { count: l::STANDARD_LIMIT - 1, ..full };
    assert_eq!(sign(&key, &last, &digest(2)), Ok(Step::Write(digest(2))));
}

/// The limit of a device's own key: half of upstream's, so that twice this limit is inside
/// upstream's, and a limit that `sign` takes.
#[test]
fn the_device_limit() {
    assert_eq!((DEVICE_LIMIT, 2 * DEVICE_LIMIT), (65_343, l::STANDARD_LIMIT - 1));
    let key = key();
    let mut b = replay(DEVICE_LIMIT, &[]).unwrap();
    assert_eq!(b, Budget::new(DEVICE_LIMIT));
    assert_eq!(sign(&key, &b, &digest(1)), Ok(Step::Write(digest(1))));
    read(&mut b, &digest(1)).unwrap();
    assert!(matches!(sign(&key, &b, &digest(1)), Ok(Step::Signed(_))));
    // at the limit only the last digest signs
    let full = Budget { limit: DEVICE_LIMIT, count: DEVICE_LIMIT, last: Some(digest(1)) };
    assert!(matches!(sign(&key, &full, &digest(1)), Ok(Step::Signed(_))));
    assert_eq!(sign(&key, &full, &digest(2)), Ok(Step::Spent));
}

#[test]
fn the_records_after_a_restart() {
    let mut d = Device::new(key(), 4);
    let first = d.ask(&digest(1)).unwrap();
    let second = d.ask(&digest(2)).unwrap();
    // a restart: the budget again from the records, which is the budget the device held
    let again = replay(4, &d.records).unwrap();
    assert_eq!(again, d.budget);
    assert_eq!(again, Budget { limit: 4, count: 2, last: Some(digest(2)) });
    // the last digest signs at once, with the same bytes; the one before it needs a record
    assert_eq!(sign(&d.key, &again, &digest(2)), Ok(Step::Signed(second)));
    assert_eq!(sign(&d.key, &again, &digest(1)), Ok(Step::Write(digest(1))));
    // a write that completed before a crash, with no signature after it, stays counted
    let mut crashed = d.records.clone();
    crashed.extend_from_slice(&digest(3));
    d.budget = replay(4, &crashed).unwrap();
    d.records = crashed;
    assert_eq!((d.budget.count, d.budget.last), (3, Some(digest(3))));
    assert_eq!(d.ask(&digest(1)), Some(first));
    assert_eq!(d.budget.count, 4);
    assert_eq!(d.ask(&digest(4)), None);
    // the same from a stored count and last digest, as a signer without a list of records keeps them
    let kept = Budget { limit: 4, count: d.budget.count, last: d.budget.last };
    assert_eq!(kept, replay(4, &d.records).unwrap());
    // no records: a new budget
    assert_eq!(replay(4, &[]).unwrap(), Budget::new(4));
    // damaged records: a length that is no multiple of 32, and more records than the limit
    assert!(replay(4, &d.records[..33]).is_err());
    let mut over = d.records.clone();
    over.extend_from_slice(&digest(5));
    assert!(replay(4, &over).is_err());
    assert!(replay(5, &over).is_ok());
}

type Work<'a> = &'a mut (dyn FnMut() + Send);

/// The shape of the board's `Platform::both`: a method with its own state.
trait Platform {
    fn both(&mut self, here: Work<'_>, there: Work<'_>);
}

/// Two threads, and how often it was asked.
struct Threads(usize);

impl Platform for Threads {
    fn both(&mut self, here: Work<'_>, there: Work<'_>) {
        self.0 += 1;
        two_cores(here, there);
    }
}

/// Over two cores the same bytes as on one, whatever the order of the two halves: the exit test's
/// signatures, which upstream's reference signer made.
#[test]
fn over_two_cores_the_same_bytes() {
    let v = load(L160_EXIT);
    let key = key();
    let mut b = Budget::new(20);
    let mut platform = Threads(0);
    for s in v["signatures"].as_array().unwrap() {
        let (label, hash, want) = (str_(&s["label"]), arr::<32>(&s["digest"]), bytes(&s["sig"]));
        read(&mut b, &hash).unwrap();
        let one = sign(&key, &b, &hash).unwrap();
        assert!(matches!(&one, Step::Signed(x) if x.signature() == want), "{label}");
        let in_order = sign_spread(&key, &b, &hash, &mut |here, there| {
            here();
            there();
        });
        assert_eq!(in_order.as_ref(), Ok(&one), "{label}, in order");
        let reversed = sign_spread(&key, &b, &hash, &mut |here, there| {
            there();
            here();
        });
        assert_eq!(reversed.as_ref(), Ok(&one), "{label}, in reverse order");
        let at_once = sign_spread(&key, &b, &hash, &mut |here, there| platform.both(here, there));
        assert_eq!(at_once.as_ref(), Ok(&one), "{label}, at the same time");
    }
    // at least one round of the search and the parts, for each signature
    assert!(platform.0 >= 20);
}

#[test]
fn over_two_cores_at_other_kept_levels() {
    let seed: [u8; 32] = arr(&load(L160_EXIT)["keys"]["device"]["seed"]);
    let b = Budget { limit: 5, count: 1, last: Some(digest(1)) };
    let want = sign(&key(), &b, &digest(1)).unwrap();
    for level in [0, 2, 3, 7, 10] {
        let key = Key::new(&seed, Profile::Standard, level).unwrap();
        assert_eq!(sign_spread(&key, &b, &digest(1), &mut |h, t| two_cores(h, t)).as_ref(), Ok(&want), "level {level}");
    }
}

/// The machine's answer comes first and is the one `sign` gives. Without a signature no work is
/// given to the cores.
#[test]
fn over_two_cores_the_same_budget() {
    let key = key();
    let mut never = |_: Work<'_>, _: Work<'_>| panic!("no signature here");
    let mut b = Budget::new(2);
    assert_eq!(sign_spread(&key, &b, &digest(1), &mut never), Ok(Step::Write(digest(1))));
    read(&mut b, &digest(1)).unwrap();
    assert_eq!(sign_spread(&key, &b, &digest(2), &mut never), Ok(Step::Write(digest(2))));
    let first = sign_spread(&key, &b, &digest(1), &mut |h, t| two_cores(h, t));
    assert!(matches!(&first, Ok(Step::Signed(_))));
    assert_eq!(first, sign(&key, &b, &digest(1)));
    read(&mut b, &digest(2)).unwrap();
    // spent: only the digest recorded last still signs
    assert_eq!(sign_spread(&key, &b, &digest(3), &mut never), Ok(Step::Spent));
    assert_eq!(sign_spread(&key, &b, &digest(1), &mut never), Ok(Step::Spent));
    assert!(matches!(sign_spread(&key, &b, &digest(2), &mut |h, t| two_cores(h, t)), Ok(Step::Signed(_))));
    // a budget that no records of this key give
    for bad in [
        Budget::new(l::STANDARD_LIMIT + 1),
        Budget { limit: l::AUTOMATED_LIMIT, count: 1, last: Some(digest(1)) },
        Budget { limit: 5, count: 6, last: Some(digest(1)) },
        Budget { limit: 5, count: 0, last: Some(digest(1)) },
    ] {
        assert_eq!(sign_spread(&key, &bad, &digest(1), &mut never), sign(&key, &bad, &digest(1)), "{bad:?}");
        assert!(sign_spread(&key, &bad, &digest(1), &mut never).is_err(), "{bad:?}");
    }
    // a wrong cache: the error of `sign`
    let wrong = key.kept_nodes().iter().map(|n| n.map(|x| !x)).collect();
    let seed: [u8; 32] = arr(&load(L160_EXIT)["keys"]["device"]["seed"]);
    let bad = Key::from_nodes(&seed, Profile::Standard, l::DEFAULT_KEPT_LEVEL, wrong).unwrap();
    let b = Budget { limit: 5, count: 1, last: Some(digest(1)) };
    let e = sign_spread(&bad, &b, &digest(1), &mut |h, t| two_cores(h, t));
    assert_eq!(e, Err(Error::SelfCheck("a kept node of the stateless key")));
    assert_eq!(e, sign(&bad, &b, &digest(1)));
}

/// A `both` that does not keep its promise at one of its calls, whichever: a half left out gives
/// an error, also when the other half runs twice, and a half run again gives the right signature.
/// Never another signature: a second one for the same digest would not be counted.
#[test]
fn a_both_that_misbehaves() {
    let key = key();
    // how often each half runs at the bad call
    let modes: [(usize, usize); 8] = [(0, 0), (1, 0), (0, 1), (2, 0), (0, 2), (2, 1), (1, 2), (2, 2)];
    let mut skipped_hits = 0;
    for t in 1..=4 {
        let d = digest(t);
        let b = Budget { limit: 5, count: 1, last: Some(d) };
        let want = sign(&key, &b, &d);
        let mut calls = 0;
        let good = sign_spread(&key, &b, &d, &mut |h, t| {
            calls += 1;
            two_cores(h, t)
        });
        assert_eq!(good, want);
        for bad in 0..calls {
            for (first, second) in modes {
                let mut call = 0;
                let got = sign_spread(&key, &b, &d, &mut |here, there| {
                    let (first, second) = if call == bad { (first, second) } else { (1, 1) };
                    call += 1;
                    (0..second).for_each(|_| there());
                    (0..first).for_each(|_| here());
                });
                if first == 0 || second == 0 {
                    assert_eq!(got, Err(Error::Invalid("one of the two halves of a signature did not run")));
                    // the call where the least hit is: without this error, a later hit would sign
                    skipped_hits += (bad + 2 == calls) as usize;
                } else {
                    assert_eq!(got, want, "call {bad} of {calls}: {first} and {second} runs");
                }
            }
        }
        // the halves swapped at every call: each still does its own work
        assert_eq!(sign_spread(&key, &b, &d, &mut |h, t| two_cores(t, h)), want);
    }
    assert_eq!(skipped_hits, 4 * 5);
}
