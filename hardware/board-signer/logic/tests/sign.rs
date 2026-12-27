//! Signing: a digest is reviewed, recorded, read back and signed; the budget counts every record,
//! also after a restart.
mod common;

use common::*;
use winterlock_board::Statement;
use winterlock_board::board::SPENT;
use winterlock_board::input::Button::{Both, Left, Right};
use winterlock_board::keys;
use winterlock_board::proto::{Code, ty};
use winterlock_board::store::{MAX_KEYS, Phase};
use winterlock_core::leansphincs160_budget::replay;
use winterlock_core::slip28;

fn counts(b: &TestBoard) -> Vec<u64> {
    b.store().keys().iter().map(|k| k.budget.count).collect()
}

#[test]
fn a_digest_signs_again_with_the_same_bytes_and_no_second_record() {
    let mut b = boot(Shared::new());
    setup(&mut b, 1, [9; 32], PIN);
    let (a, other) = ([0xA1; 32], [0xB2; 32]);
    let first = sign(&mut b, 2, 0, a);
    assert_eq!(first.len(), 6812);
    // the core's key makes the same bytes
    let (entropy, _) = {
        let mut store = winterlock_board::store::Store::open(b.platform.flash.snapshot())
            .unwrap()
            .0;
        store.key_parts(0).unwrap()
    };
    assert_eq!(
        first,
        slip28::leansphincs160_device_key(&entropy.0)
            .unwrap()
            .member_proof(&a)
            .unwrap()
    );
    let used = b.store().usage().0;
    assert_eq!(sign(&mut b, 3, 0, a), first);
    assert_eq!(
        (counts(&b), b.store().usage().0),
        (vec![1], used),
        "nothing written"
    );
    // also after a restart, which writes only its PIN try and the right PIN
    let mut b = restart(&b);
    unlock(&mut b);
    assert_eq!(sign(&mut b, 4, 0, a), first);
    assert_eq!((counts(&b), b.store().usage().0), (vec![1], used + 24));
    // another digest is a record, and so is the first one after it
    assert_ne!(sign(&mut b, 5, 0, other), first);
    assert_eq!(b.store().usage().0, used + 24 + 44);
    assert_eq!(sign(&mut b, 6, 0, a), first);
    assert_eq!(counts(&b), [3]);
}

/// The budget at its limit: the last digest still signs, no other does, and no restart changes it.
#[test]
fn a_key_stops_at_its_limit() {
    let limit = 4;
    let mut b = boot_with(Shared::new(), limit);
    setup(&mut b, 1, [9; 32], PIN);
    for d in 0..4 {
        assert_eq!(counts(&b), [d as u64]);
        sign(&mut b, 2, 0, [d; 32]);
        b = restart(&b);
        let budget = replay(limit, &(0..=d).flat_map(|d| [d; 32]).collect::<Vec<_>>()).unwrap();
        assert_eq!(
            b.store().keys()[0].budget,
            budget,
            "a start reads every record again"
        );
        unlock(&mut b);
    }
    let used = b.store().usage().0;
    let last = sign(&mut b, 3, 0, [3; 32]);
    for d in [[0; 32], [2; 32], [9; 32]] {
        let refused = b.review(4, statement(0, d)).unwrap_err();
        assert_eq!((refused.code, refused.text), (Code::Refused, SPENT));
    }
    assert_eq!(sign(&mut b, 5, 0, [3; 32]), last);
    assert_eq!(
        (b.store().usage().0, status(&mut b).keys[0].1),
        (used, 4),
        "nothing written"
    );
}

/// Only the last page's confirmation signs. Every other way out leaves nothing behind.
#[test]
fn a_review_signs_only_when_its_last_page_is_confirmed() {
    let (flash, _) = ready_flash();
    let mut b = boot(Shared::from(flash));
    unlock(&mut b);
    let ops = b.platform.flash.ops();
    let three = || {
        let pages = vec![
            page("Pay", &["1 ETH"]),
            page("To", &["0x12", "34"]),
            page("Sign it?", &[]),
        ];
        Statement {
            slot: 0,
            digest: [7; 32],
            pages,
        }
    };
    b.review(2, three()).unwrap();
    assert_eq!(status(&mut b).busy, 1);
    assert_eq!(b.review(3, three()).unwrap_err().code, Code::Busy);
    // holds on earlier pages do nothing; left goes back
    press(&mut b, &[Both, Right, Both, Right, Right, Left, Left]);
    assert_eq!(
        (
            title(&b),
            b.screen().corner.as_str(),
            b.screen().right.as_str()
        ),
        ("Pay", "1/3", "next >")
    );
    b.button(Left);
    assert_eq!(
        (title(&b), error(&b, 2).0),
        ("Rejected", Code::Rejected as u8)
    );
    b.button(Right);
    // cancelled by the app on the last page: the hold that follows signs nothing
    b.review(4, three()).unwrap();
    press(&mut b, &[Right, Right]);
    assert_eq!(b.screen().right, "hold both: sign");
    request(&mut b, ty::CANCEL, 5, &[]);
    b.button(Both);
    assert_eq!(
        (title(&b), error(&b, 4).0),
        ("Winterlock", Code::Cancelled as u8)
    );
    // a review the board can't show whole, or that one hold could confirm, isn't shown
    let long = "1234567890123456789012";
    for pages in [
        vec![],
        vec![page("Sign it?", &[])],
        vec![page("Pay", &[long]), page("Sign it?", &[])],
        vec![
            page("Pay", &["1", "2", "3", "4", "5"]),
            page("Sign it?", &[]),
        ],
        vec![page(&long[..18], &[]), page("Sign it?", &[])],
        vec![page("Pay", &["to b\u{fc}cher.eth"]), page("Sign it?", &[])],
        vec![page("Pay", &["1\n2"]), page("Sign it?", &[])],
    ] {
        assert_eq!(
            b.review(
                6,
                Statement {
                    slot: 0,
                    digest: [7; 32],
                    pages
                }
            )
            .unwrap_err()
            .code,
            Code::Refused
        );
    }
    assert_eq!(
        b.review(7, statement(1, [7; 32])).unwrap_err().code,
        Code::Refused,
        "no such key"
    );
    assert!(b.take_signed().is_none());
    assert_eq!(
        (b.platform.flash.ops(), counts(&b)),
        (ops, vec![0]),
        "nothing written"
    );
    // a signature that isn't taken is gone when the next review starts
    confirm(&mut b, 8, 0, [7; 32]).unwrap();
    b.button(Right);
    b.review(9, three()).unwrap();
    assert!(b.take_signed().is_none());
}

/// Further keys: a key of their own and a budget of their own, in the order of their slots.
#[test]
fn each_slot_has_its_own_key_and_budget() {
    let mut b = boot(Shared::new());
    b.platform.threads = true;
    let first = setup(&mut b, 1, [9; 32], PIN);
    assert_eq!(b.add_key(&[9; 32]), Ok(1));
    assert_eq!(title(&b), "Winterlock");
    let keys: Vec<_> = b.store().keys().iter().map(|k| k.public_key).collect();
    assert!(keys[0] == first && keys[1] != first);
    let d = [5; 32];
    let (p0, p1) = (sign(&mut b, 2, 0, d), sign(&mut b, 3, 1, d));
    assert_eq!((&p0[..40], &p1[..40]), (&keys[0][..], &keys[1][..]));
    assert_eq!(counts(&b), [1, 1]);
    // the last digest of each slot still signs after the other slot recorded one
    assert_eq!(sign(&mut b, 4, 0, d), p0);
    sign(&mut b, 5, 1, [6; 32]);
    let mut b = restart(&b);
    unlock(&mut b);
    assert_eq!((counts(&b), sign(&mut b, 6, 0, d)), (vec![1, 2], p0));
    // the menu shows both codes
    press(&mut b, &[Right, Both]);
    assert_eq!(
        (b.screen().corner.as_str(), b.screen().right.as_str()),
        ("1/2", "next key >")
    );
    b.button(Right);
    assert_eq!(
        text(&b)[1..5].join(" "),
        keys::check_code(&keys[1]).join(" ")
    );
    assert_eq!(b.screen().corner, "2/2");
    press(&mut b, &[Left, Left, Left, Both]);
    assert_eq!((title(&b), MAX_KEYS), ("Winterlock", 4));
}

#[test]
fn a_full_board_makes_no_further_key() {
    let mut b = boot(Shared::from(winterlock_board::sim::SimFlash::new(24)));
    setup(&mut b, 1, [9; 32], PIN);
    for slot in 1..MAX_KEYS as u8 {
        assert_eq!(b.add_key(&[slot; 32]), Ok(slot));
    }
    assert_eq!(b.add_key(&[9; 32]).unwrap_err().code, Code::Refused);
    let b = restart(&b);
    assert_eq!((b.store().phase(), counts(&b)), (Phase::Ready, vec![0; 4]));
}
