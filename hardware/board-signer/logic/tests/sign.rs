//! Signing: an approved request's digest is recorded, read back and signed; the budget counts every
//! record, also after a restart. The bench checks each record at the moment its signature leaves.
mod common;

use common::*;
use winterlock_board::board::requests::SPENT;
use winterlock_board::input::Button::{Both, Left, Right};
use winterlock_board::proto::{Code, ty};
use winterlock_core::leansphincs160::{key_material, verify_proof};
use winterlock_core::leansphincs160_budget::replay;
use winterlock_request::Request;

fn counts(b: &TestBoard) -> Vec<u64> {
    b.store().keys().iter().map(|k| k.budget.count).collect()
}

fn digest(raw: &[u8]) -> [u8; 32] {
    Request::parse(raw, None).unwrap().vote_digest().unwrap().1
}

/// An unlocked board with one key, and the vote of that key.
fn ready(limit: u64) -> (TestBoard, Vote) {
    let (flash, stamp) = ready_flash();
    let mut b = boot_with(Shared::from(flash), limit);
    unlock(&mut b);
    (b, Enrol::default().vote(stamp))
}

#[test]
fn a_request_signs_again_with_the_same_bytes_and_no_second_record() {
    let (mut b, vote) = ready(100);
    let (one, two) = (vote.pay(1), vote.pay(2));
    let first = sign(&mut b, 2, &one);
    // the core's key makes the same bytes
    assert_eq!(first, a_key().member_proof(&digest(&one)).unwrap());
    let used = b.store().usage().0;
    assert_eq!(sign(&mut b, 3, &one), first);
    assert_eq!(
        (counts(&b), b.store().usage().0),
        (vec![1], used),
        "nothing written"
    );
    // also after a restart, which writes only its PIN try and the right PIN
    let mut b = restart(&b);
    unlock(&mut b);
    assert_eq!(sign(&mut b, 4, &one), first);
    assert_eq!((counts(&b), b.store().usage().0), (vec![1], used + 24));
    // another request is a record, and so is the first one after it
    assert_ne!(sign(&mut b, 5, &two), first);
    assert_eq!(b.store().usage().0, used + 24 + 44);
    assert_eq!(sign(&mut b, 6, &one), first);
    assert_eq!(counts(&b), [3]);
}

/// The budget at its limit: the last request still signs, no other does, and no restart changes it.
#[test]
fn a_key_stops_at_its_limit() {
    let limit = 4;
    let (mut b, vote) = ready(limit);
    let mut records = Vec::new();
    for nonce in 0..4 {
        assert_eq!(counts(&b), [nonce]);
        sign(&mut b, 2, &vote.pay(nonce));
        records.extend(digest(&vote.pay(nonce)));
        b = restart(&b);
        let budget = replay(limit, &records).unwrap();
        assert_eq!(
            b.store().keys()[0].budget,
            budget,
            "a start reads every record again"
        );
        unlock(&mut b);
    }
    let used = b.store().usage().0;
    let last = sign(&mut b, 3, &vote.pay(3));
    for raw in [
        vote.pay(0),
        vote.pay(2),
        vote.pay(9),
        vote.message(b"hello"),
    ] {
        assert_eq!(refuses(&mut b, &raw), (Code::Refused as u8, SPENT.into()));
    }
    assert_eq!(sign(&mut b, 5, &vote.pay(3)), last);
    assert_eq!(
        (b.store().usage().0, status(&mut b).keys[0].1),
        (used, 4),
        "nothing written"
    );
    // an enrolment's proof counts too: its key is spent, and a new date would be another record
    assert_eq!(
        refuses(&mut b, &Enrol::default().bytes()),
        (Code::Refused as u8, SPENT.into())
    );
}

/// Only the last page's confirmation signs. Every other way out leaves nothing behind.
#[test]
fn a_review_signs_only_when_its_last_page_is_confirmed() {
    let (mut b, vote) = ready(100);
    let ops = b.platform.flash.ops();
    // four pages: amount, to, from, sign
    ask(&mut b, 2, &vote.pay(1));
    assert_eq!(status(&mut b).busy, 1);
    assert_eq!(
        approve(&mut b, 3, &vote.pay(2)).unwrap_err().0,
        Code::Busy as u8
    );
    // holds on earlier pages do nothing; left goes back
    press(&mut b, &[Both, Right, Both, Right, Right, Left, Left, Left]);
    let s = b.screen();
    assert_eq!(
        (
            title(&b),
            s.corner.as_str(),
            s.right.as_str(),
            s.left.as_str()
        ),
        ("Send test ETH", "1/4", "next >", "< reject")
    );
    b.button(Left);
    assert_eq!(
        (title(&b), error(&b, 2).0),
        ("Rejected", Code::Rejected as u8)
    );
    b.button(Right);
    // cancelled by the app on the last page: the hold that follows signs nothing, and only a hold
    // leaves the screen that says so
    ask(&mut b, 4, &vote.pay(1));
    read_pages(&mut b);
    request(&mut b, ty::CANCEL, 5, &[]);
    assert_eq!(
        (title(&b), error(&b, 4).0),
        ("Cancelled", Code::Cancelled as u8)
    );
    press(&mut b, &[Right, Left, Right]);
    assert_eq!((status(&mut b).busy, title(&b)), (1, "Cancelled"));
    b.button(Both);
    assert_eq!((status(&mut b).busy, title(&b)), (0, "Winterlock"));
    // on the last page a press of the right button isn't an approval
    ask(&mut b, 6, &vote.pay(1));
    read_pages(&mut b);
    b.button(Right);
    assert_eq!(
        (title(&b), b.platform.flash.ops(), counts(&b)),
        ("Send it?", ops, vec![0])
    );
    assert!(b.platform.sent.iter().all(|f| f.ty != ty::A_REPLY));
    b.button(Both);
    // what was signed stays on the screen until the user leaves it
    assert_eq!(
        text(&b),
        [
            "Signed",
            "0.5 ETH",
            "Nonce 1",
            "Sepolia",
            "No network fee",
            " | next >"
        ]
    );
    assert_eq!(
        (counts(&b), approve(&mut b, 7, &vote.pay(2)).unwrap_err().0),
        (vec![1], Code::Busy as u8)
    );
    b.button(Right);
    sign(&mut b, 8, &vote.pay(2));
}

/// Two keys: a budget of their own, and each signs its own place's votes.
#[test]
fn each_slot_has_its_own_key_and_budget() {
    let mut b = boot(Shared::from(empty_flash()));
    b.platform.threads = true;
    unlock(&mut b);
    let mut votes = Vec::new();
    for (id, e) in [(2, Enrol::default()), (3, Enrol::shared())] {
        let raw = e.bytes();
        let made = material(&approve(&mut b, id, &raw).unwrap());
        let stamp = Request::parse(&raw, None)
            .unwrap()
            .registration(made)
            .unwrap();
        votes.push((made, e.vote(stamp).pay(1)));
    }
    assert_ne!(votes[0].0, votes[1].0);
    let proofs: Vec<_> = votes.iter().map(|(_, raw)| sign(&mut b, 4, raw)).collect();
    for ((material, raw), proof) in votes.iter().zip(&proofs) {
        assert_eq!(key_material(proof[..40].try_into().unwrap()), *material);
        assert!(verify_proof(material, &digest(raw), proof));
    }
    assert_eq!(counts(&b), [2, 2]);
    // the last digest of each key still signs after the other key recorded one
    assert_eq!(sign(&mut b, 5, &votes[0].1), proofs[0]);
    let mut b = restart(&b);
    unlock(&mut b);
    assert_eq!(
        (sign(&mut b, 6, &votes[1].1), counts(&b)),
        (proofs[1].clone(), vec![2, 2])
    );
    // the menu shows both keys, each with its Safe
    press(&mut b, &[Right, Both]);
    let mut titles = Vec::new();
    for _ in 0..5 {
        titles.push(format!("{} {}", title(&b), b.screen().corner));
        b.button(Right);
    }
    assert_eq!(
        titles,
        [
            "Key check code 1/2",
            "Key for Safe 1/2",
            "Key check code 2/2",
            "Key for Safe 2/2",
            "Key for Safe 2/2"
        ]
    );
}
