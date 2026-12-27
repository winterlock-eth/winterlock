//! What a computer can do between the user's look at a screen and the end of a press. The firmware's
//! loop is run here: samples of the two buttons, with frames between them.
mod common;

use common::*;
use winterlock_board::proto::{Code, ty};

/// The firmware's loop: the buttons are sampled every `every` milliseconds.
struct Desk {
    b: TestBoard,
    now: u64,
    every: u64,
}

impl Desk {
    /// Keeps the two buttons like this for `ms`.
    fn keep(&mut self, ms: u64, left: bool, right: bool) {
        for _ in 0..ms.div_ceil(self.every) {
            self.now += self.every;
            self.b.sample(self.now, left, right);
        }
    }
}

const BUSY: u8 = Code::Busy as u8;

/// A board at home, and two payments: one that the user wants to see, and one that they don't.
fn desk(every: u64) -> (Desk, Vec<u8>, Vec<u8>) {
    let (flash, stamp) = ready_flash();
    let mut b = boot(Shared::from(flash));
    unlock(&mut b);
    let vote = Enrol::default().vote(stamp);
    let pay = |value| {
        vote.tx(&Tx {
            value,
            ..Default::default()
        })
    };
    let mut d = Desk { b, now: 0, every };
    d.keep(50, false, false);
    (
        d,
        pay(10_000_000_000_000_000),
        pay(100_000_000_000_000_000_000),
    )
}

/// The computer swaps the request while the user presses: the old one is cancelled, and the new one
/// is sent again and again until the board takes it. Whenever that happens in a press or a hold, and
/// however slowly the board samples its buttons, the new request's first page is seen: no press that
/// began before it was shown turns it, and none that was meant for the old one brings it up.
#[test]
fn a_swapped_request_starts_at_its_first_page() {
    for every in [1, 7, 80, 160] {
        for hold in [false, true] {
            let press = if hold { 1_400 } else { 100.max(3 * every) };
            for at in (0..=press + 60).step_by(if hold { 97 } else { 13 }) {
                let (mut d, small, big) = desk(every);
                ask(&mut d.b, 2, &small);
                d.keep(2_000, false, false);
                assert_eq!(text(&d.b)[1], "0.01 ETH");
                // the swap, `at` milliseconds into the press
                let before = at.min(press);
                d.keep(before, hold, true);
                d.keep(at - before, false, false);
                let turned = d.b.screen().corner == "2/4";
                request(&mut d.b, ty::CANCEL, 3, &[]);
                assert_eq!(
                    (title(&d.b), error(&d.b, 2).0),
                    ("Cancelled", Code::Cancelled as u8)
                );
                ask(&mut d.b, 4, &big);
                assert_eq!(error(&d.b, 4).0, BUSY, "{at} of {press}, turned {turned}");
                d.keep(press - before, hold, true);
                d.keep(200, false, false);
                // another impatient press of the same button
                d.keep(press.min(100), false, true);
                d.keep(200, false, false);
                ask(&mut d.b, 5, &big);
                assert_eq!((title(&d.b), error(&d.b, 5).0), ("Cancelled", BUSY));
                // the user leaves the screen that says so, and keeps holding a while
                let mut taken = None;
                for t in 0..3_000 / every {
                    d.keep(every, true, true);
                    if taken.is_none() {
                        d.b.platform.sent.clear();
                        ask(&mut d.b, 6, &big);
                        if answer(&d.b, 6).is_none() {
                            taken = Some(t * every);
                        }
                    }
                }
                assert!(
                    taken.is_some_and(|t| t >= 900),
                    "a second's hold: {taken:?}"
                );
                d.keep(200, false, false);
                assert_eq!(
                    (text(&d.b)[1].as_str(), d.b.screen().corner.as_str()),
                    ("100 ETH", "1/4")
                );
                assert_eq!(d.b.store().keys()[0].budget.count, 0);
            }
        }
    }
}

/// A request that arrives while the user presses a button on the home screen: that press is for the
/// menu, and it doesn't turn the request's page.
#[test]
fn a_press_from_before_a_review_does_not_count_for_it() {
    for every in [1, 80] {
        for hold in [false, true] {
            for at in (1..200).step_by(9) {
                let (mut d, small, _) = desk(every);
                d.keep(at, hold, true);
                ask(&mut d.b, 2, &small);
                d.keep(2_000, hold, true);
                d.keep(200, false, false);
                assert_eq!(
                    (title(&d.b), d.b.screen().corner.as_str()),
                    ("Send test ETH", "1/4")
                );
                // the next press counts
                d.keep(100.max(2 * every), false, true);
                d.keep(200, false, false);
                assert_eq!(d.b.screen().corner, "2/4");
            }
        }
    }
}

/// The page that is held repeats what is signed, so a page that was passed too fast is seen again.
#[test]
fn the_last_page_repeats_the_amount() {
    let (mut d, _, big) = desk(1);
    ask(&mut d.b, 2, &big);
    d.keep(500, false, false);
    for _ in 0..3 {
        d.keep(100, false, true);
        d.keep(100, false, false);
    }
    assert_eq!(text(&d.b)[..3], ["Send it? [4/4]", "100 ETH", "Nonce 7"]);
    d.keep(1_100, true, true);
    assert_eq!(answer(&d.b, 2).unwrap().ty, ty::A_REPLY);
}

/// The board takes a request on its home screen only: nothing that the user reads or answers is
/// replaced, and STATUS says that it is busy.
#[test]
fn a_request_waits_for_the_home_screen() {
    use winterlock_board::input::Button::{Both, Left, Right};
    let (flash, stamp) = ready_flash();
    let vote = Enrol::default().vote(stamp);
    let mut b = boot(Shared::from(flash));
    unlock(&mut b);
    for (way, screen) in [
        (&[Right][..], "Menu"),
        (&[Right, Both], "Key check code"),
        (&[Right, Right, Both], "Erase board?"),
    ] {
        press(&mut b, way);
        let s = status(&mut b);
        assert_eq!((title(&b), s.busy, s.state), (screen, 1, 2));
        assert_eq!(refuses(&mut b, &vote.pay(1)).0, BUSY);
        assert_eq!(refuses(&mut b, &Enrol::shared().bytes()).0, BUSY);
        while title(&b) != "Winterlock" {
            // back out: no erase
            let item = text(&b).iter().any(|l| l == "> Back");
            b.button(if item { Both } else { Left });
        }
        assert_eq!(status(&mut b).busy, 0);
    }
    sign(&mut b, 2, &vote.pay(1));
}
