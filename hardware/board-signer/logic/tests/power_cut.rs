//! Power cuts at every flash write and erase of every flow that writes: the first start, setup, a
//! further key, unlock and signing, the third wrong PIN, erases. Each flow runs once to count its
//! flash operations, then once per operation and torn pattern with the power cut during it (that
//! write or erase is left torn), and the board starts again from the bytes left behind. Then
//! writes that fail with the power on: one that doesn't stick, one the flash ignores or tears.
//!
//! What must hold after every cut:
//! - every signature that left the board has its digest's record in the flash (common::take checks
//!   it at the moment each one leaves, and the ledger here after the cut)
//! - the board comes back set up as it was, or blank with nothing of the earlier log left in the
//!   flash; never half set up, never with fewer wrong PINs counted, never damaged
//! - the budget a start reads is the one that the records before the cut give, and the request that
//!   was cut can be made again
//! - only an erase that was cut in the last sector it had to erase, and an erase of other data, ask
//!   to be confirmed again
mod common;

use common::*;
use winterlock_board::Board;
use winterlock_board::input::Button::{Both, Right};
use winterlock_board::keys;
use winterlock_board::platform::Secret;
use winterlock_board::proto::Code;
use winterlock_board::sim::{SimFlash, WriteFault};
use winterlock_board::store::{KEY_LIMIT, KeySlot, NewKey, Other, Phase, Store};
use winterlock_core::leansphincs160_budget::replay;

/// Runs `flow` with no cut and returns how many flash operations it did; then once for each
/// operation and pattern with the power cut during it, and calls `after` with the flash as the cut
/// left it, the operation's number, and what `flow` gave.
fn sweep<T>(
    name: &str,
    base: &SimFlash,
    patterns: u64,
    flow: impl Fn(Shared) -> T,
    mut after: impl FnMut(Shared, u64, T),
) -> u64 {
    let whole = Shared::from(base.reboot());
    flow(whole.clone());
    let total = whole.ops();
    assert!(total > 0, "{name}: the flow writes");
    for n in 0..total {
        for pattern in 0..patterns {
            let mut flash = base.reboot();
            flash.cut_after(n, n.wrapping_mul(7919) + 1 + pattern * 104_729);
            let cut = Shared::from(flash);
            let got = flow(cut.clone());
            assert!(cut.off(), "{name}: the cut at {n} happened");
            after(Shared::from(cut.snapshot()), n, got);
        }
    }
    println!("{name}: {total} flash operations, a cut at each, {patterns} patterns");
    total
}

/// A board on this flash, if the power lasts until it has started.
fn start(flash: Shared) -> Option<TestBoard> {
    Board::new(flash.clone(), TestPlatform::new(flash), "test").ok()
}

fn alive(b: &TestBoard) -> bool {
    !b.platform.flash.off()
}

/// A blank board's flash holds its format mark and nothing else.
fn nothing_left(flash: &Shared, n: u64) {
    let mem = flash.snapshot().mem;
    assert!(
        mem[..4] != [0xFF; 4] && mem[24..].iter().all(|&x| x == 0xFF),
        "cut at {n}: something of the earlier log is left"
    );
}

/// Stored keys without the work of making them: the store doesn't look at what they hold.
fn stored(fill: u8) -> (Secret, Vec<[u8; 20]>) {
    (Secret([fill; 32]), vec![[fill; 20]; keys::NODES])
}

fn new_key(parts: &(Secret, Vec<[u8; 20]>)) -> NewKey<'_> {
    NewKey {
        public_key: [0x5A; 40],
        entropy: &parts.0,
        nodes: &parts.1,
    }
}

#[test]
fn the_first_start_survives_a_cut() {
    for used in [false, true] {
        // a blank flash, and one with a torn format mark from an earlier cut
        let mut base = SimFlash::new(SECTORS);
        if used {
            let mut f = base.reboot();
            f.cut_after(1, 3);
            let cut = Shared::from(f);
            assert!(start(cut.clone()).is_none());
            base = cut.snapshot();
            assert_ne!(base.mem[..24], [0xFF; 24]);
        }
        sweep("first start", &base, 32, start, |flash, n, _| {
            let b = boot(flash.clone());
            assert_eq!(b.store().phase(), Phase::Blank, "cut at {n}");
            nothing_left(&flash, n);
        });
    }
}

/// The setup's records, at the store: every cut leaves a blank board or the whole setup.
#[test]
fn a_stored_setup_is_whole_or_gone() {
    let base = {
        let flash = Shared::new();
        boot(flash.clone());
        flash.snapshot()
    };
    let parts = stored(0x11);
    let flow = |flash: Shared| {
        Store::open(flash)
            .unwrap()
            .0
            .setup(&new_key(&parts), &[3; 32], &[4; 32])
            .is_ok()
    };
    let whole = {
        let flash = Shared::from(base.reboot());
        assert!(flow(flash.clone()));
        Store::open(flash).unwrap().0.keys().to_vec()
    };
    let (mut ready, mut blank) = (0, 0);
    let ops = sweep("stored setup", &base, 8, flow, |flash, n, done| {
        assert!(!done);
        let (st, _) = Store::open(flash.clone()).unwrap();
        match st.phase() {
            Phase::Ready => {
                assert_eq!(
                    (st.keys(), st.tries(), *st.pin().unwrap()),
                    (&whole[..], 0, ([3; 32], [4; 32]))
                );
                ready += 1;
            }
            Phase::Blank => {
                nothing_left(&flash, n);
                blank += 1;
            }
            p => panic!("cut at {n}: {p:?}"),
        }
    });
    assert_eq!(ops, 46, "KEY in 42 writes, PIN and READY in two each");
    assert!(blank > 0, "{ready} whole, {blank} blank");
}

/// The setup through the screens: the same, and the board takes a new setup after a cut.
#[test]
fn a_setup_survives_a_cut_anywhere() {
    let base = SimFlash::new(SECTORS);
    let (_, key) = ready_flash();
    let flow = |flash: Shared| {
        if let Some(mut b) = start(flash) {
            b.platform.threads = true;
            start_setup(&mut b, 1, [9; 32], PIN);
            assert!(
                alive(&b) || answer(&b, 1).unwrap().ty == winterlock_board::proto::ty::A_ERROR,
                "no key left the board"
            );
        }
    };
    sweep("setup", &base, 1, flow, |flash, n, _| {
        let mut b = boot(flash.clone());
        if b.store().phase() == Phase::Ready {
            unlock(&mut b);
            assert_eq!(b.store().keys()[0].public_key, key, "cut at {n}");
        } else {
            assert_eq!(b.store().phase(), Phase::Blank, "cut at {n}");
            nothing_left(&flash, n);
            if title(&b) == "Erased" {
                b.button(Right);
            }
            // making the key takes most of the test's time
            if n % 8 == 0 {
                assert_eq!(setup(&mut b, 2, [9; 32], PIN), key, "cut at {n}");
            }
        }
    });
}

/// A further key: the board has it whole or not at all, and the slot is free for the next one.
#[test]
fn a_further_key_is_whole_or_absent() {
    let base = {
        let flash = Shared::from(SimFlash::new(24));
        let (mut st, _) = Store::open(flash.clone()).unwrap();
        st.setup(&new_key(&stored(1)), &[3; 32], &[4; 32]).unwrap();
        st.record(0, &[8; 32]).unwrap();
        flash.snapshot()
    };
    let two = stored(2);
    let flow = |flash: Shared| {
        let mut st = Store::open(flash).unwrap().0;
        st.add_key(&new_key(&two)).is_ok() && st.record(1, &[9; 32]).is_ok()
    };
    let (mut without, mut with) = (0, 0);
    sweep("further key", &base, 8, flow, |flash, n, _| {
        let (mut st, _) = Store::open(flash).unwrap();
        assert_eq!(st.phase(), Phase::Ready, "cut at {n}");
        assert_eq!(
            (st.keys()[0].budget.count, st.keys()[0].budget.last),
            (1, Some([8; 32]))
        );
        if st.keys().len() == 1 {
            without += 1;
            assert_eq!(st.add_key(&new_key(&two)), Ok(1), "cut at {n}");
        } else {
            with += 1;
        }
        let (entropy, nodes) = st.key_parts(1).unwrap();
        assert!(entropy.0 == two.0.0 && nodes == two.1, "cut at {n}");
        st.record(1, &[10; 32]).unwrap();
    });
    assert!(without > 0 && with > 0);
}

/// Unlock, then five signatures of four digests, one of them twice in a row: every cut leaves the
/// records of whatever was signed, and the request that was cut signs with the bytes it would have
/// had.
#[test]
fn no_signature_leaves_without_its_record() {
    let (base, _) = ready_flash();
    let digests = [[0xA1; 32], [0xB2; 32], [0xC3; 32], [0xC3; 32], [0xD4; 32]];
    // the records that the first n signatures have
    let records = |n: usize| {
        let mut r = digests[..n].to_vec();
        r.dedup();
        r
    };
    let proofs: Vec<Vec<u8>> = {
        let mut b = boot(Shared::from(base.reboot()));
        unlock(&mut b);
        digests.iter().map(|&d| sign(&mut b, 1, 0, d)).collect()
    };
    let flow = |flash: Shared| {
        let mut left = Vec::new();
        let mut b = start(flash).expect("the start writes nothing");
        enter_pin(&mut b, PIN);
        for d in digests {
            if !alive(&b) {
                break;
            }
            confirm(&mut b, 2, 0, d).unwrap();
            left.extend(b.take_signed());
            b.button(Right);
        }
        left
    };
    let mut recorded = [0; 4];
    let ops = sweep("sign", &base, 8, flow, |flash, n, left| {
        let mut b = boot(flash);
        assert_eq!(b.store().phase(), Phase::Ready, "cut at {n}");
        assert!(b.store().tries() <= 1, "cut at {n}");
        let KeySlot { budget, .. } = b.store().keys()[0];
        // the ledger: each signature is the one of its digest, and this start counts its record
        for (r, (digest, proof)) in left.iter().zip(digests.iter().zip(&proofs)) {
            assert!(
                r.digest == *digest && r.signed.member_proof() == proof,
                "cut at {n}"
            );
        }
        let count = budget.count as usize;
        let signed = records(left.len()).len();
        assert!(
            count == signed || count == signed + 1,
            "cut at {n}: {signed} digests signed, {count} records"
        );
        assert_eq!(
            budget,
            replay(KEY_LIMIT, records(5)[..count].as_flattened()).unwrap(),
            "cut at {n}"
        );
        recorded[count.min(3)] += 1;
        // the request that was cut, again: one record if it had none, and none if it had one
        unlock(&mut b);
        let again = left.len();
        assert_eq!(
            sign(&mut b, 3, 0, digests[again]),
            proofs[again],
            "cut at {n}"
        );
        assert_eq!(
            b.store().keys()[0].budget.count as usize,
            records(again + 1).len(),
            "cut at {n}"
        );
        assert_eq!(restart(&b).store().keys(), b.store().keys(), "cut at {n}");
    });
    assert_eq!(
        ops,
        2 + 2 + 4 * 2,
        "a PIN try, a right PIN, four digests: the repeat writes nothing"
    );
    assert!(recorded.iter().all(|&c| c > 0), "{recorded:?}");
}

#[test]
fn the_third_wrong_pin_erases_even_if_cut() {
    let base = {
        let mut b = boot(Shared::from(ready_flash().0));
        for _ in 0..2 {
            enter_pin(&mut b, WRONG);
            b.button(Right);
        }
        b.platform.flash.snapshot()
    };
    let flow = |flash: Shared| enter_pin(&mut start(flash).unwrap(), WRONG);
    let mut again = 0;
    sweep("third wrong PIN", &base, 16, flow, |flash, n, ()| {
        let mut b = boot(flash.clone());
        match b.store().phase() {
            Phase::Ready => {
                // the try wasn't counted, so it was never checked
                assert_eq!(b.store().tries(), 2, "cut at {n}");
                enter_pin(&mut b, WRONG);
            }
            Phase::Other(_) => {
                again += 1;
                erase_again(&mut b, n);
            }
            _ => {}
        }
        assert_eq!(b.store().phase(), Phase::Blank, "cut at {n}");
        nothing_left(&flash, n);
    });
    assert!(again > 0);
}

/// An erase that was cut in the last sector it had to erase: the WIPE record was in it, so the
/// board can't tell what is left from other data. The keys and their nodes are gone by then.
fn erase_again(b: &mut TestBoard, n: u64) {
    assert_eq!(
        b.store().phase(),
        Phase::Other(Other::Unknown),
        "cut at {n}"
    );
    let mem = b.platform.flash.snapshot().mem;
    let last = mem.iter().rposition(|&x| x != 0xFF).unwrap() / 4096 * 4096;
    assert!(
        last > 0 && mem[..last].iter().all(|&x| x == 0xFF),
        "cut at {n}: only the last sector is left"
    );
    erase_other(b);
}

#[test]
fn an_erase_finishes_or_never_started() {
    let base = {
        let mut b = boot(Shared::from(ready_flash().0));
        unlock(&mut b);
        sign(&mut b, 2, 0, [1; 32]);
        b.platform.flash.snapshot()
    };
    let flow = |flash: Shared| {
        let mut b = start(flash).unwrap();
        enter_pin(&mut b, PIN);
        if alive(&b) {
            press(&mut b, &[Right, Right, Both, Both]);
        }
    };
    let (mut kept, mut gone, mut again) = (0, 0, 0);
    sweep("erase", &base, 16, flow, |flash, n, ()| {
        let mut b = boot(flash.clone());
        match b.store().phase() {
            Phase::Ready => {
                let budget = b.store().keys()[0].budget;
                assert_eq!(
                    (budget.count, budget.last),
                    (1, Some([1; 32])),
                    "cut at {n}: not erased, and the log whole"
                );
                kept += 1;
                return;
            }
            Phase::Other(_) => {
                again += 1;
                erase_again(&mut b, n);
            }
            _ => gone += 1,
        }
        assert_eq!(b.store().phase(), Phase::Blank, "cut at {n}");
        nothing_left(&flash, n);
    });
    assert!(
        kept > 0 && gone > 0 && again > 0,
        "{kept} kept, {gone} gone, {again} asked again"
    );
}

/// The start that finishes an erase can be cut too.
#[test]
fn a_start_that_finishes_an_erase_survives_a_cut() {
    let base = {
        let shared = Shared::from(ready_flash().0);
        let mut b = boot(shared.clone());
        enter_pin(&mut b, PIN);
        // the WIPE record's two writes, the first sector, then the cut in the second
        shared.0.borrow_mut().cut_after(3, 5);
        press(&mut b, &[Right, Right, Both, Both]);
        shared.snapshot()
    };
    assert_eq!(base.mem[..4096], [0xFF; 4096]);
    sweep("finishing an erase", &base, 16, start, |flash, n, _| {
        let mut b = boot(flash.clone());
        if matches!(b.store().phase(), Phase::Other(_)) {
            erase_again(&mut b, n);
        }
        assert_eq!(b.store().phase(), Phase::Blank, "cut at {n}");
        nothing_left(&flash, n);
    });
}

/// An erase of other data has no WIPE record: cut short, it asks again, and what is left stays.
#[test]
fn an_erase_of_other_data_never_resumes_on_its_own() {
    let mut base = SimFlash::new(4);
    base.mem.fill(0);
    let flow = |flash: Shared| erase_other(&mut start(flash).unwrap());
    let mut asked = 0;
    sweep("erase of other data", &base, 16, flow, |flash, n, ()| {
        let before = flash.snapshot().mem;
        let mut b = boot(flash.clone());
        if n < 4 {
            // cut in one of the four sectors
            assert_eq!(
                b.store().phase(),
                Phase::Other(Other::Unknown),
                "cut at {n}"
            );
            press(&mut b, &[Both, Right, Both]);
            assert!(flash.ops() == 0 && flash.snapshot().mem == before);
            b.button(Both);
            asked += 1;
        }
        // later cuts are in the format mark of a blank flash
        assert_eq!(b.store().phase(), Phase::Blank, "cut at {n}");
        nothing_left(&flash, n);
    });
    assert_eq!(asked, 4 * 16);
}

/// A write that seems to work but stores a bit wrong (a failing chip, no power cut), one that the
/// flash ignores, and one it tears: the read back or the error catches it, nothing is signed, and
/// the board writes nothing more until it restarts, because the next start's scan may end the log
/// at the header that the failure left (formal/keylog/Keylog/Flash.lean, `restart_finds`). After the
/// restart it signs, and every digest recorded since is found at the next start.
#[test]
fn a_write_that_fails_stops_the_log_until_a_restart() {
    let (base, _) = ready_flash();
    let (a, other) = ([0xA1; 32], [0xB2; 32]);
    let faults = [None, Some((WriteFault::Ignored, 0))]
        .into_iter()
        .chain((1..=12).map(|seed| Some((WriteFault::Torn, seed))));
    for fault in faults {
        // the digest's record's header, then its body
        for write in [0u64, 1] {
            let at = format!("{fault:?}, write {write}");
            let mut b = boot(Shared::from(base.reboot()));
            unlock(&mut b);
            {
                let mut flash = b.platform.flash.0.borrow_mut();
                match fault {
                    None => flash.corrupt_at = Some(flash.ops + write),
                    Some((fault, seed)) => flash.fail_after(write, fault, seed),
                }
            }
            confirm(&mut b, 20, 0, a).unwrap();
            assert_eq!(
                (title(&b), error(&b, 20).0),
                ("Storage error", Code::Storage as u8),
                "{at}"
            );
            assert!(b.store().stopped() && b.take_signed().is_none(), "{at}");
            let ops = b.platform.flash.ops();
            b.button(Right);
            for d in [a, other] {
                assert_eq!(
                    b.review(21, statement(0, d)).unwrap_err().code,
                    Code::Storage,
                    "{at}: stopped"
                );
            }
            assert!(b.add_key(&[1; 32]).is_err(), "{at}: stopped");
            assert_eq!(
                (b.platform.flash.ops(), b.store().keys().len()),
                (ops, 1),
                "{at}: nothing written"
            );
            // after a restart (a failed write can still have left its whole record, which counts)
            let mut b = restart(&b);
            let kept = b.store().keys()[0].budget.count;
            assert!(kept <= 1, "{at}");
            unlock(&mut b);
            sign(&mut b, 22, 0, a);
            sign(&mut b, 23, 0, other);
            let b = restart(&b);
            assert_eq!(
                (
                    b.store().keys()[0].budget.count,
                    b.store().keys()[0].budget.last
                ),
                (2, Some(other)),
                "{at}"
            );
        }
    }
}

/// A PIN whose try can't be recorded isn't checked.
#[test]
fn a_pin_is_checked_only_once_its_try_is_recorded() {
    let (base, _) = ready_flash();
    for write in [0u64, 1] {
        let mut b = boot(Shared::from(base.reboot()));
        b.platform
            .flash
            .0
            .borrow_mut()
            .fail_after(write, WriteFault::Torn, 4);
        for _ in 0..4 {
            enter_pin(&mut b, PIN);
            assert_eq!(
                (title(&b), b.unlocked(), b.store().tries()),
                ("Storage error", false, 0)
            );
            b.button(Right);
        }
    }
}
