//! Power cuts at every flash write and erase of every flow that writes: the first start, setup, an
//! enrolment, unlock and signing, the third wrong PIN, erases. Each flow runs once to count its
//! flash operations, then once per operation and torn pattern with the power cut during it (that
//! write or erase is left torn), and the board starts again from the bytes left behind. Then
//! writes that fail with the power on: one that doesn't stick, one the flash ignores or tears.
//!
//! What must hold after every cut:
//! - every signature that left the board has its digest's record in the flash (the bench checks it
//!   at the moment each one leaves, and the ledger here after the cut)
//! - an enrolment leaves one key or none, whole and with its binding, and the same request then
//!   completes it without a second one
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
use winterlock_board::proto::{Code, ty};
use winterlock_board::sim::{SimFlash, WriteFault};
use winterlock_board::store::{Binding, KEY_LIMIT, KeySlot, NewKey, Other, Phase, Store};
use winterlock_core::leansphincs160_budget::replay;
use winterlock_request::Request;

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
    let fill = parts.0.0[0];
    let (place, plan, stamp) = ([fill; 32], [fill ^ 1; 32], [fill ^ 2; 32]);
    let binding = Binding {
        place,
        chain: SEPOLIA,
        owner: [fill ^ 3; 20],
        plan,
        row: TEAM,
        safe: [fill ^ 4; 20],
        stamp,
    };
    NewKey {
        public_key: [fill ^ 5; 40],
        binding,
        entropy: &parts.0,
        nodes: &parts.1,
    }
}

/// Sends a request, reads its pages and approves it, whatever comes of it.
fn confirm(b: &mut TestBoard, id: u16, raw: &[u8]) {
    ask(b, id, raw);
    read_pages(b);
    b.button(Both);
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

/// The setup through the screens: every cut leaves a blank board or the whole setup.
#[test]
fn a_setup_survives_a_cut_anywhere() {
    let base = SimFlash::new(SECTORS);
    let flow = |flash: Shared| {
        let Some(mut b) = start(flash) else {
            return false;
        };
        setup(&mut b, 1, PIN);
        answer(&b, 1).unwrap().ty == ty::A_DONE
    };
    let (mut ready, mut blank) = (0, 0);
    let ops = sweep("setup", &base, 32, flow, |flash, n, done| {
        assert!(
            !done,
            "cut at {n}: the app isn't told of a setup that failed"
        );
        let mut b = boot(flash.clone());
        if b.store().phase() == Phase::Ready {
            assert_eq!(
                (b.store().usage().0, b.store().keys(), b.store().tries()),
                (4096, &[][..], 0),
                "cut at {n}"
            );
            unlock(&mut b);
            ready += 1;
        } else {
            assert_eq!(b.store().phase(), Phase::Blank, "cut at {n}");
            nothing_left(&flash, n);
            if title(&b) == "Erased" {
                b.button(Right);
            }
            setup(&mut b, 2, PIN);
            assert!(b.unlocked(), "cut at {n}");
            blank += 1;
        }
    });
    assert_eq!(
        ops,
        2 + 17 + 2,
        "FORMAT, PIN with the zeros that fill the sector, READY"
    );
    assert!(ready > 0 && blank > 0, "{ready} ready, {blank} blank");
}

/// A key at the store: the board has it whole or not at all, and the slot is free for the next one.
#[test]
fn a_stored_key_is_whole_or_absent() {
    let base = {
        let flash = Shared::from(empty_flash());
        let (mut st, _) = Store::open(flash.clone()).unwrap();
        st.add_key(&new_key(&stored(1))).unwrap();
        st.record(0, &[8; 32]).unwrap();
        flash.snapshot()
    };
    let two = stored(2);
    let flow = |flash: Shared| {
        let mut st = Store::open(flash).unwrap().0;
        st.add_key(&new_key(&two)).is_ok() && st.record(1, &[9; 32]).is_ok()
    };
    let (mut without, mut with) = (0, 0);
    sweep("stored key", &base, 8, flow, |flash, n, _| {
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
        let k = st.keys()[1];
        assert_eq!(
            (k.public_key, k.binding),
            (new_key(&two).public_key, new_key(&two).binding),
            "cut at {n}"
        );
        let (entropy, nodes) = st.key_parts(1).unwrap();
        assert!(entropy.0 == two.0.0 && nodes == two.1, "cut at {n}");
        st.record(1, &[10; 32]).unwrap();
    });
    assert!(without > 0 && with > 0);
}

/// An enrolment, cut anywhere: no key or one, and the same request then gives one key and its
/// proof. A key that was stored before the cut is the one that the request finds.
#[test]
fn an_enrolment_ends_in_one_key_and_can_be_repeated() {
    let base = empty_flash();
    let raw = Enrol::default().bytes();
    let flow = |flash: Shared| {
        let mut b = start(flash).expect("the start writes nothing");
        enter_pin(&mut b, PIN);
        if alive(&b) {
            b.platform.threads = true;
            confirm(&mut b, 2, &raw);
        }
        answer(&b, 2).map(|f| f.ty)
    };
    let (mut none, mut stored, mut proved) = (0, 0, 0);
    let ops = sweep("enrolment", &base, 1, flow, |flash, n, answered| {
        assert_ne!(
            answered,
            Some(ty::A_REPLY),
            "cut at {n}: nothing left the board"
        );
        let mut b = boot(flash);
        assert_eq!(b.store().phase(), Phase::Ready, "cut at {n}");
        let before = b.store().keys().to_vec();
        match before.first().map(|k| k.budget.count) {
            None => none += 1,
            Some(0) => stored += 1,
            Some(_) => proved += 1,
        }
        // making a key takes most of the test's time
        if before.is_empty() && n % 8 != 0 {
            return;
        }
        // the same request, with other random bytes of the app
        b.platform.threads = true;
        unlock(&mut b);
        let reply = approve(&mut b, 3, &raw).expect("the request can be repeated");
        let keys = b.store().keys().to_vec();
        assert_eq!(
            (keys.len(), keys[0].budget.count),
            (1, 1),
            "cut at {n}: one key, one record"
        );
        assert_eq!(material(&reply), keys[0].material(), "cut at {n}");
        if let Some(k) = before.first() {
            assert_eq!(
                (k.public_key, k.binding),
                (keys[0].public_key, keys[0].binding),
                "cut at {n}"
            );
        }
        // and it signs for its place
        let stamp = Request::parse(&raw, None)
            .unwrap()
            .registration(keys[0].material())
            .unwrap();
        let mut b = restart(&b);
        unlock(&mut b);
        assert_eq!(approve(&mut b, 4, &raw).unwrap(), reply, "cut at {n}");
        sign(&mut b, 5, &Enrol::default().vote(stamp).pay(1));
    });
    assert_eq!(
        ops,
        2 + 2 + 42 + 2,
        "a PIN try, a right PIN, the key, the digest of its proof"
    );
    assert!(
        none > 0 && stored > 0,
        "{none} without a key, {stored} with one, {proved} with its record"
    );
}

/// Unlock, then five signatures of four digests, one of them twice in a row: every cut leaves the
/// records of whatever was signed, and the request that was cut signs with the bytes it would have
/// had.
#[test]
fn no_signature_leaves_without_its_record() {
    let (base, stamp) = ready_flash();
    let vote = Enrol::default().vote(stamp);
    let requests = [1, 2, 3, 3, 4].map(|nonce| vote.pay(nonce));
    let digests: Vec<[u8; 32]> = requests
        .iter()
        .map(|raw| Request::parse(raw, None).unwrap().vote_digest().unwrap().1)
        .collect();
    // the records that the first n signatures have
    let records = |n: usize| {
        let mut r = digests[..n].to_vec();
        r.dedup();
        r
    };
    let proofs: Vec<Vec<u8>> = {
        let mut b = boot(Shared::from(base.reboot()));
        unlock(&mut b);
        requests.iter().map(|raw| sign(&mut b, 1, raw)).collect()
    };
    let flow = |flash: Shared| {
        let mut left = Vec::new();
        let mut b = start(flash).expect("the start writes nothing");
        enter_pin(&mut b, PIN);
        for raw in &requests {
            if !alive(&b) {
                break;
            }
            b.platform.sent.clear();
            confirm(&mut b, 2, raw);
            left.extend(
                b.platform
                    .sent
                    .iter()
                    .filter(|f| f.ty == ty::A_REPLY)
                    .map(|f| f.payload[37..].to_vec()),
            );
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
        // the ledger: each signature is the one of its request, and this start counts its record
        assert_eq!(left, proofs[..left.len()], "cut at {n}");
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
            sign(&mut b, 3, &requests[again]),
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
        let (flash, stamp) = ready_flash();
        let mut b = boot(Shared::from(flash));
        unlock(&mut b);
        sign(&mut b, 2, &Enrol::default().vote(stamp).pay(1));
        b.platform.flash.snapshot()
    };
    let before = boot(Shared::from(base.reboot())).store().keys().to_vec();
    let kept_keys = &before[..];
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
                assert_eq!(
                    b.store().keys(),
                    kept_keys,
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
    let (base, stamp) = ready_flash();
    let vote = Enrol::default().vote(stamp);
    let (one, two) = (vote.pay(1), vote.pay(2));
    let last = Request::parse(&two, None).unwrap().vote_digest().unwrap().1;
    let storage = Code::Storage as u8;
    let faults = [None, Some((WriteFault::Ignored, 0))]
        .into_iter()
        .chain((1..=12).map(|seed| Some((WriteFault::Torn, seed))));
    for fault in faults {
        // the digest's record's header, then its body
        for write in [0u64, 1] {
            let at = format!("{fault:?}, write {write}");
            let mut b = boot(Shared::from(base.reboot()));
            unlock(&mut b);
            fail(&b, write, fault);
            confirm(&mut b, 20, &one);
            assert_eq!(
                (title(&b), error(&b, 20).0),
                ("Storage error", storage),
                "{at}"
            );
            assert!(b.store().stopped(), "{at}");
            let ops = b.platform.flash.ops();
            b.button(Right);
            // votes and a new key alike
            for raw in [&one, &two, &Enrol::shared().bytes()] {
                assert_eq!(
                    approve(&mut b, 21, raw).unwrap_err().0,
                    storage,
                    "{at}: stopped"
                );
            }
            assert_eq!(
                (b.platform.flash.ops(), b.store().keys().len()),
                (ops, 1),
                "{at}: nothing written"
            );
            // after a restart (a failed write can still have left its whole record, which counts)
            let mut b = restart(&b);
            assert!(b.store().keys()[0].budget.count <= 1, "{at}");
            unlock(&mut b);
            sign(&mut b, 22, &one);
            sign(&mut b, 23, &two);
            let budget = restart(&b).store().keys()[0].budget;
            assert_eq!((budget.count, budget.last), (2, Some(last)), "{at}");
        }
    }
}

/// Makes the board's write `write` from now fail with the power on.
fn fail(b: &TestBoard, write: u64, fault: Option<(WriteFault, u64)>) {
    let mut flash = b.platform.flash.0.borrow_mut();
    match fault {
        None => flash.corrupt_at = Some(flash.ops + write),
        Some((fault, seed)) => flash.fail_after(write, fault, seed),
    }
}

/// The same for the record of a new key: no key, and the request works after a restart.
#[test]
fn a_key_whose_record_fails_is_not_used() {
    let base = empty_flash();
    let raw = Enrol::default().bytes();
    for (write, fault) in [
        (0, None),
        (1, None),
        (41, None),
        (0, Some((WriteFault::Ignored, 0))),
        (20, Some((WriteFault::Torn, 3))),
    ] {
        let mut b = boot(Shared::from(base.reboot()));
        b.platform.threads = true;
        unlock(&mut b);
        fail(&b, write, fault);
        confirm(&mut b, 2, &raw);
        assert_eq!(
            (title(&b), error(&b, 2).0),
            ("Storage error", Code::Storage as u8),
            "write {write}"
        );
        assert_eq!(b.store().keys(), []);
        let mut b = restart(&b);
        assert_eq!(b.store().keys(), [], "write {write}");
        unlock(&mut b);
        approve(&mut b, 3, &raw).unwrap();
        assert_eq!(b.store().keys().len(), 1);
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
