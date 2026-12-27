//! Every flow of the board, natively, through its buttons and its link: setup, unlock, wrong PINs,
//! erase, the requests a board refuses, and storage that it doesn't know or can't read. sign.rs
//! checks the signatures, power_cut.rs the same flows with the power cut.
mod common;

use common::*;
use winterlock_board::Board;
use winterlock_board::input::Button::{Both, Left, Right};
use winterlock_board::keys;
use winterlock_board::platform::Secret;
use winterlock_board::proto::{Code, Frame, ty};
use winterlock_board::sim::SimFlash;
use winterlock_board::store::log::Log;
use winterlock_board::store::{Other, Phase, rec};
use winterlock_board::ui::Body;
use winterlock_core::leansphincs160::{check_code, key_material};
use winterlock_core::slip28;

fn code(c: Code) -> u8 {
    c as u8
}

/// The error code for a payment and for an enrolment, which are refused alike here.
fn refused(b: &mut TestBoard) -> u8 {
    let pay = approve(b, 70, &Enrol::default().vote([1; 32]).pay(1))
        .unwrap_err()
        .0;
    assert_eq!(
        approve(b, 71, &Enrol::default().bytes()).unwrap_err().0,
        pay
    );
    pay
}

/// A log like the earlier firmware's: its format mark, then a seed.
fn earlier_flash() -> SimFlash {
    let mut log = Log::new(SimFlash::new(SECTORS));
    log.append(
        1,
        &[b"WLBS", &[0, 1], &(SECTORS as u32 * 4096).to_be_bytes()],
    )
    .unwrap();
    log.append(2, &[&[0x3C; 16], &[0]]).unwrap();
    log.flash.reboot()
}

/// The setup makes no key: the wallet asks for one. The key then comes from both sides' randomness.
#[test]
fn a_setup_then_a_key_of_both_sides_randomness() {
    let mut b = boot(Shared::new());
    b.platform.threads = true;
    assert_eq!((status(&mut b).state, title(&b)), (0, "Winterlock"));
    setup(&mut b, 1, PIN);
    assert_eq!(
        (answer(&b, 1).unwrap().ty, text(&b)[2].as_str()),
        (ty::A_DONE, "No key yet. Ask for")
    );
    press(&mut b, &[Right, Both]);
    assert_eq!(text(&b), ["Key check code", "No key yet.", "< back | "]);
    press(&mut b, &[Right, Left, Left, Both]);
    let s = status(&mut b);
    assert_eq!(
        (title(&b), s.state, s.busy, s.used, s.keys),
        ("Winterlock", 2, 0, 4096, vec![])
    );

    ask(&mut b, 9, &Enrol::default().bytes());
    read_pages(&mut b);
    b.button(Both);
    assert!(
        b.platform.jobs > keys::ROUNDS,
        "both cores make the nodes, and sign"
    );
    // the board's half is what its generator gave last; the app's is 32 nines
    let entropy = keys::mix_entropy(&Secret(b.platform.random32), &[9; 32]);
    let key = slip28::leansphincs160_device_key(&entropy.0)
        .unwrap()
        .public_key();
    assert_eq!(b.store().keys()[0].public_key, key);
    // its check code: eight words, two a line, which the menu shows again, with what the key is for
    let Body::Lines(lines) = b.screen().body.clone() else {
        panic!()
    };
    assert_eq!(lines.join(" "), check_code(&key_material(&key)).join(" "));
    b.button(Right);
    assert_eq!(title(&b), "Same words?");
    press(&mut b, &[Left, Right, Right]);
    assert_eq!(title(&b), "Winterlock");
    press(&mut b, &[Right, Both]);
    assert_eq!(
        (title(&b), &b.screen().body),
        ("Key check code", &Body::Lines(lines))
    );
    b.button(Right);
    assert_eq!(
        text(&b),
        [
            "Key for Safe [1/1]",
            "0x64D0 59a3 fBbe 61D5",
            "6C96 24cA C425 FC8c",
            "13ec 5eD2",
            "Sepolia",
            "< back | "
        ]
    );
    press(&mut b, &[Right, Both, Left, Left]);
    assert_eq!(title(&b), "Menu");
    let s = status(&mut b);
    assert_eq!(
        (s.used, s.size),
        (4096 + 10_484 + 44, SECTORS as u32 * 4096)
    );
    assert_eq!(s.keys, [(key, 1, 10_000)]);
    // neither the entropy nor the PIN's check value ever leaves
    let mem = b.platform.flash.snapshot().mem;
    let (salt, check) = *b.store().pin().unwrap();
    assert_eq!(check, keys::pin_check(&salt, PIN));
    for secret in [entropy.0, salt, check] {
        assert!(mem.windows(32).any(|w| w == secret), "it is in the flash");
        assert!(
            b.platform
                .sent
                .iter()
                .all(|f| !f.payload.windows(32).any(|w| w == secret))
        );
    }
}

#[test]
fn restart_locks_and_wrong_pins_erase() {
    let key = a_key().public_key();
    let mut b = boot(Shared::from(ready_flash().0));
    assert_eq!((status(&mut b).state, title(&b)), (1, "Enter PIN"));
    assert_eq!(refused(&mut b), code(Code::Locked));
    // each try is counted in flash before it is checked, and a restart keeps the count
    enter_pin(&mut b, WRONG);
    assert_eq!(
        (title(&b), text(&b)[2].as_str()),
        ("Wrong PIN", "2 more wrong and")
    );
    b.button(Right);
    let mut b = restart(&b);
    assert!(
        text(&b).contains(&"2 tries left".to_string()),
        "{:?}",
        text(&b)
    );
    // the right PIN starts the count again
    unlock(&mut b);
    assert_eq!(
        (b.store().tries(), status(&mut b).keys),
        (0, vec![(key, 0, 10_000)])
    );
    let mut b = restart(&b);
    for left in [2, 1] {
        enter_pin(&mut b, WRONG);
        assert!(text(&b)[2].starts_with(&left.to_string()));
        b.button(Right);
    }
    enter_pin(&mut b, &[2, 0, 2, 6, 0]);
    assert_eq!(
        (title(&b), b.store().phase(), b.unlocked()),
        ("Erased", Phase::Blank, false)
    );
    let mem = b.platform.flash.snapshot().mem;
    assert!(
        mem[24..].iter().all(|&x| x == 0xFF),
        "only the format mark is left"
    );
    assert_eq!(refused(&mut b), code(Code::NotSetUp));
    let s = status(&mut b);
    assert_eq!((s.state, s.keys), (0, vec![]));
}

#[test]
fn pins_must_match_and_a_setup_can_be_left() {
    let mut b = boot(Shared::new());
    request(&mut b, ty::SETUP, 1, &[]);
    assert_eq!(status(&mut b).busy, 1);
    b.button(Left);
    assert_eq!(
        (error(&b, 1).0, title(&b)),
        (code(Code::Rejected), "Winterlock")
    );
    request(&mut b, ty::SETUP, 2, &[]);
    press(&mut b, &[Right, Right]);
    enter_pin(&mut b, &[1, 2, 3, 4]);
    enter_pin(&mut b, &[1, 2, 3, 5]);
    assert_eq!(title(&b), "PINs differ");
    b.button(Right);
    enter_pin(&mut b, &[1, 2, 3, 4]);
    // the app cancels while the board waits for the second PIN
    request(&mut b, ty::CANCEL, 3, &[]);
    assert_eq!(
        (error(&b, 2).0, answer(&b, 3).unwrap().ty),
        (code(Code::Cancelled), ty::A_DONE)
    );
    assert_eq!(
        (b.store().phase(), b.platform.flash.ops()),
        (Phase::Blank, 2),
        "only the format mark"
    );
    setup(&mut b, 4, PIN);
}

#[test]
fn erase_from_the_menu() {
    let mut b = boot(Shared::from(ready_flash().0));
    unlock(&mut b);
    press(&mut b, &[Right, Right, Both]);
    assert_eq!(title(&b), "Erase board?");
    b.button(Left);
    assert_eq!((title(&b), b.store().phase()), ("Winterlock", Phase::Ready));
    press(&mut b, &[Left, Left, Both]);
    assert_eq!(title(&b), "Erase board?");
    // the app can leave the question, and can't answer it
    request(&mut b, ty::CANCEL, 3, &[]);
    assert_eq!(title(&b), "Winterlock");
    press(&mut b, &[Right, Right, Both, Both]);
    assert_eq!((title(&b), b.store().phase()), ("Erased", Phase::Blank));
    b.button(Right);
    setup(&mut b, 9, PIN);
    assert_eq!(b.store().keys(), []);
}

#[test]
fn requests_a_board_refuses() {
    let mut b = boot(Shared::new());
    let mut set_up = boot(Shared::from(ready_flash().0));
    for b in [&mut b, &mut set_up] {
        let ops = b.platform.flash.ops();
        for t in 0..=u8::MAX {
            let known = matches!(
                t,
                ty::STATUS | ty::SETUP | ty::CANCEL | ty::SIGN | ty::ENROL
            ) || (cfg!(feature = "test-hooks") && matches!(t, 0x70 | 0x71));
            for payload in [&[][..], &[1], &[1; 33], &[0; 64]] {
                if !known {
                    request(b, t, 77, payload);
                    assert_eq!(error(b, 77).0, code(Code::UnknownType), "type {t:#x}");
                }
            }
            b.frame(&Frame {
                version: 2,
                ty: t,
                id: 78,
                payload: vec![],
            });
            assert_eq!(error(b, 78).0, code(Code::BadVersion));
        }
        for (t, payload) in [
            (ty::STATUS, &[0][..]),
            (ty::CANCEL, &[0]),
            (ty::SETUP, &[0; 32]),
            (ty::ENROL, &[0; 31]),
        ] {
            request(b, t, 79, payload);
            assert_eq!(error(b, 79).0, code(Code::BadPayload));
        }
        assert_eq!(b.platform.flash.ops(), ops, "nothing written");
    }
    // one request at a time
    request(&mut b, ty::SETUP, 3, &[]);
    request(&mut b, ty::SETUP, 4, &[]);
    assert_eq!(error(&b, 4).0, code(Code::Busy));
    assert_eq!(refused(&mut b), code(Code::Busy));
    // a board that is set up takes no second setup
    request(&mut set_up, ty::SETUP, 6, &[]);
    assert_eq!(
        (error(&set_up, 6).0, title(&set_up)),
        (code(Code::AlreadySetUp), "Enter PIN")
    );
}

/// Data this firmware didn't write: said to be there, never changed, and erased only after two
/// warnings, each confirmed by a hold of its own.
#[test]
fn other_data_stays_until_it_is_erased_on_the_board() {
    let at = |i: usize| {
        let mut f = SimFlash::new(SECTORS);
        f.mem[i] = 0x6F;
        f
    };
    for (flash, kind, line) in [
        (earlier_flash(), Other::Earlier, "From an earlier board"),
        (at(0), Other::Unknown, "Not this firmware's,"),
        (at(4096), Other::Unknown, "Not this firmware's,"),
        (
            at(SECTORS * 4096 - 1),
            Other::Unknown,
            "Not this firmware's,",
        ),
    ] {
        let before = flash.mem.clone();
        let mut b = boot(Shared::from(flash));
        assert_eq!(b.store().phase(), Phase::Other(kind));
        assert_eq!(
            (title(&b), text(&b)[1].as_str()),
            ("Other data stored", line)
        );
        let s = status(&mut b);
        assert_eq!((s.state, s.used, s.keys), (4, 0, vec![]));
        request(&mut b, ty::SETUP, 2, &[]);
        assert_eq!(error(&b, 2).0, code(Code::OtherData));
        assert_eq!(refused(&mut b), code(Code::OtherData));
        // every other way through the warnings leads back
        for buttons in [
            &[Both, Both, Both][..],
            &[Left, Both],
            &[Right, Right, Both],
            &[Right, Left, Both],
            &[Right, Both, Left, Both],
            &[Right, Both, Right, Both],
        ] {
            press(&mut b, buttons);
            assert_eq!(title(&b), "Other data stored", "{buttons:?}");
        }
        press(&mut b, &[Right, Both]);
        assert_eq!(title(&b), "Last warning");
        request(&mut b, ty::CANCEL, 4, &[]);
        b.button(Both);
        assert_eq!(title(&b), "Other data stored");
        let after = b.platform.flash.snapshot();
        assert!(b.platform.flash.ops() == 0 && after.mem == before);
        erase_other(&mut b);
        assert_eq!((title(&b), b.store().phase()), ("Erased", Phase::Blank));
        b.button(Right);
        setup(&mut b, 5, PIN);
    }
}

#[test]
fn a_damaged_board_signs_nothing_and_erases() {
    let (mut flash, _) = ready_flash();
    let mut log = Log::new(flash.reboot());
    log.scan(|_, _| {}).unwrap();
    log.append(rec::DIGEST | 1, &[&[5; 32]]).unwrap();
    flash.mem[3000] ^= 1; // one of the zeros after the PIN, whose record's checksum then fails
    // a record that isn't this firmware's to write
    let mut b = boot(Shared::from(log.flash.reboot()));
    assert_eq!(
        (title(&b), b.store().phase()),
        (
            "Storage damaged",
            Phase::Damaged("A record this firmware doesn't write.")
        )
    );
    let s = status(&mut b);
    assert_eq!((s.state, s.keys), (3, vec![]));
    request(&mut b, ty::SETUP, 2, &[]);
    assert_eq!(error(&b, 2).0, code(Code::Damaged));
    assert_eq!(refused(&mut b), code(Code::Damaged));
    press(&mut b, &[Right, Both]);
    assert_eq!(title(&b), "Erase board?");
    b.button(Left);
    assert_eq!(title(&b), "Storage damaged");
    press(&mut b, &[Both, Both]);
    assert_eq!((title(&b), b.store().phase()), ("Erased", Phase::Blank));
    // a bit that changed in the setup's records: READY is there, so it isn't an unfinished setup
    let b = boot(Shared::from(flash));
    assert_eq!(
        b.store().phase(),
        Phase::Damaged("The setup's records can't be read.")
    );
}

/// Before a key signs, what the entropy and the nodes give is compared with the record's public key.
#[test]
fn a_key_that_does_not_open_damages_the_board() {
    let (flash, stamp) = ready_flash();
    let mut old = Log::new(flash);
    let mut records = Vec::new();
    old.scan(|f, _| records.push(f)).unwrap();
    let nodes = 40 + 160 + 32;
    for (offset, bit) in [
        (0, 1),
        (39, 0x80),
        (200, 1),
        (nodes, 1),
        (nodes + 10_239, 4),
    ] {
        // the same log, its checksums right, with one bit of the key's record changed
        let mut log = Log::new(SimFlash::new(SECTORS));
        for f in &records {
            let mut payload = vec![0u8; f.len as usize];
            old.read(f.payload(), &mut payload).unwrap();
            if f.ty == rec::KEY {
                assert_eq!(
                    (&payload[..40], &payload[200..232]),
                    (&a_key().public_key()[..], &ENTROPY[..])
                );
                payload[offset] ^= bit;
            }
            log.append(f.ty, &[&payload]).unwrap();
        }
        let mut b = boot(Shared::from(log.flash.reboot()));
        unlock(&mut b);
        let e = approve(&mut b, 2, &Enrol::default().vote(stamp).pay(1)).unwrap_err();
        assert_eq!(
            (e.0, title(&b)),
            (code(Code::Damaged), "Storage damaged"),
            "byte {offset}"
        );
        assert_eq!(
            b.store().phase(),
            Phase::Damaged("A stored key isn't what its record says.")
        );
        assert_eq!(b.store().keys()[0].budget.count, 0, "nothing recorded");
    }
}

/// With no room for a PIN try the board can't be unlocked: it says so and offers the erase.
#[test]
fn a_board_with_no_room_for_a_pin_try_can_be_erased() {
    let mut log = Log::new(ready_flash().0);
    log.scan(|_, _| {}).unwrap();
    while log.end() + 12 + 12 + 16 <= log.size() {
        log.append(rec::PIN_TRY, &[]).unwrap();
        log.append(rec::PIN_OK, &[]).unwrap();
    }
    let mut b = boot(Shared::from(log.flash.reboot()));
    enter_pin(&mut b, PIN);
    assert_eq!((title(&b), b.unlocked()), ("Storage full", false));
    b.button(Both);
    b.button(Left);
    assert_eq!(title(&b), "Enter PIN");
    enter_pin(&mut b, WRONG);
    press(&mut b, &[Both, Both]);
    assert_eq!(b.store().phase(), Phase::Blank);
}

#[test]
fn an_unreadable_or_incomplete_partition_is_refused_without_writes() {
    for mut flash in [SimFlash::new(0), SimFlash::new(1), SimFlash::new(2)] {
        match flash.mem.len() {
            4096 => flash.off = true,
            8192 => flash.mem.push(0x55),
            _ => {}
        }
        let flash = Shared::from(flash);
        assert!(Board::new(flash.clone(), TestPlatform::new(flash.clone()), "test").is_err());
        assert_eq!(flash.ops(), 0);
    }
}

/// An erase that leaves something behind: nothing more until a restart, which asks again.
#[test]
fn an_erase_that_fails_blocks_the_board_until_a_restart() {
    let mut flash = SimFlash::new(2);
    flash.mem.fill(0);
    flash.corrupt_at = Some(1);
    let mut b = boot(Shared::from(flash));
    erase_other(&mut b);
    assert_eq!(
        (status(&mut b).state, title(&b), b.store().phase()),
        (5, "Erase failed", Phase::Failed)
    );
    let ops = b.platform.flash.ops();
    erase_other(&mut b);
    request(&mut b, ty::SETUP, 2, &[]);
    assert_eq!(
        (error(&b, 2).0, b.platform.flash.ops()),
        (code(Code::Storage), ops)
    );
    let mut b = restart(&b);
    assert_eq!(b.store().phase(), Phase::Other(Other::Unknown));
    erase_other(&mut b);
    assert_eq!(b.store().phase(), Phase::Blank);
}

/// Each digit of a PIN starts at another place, so the presses for the same PIN differ.
#[test]
fn a_pin_takes_other_presses_each_time() {
    let mut b = boot(Shared::from(empty_flash()));
    let (mut counts, mut starts) = (
        std::collections::BTreeSet::new(),
        std::collections::BTreeSet::new(),
    );
    for _ in 0..30 {
        let rng = b.platform.random32;
        assert_eq!(rng, [0; 32], "single bytes only");
        let mut presses = Vec::new();
        for d in PIN {
            starts.insert(text(&b)[2].clone());
            let before = b.platform.shown.len();
            while !text(&b)[2].ends_with(&format!("[{d}]")) {
                b.button(Right);
            }
            presses.push(b.platform.shown.len() - before);
            b.button(Both);
        }
        counts.insert(presses);
        while !text(&b)[2].ends_with("[OK]") {
            b.button(Right);
        }
        b.button(Both);
        assert!(b.unlocked());
        // the generator goes on across this restart, as the chip's does
        let platform = std::mem::replace(&mut b.platform, TestPlatform::new(Shared::new()));
        let flash = Shared::from(platform.flash.snapshot());
        b = Board::new(flash.clone(), TestPlatform { flash, ..platform }, "test").unwrap();
    }
    assert!(counts.len() > 25, "{counts:?}");
    assert!(starts.len() > 30, "4 places, 10 digits: {starts:?}");
}

/// The test build's requests: button events count as presses.
#[cfg(feature = "test-hooks")]
#[test]
fn test_hooks_press_buttons() {
    let mut b = boot(Shared::from(ready_flash().0));
    let shown = |b: &TestBoard, id| {
        let p = &answer(b, id).unwrap().payload;
        String::from_utf8_lossy(p).into_owned()
    };
    request(&mut b, ty::TEST_SCREEN, 3, &[]);
    assert!(shown(&b, 3).contains("Enter PIN"));
    // two, zero, two, six and OK, wherever each digit starts
    for item in ["[2]", "[0]", "[2]", "[6]", "[OK]"] {
        while !text(&b)[2].ends_with(item) {
            request(&mut b, ty::TEST_BUTTONS, 4, &[2]);
        }
        request(&mut b, ty::TEST_BUTTONS, 5, &[3]);
    }
    assert_eq!(
        (answer(&b, 5).unwrap().ty, title(&b)),
        (ty::A_SCREEN, "Winterlock")
    );
    request(&mut b, ty::TEST_SCREEN, 6, &[]);
    assert_eq!(shown(&b, 6), shown(&b, 5));
    request(&mut b, ty::TEST_BUTTONS, 7, &[4]);
    assert_eq!(error(&b, 7).0, code(Code::BadPayload));
}
