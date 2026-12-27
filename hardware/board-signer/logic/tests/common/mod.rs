//! The test bench: a board on a simulated flash, a platform that records what the board shows and
//! sends, and helpers that press the buttons through each flow.
#![allow(dead_code)]

use std::cell::RefCell;
use std::rc::Rc;

use embedded_storage::nor_flash::{ErrorType, NorFlash, ReadNorFlash};
use winterlock_board::input::Button::{self, Both, Left, Right};
use winterlock_board::proto::{self, Deframer, Fail, Frame, Reader, ty};
use winterlock_board::sim::{SimError, SimFlash};
use winterlock_board::store::{KEY_LIMIT, Store};
use winterlock_board::ui::{Body, Frame as Pixels, Screen};
use winterlock_board::{Board, Page, Platform, Released, Statement};
use winterlock_core::leansphincs160::{key_material, verify_proof};

/// A 64 KB partition: room for a setup, further keys and the PIN reserve, and quick to scan.
pub const SECTORS: usize = 16;
pub const PIN: &[u8] = &[2, 0, 2, 6];
pub const WRONG: &[u8] = &[7, 7, 7, 7];

/// A simulated flash that the test and the board share.
#[derive(Clone)]
pub struct Shared(pub Rc<RefCell<SimFlash>>);

impl Shared {
    pub fn new() -> Self {
        Shared::from(SimFlash::new(SECTORS))
    }
    pub fn from(f: SimFlash) -> Self {
        Shared(Rc::new(RefCell::new(f)))
    }
    /// The bytes as they are now, as a powered-off board would keep them.
    pub fn snapshot(&self) -> SimFlash {
        self.0.borrow().reboot()
    }
    pub fn ops(&self) -> u64 {
        self.0.borrow().ops
    }
    pub fn off(&self) -> bool {
        self.0.borrow().off
    }
}

impl ErrorType for Shared {
    type Error = SimError;
}

impl ReadNorFlash for Shared {
    const READ_SIZE: usize = 4;
    fn read(&mut self, offset: u32, bytes: &mut [u8]) -> Result<(), SimError> {
        self.0.borrow_mut().read(offset, bytes)
    }
    fn capacity(&self) -> usize {
        self.0.borrow().capacity()
    }
}

impl NorFlash for Shared {
    const WRITE_SIZE: usize = 4;
    const ERASE_SIZE: usize = 4096;
    fn erase(&mut self, from: u32, to: u32) -> Result<(), SimError> {
        self.0.borrow_mut().erase(from, to)
    }
    fn write(&mut self, offset: u32, bytes: &[u8]) -> Result<(), SimError> {
        self.0.borrow_mut().write(offset, bytes)
    }
}

pub struct TestPlatform {
    pub flash: Shared,
    rng: u64,
    pub sent: Vec<Frame>,
    /// Run `both`'s jobs on two threads (as two cores would) or one after the other.
    pub threads: bool,
    pub jobs: usize,
}

impl TestPlatform {
    pub fn new(flash: Shared) -> Self {
        TestPlatform {
            flash,
            rng: 0x1234_5678_9ABC_DEF1,
            sent: Vec::new(),
            threads: false,
            jobs: 0,
        }
    }
}

impl Platform for TestPlatform {
    fn random(&mut self, out: &mut [u8]) {
        for b in out {
            self.rng ^= self.rng << 13;
            self.rng ^= self.rng >> 7;
            self.rng ^= self.rng << 17;
            *b = self.rng as u8;
        }
    }

    fn show(&mut self, screen: &Screen, pixels: &Pixels) {
        if let Some(why) = screen.overflows() {
            panic!("a screen doesn't fit: {why}: {:?}", screen.text());
        }
        assert!(pixels.bits.iter().any(|&b| b != 0));
    }

    fn send(&mut self, bytes: &[u8]) {
        let mut d = Deframer::new();
        d.push(bytes);
        self.sent
            .push(d.next_frame().expect("the board sends whole frames"));
        assert_eq!((d.skipped, d.held()), (0, 0));
    }

    fn both(&mut self, here: &mut (dyn FnMut() + Send), there: &mut (dyn FnMut() + Send)) {
        self.jobs += 1;
        if self.threads {
            std::thread::scope(|s| {
                s.spawn(&mut *there);
                here();
            });
        } else {
            here();
            there();
        }
    }
}

pub type TestBoard = Board<Shared, TestPlatform>;

pub fn boot(flash: Shared) -> TestBoard {
    boot_with(flash, KEY_LIMIT)
}

pub fn boot_with(flash: Shared, limit: u64) -> TestBoard {
    let b = Board::with_limit(flash.clone(), TestPlatform::new(flash), "test", limit)
        .expect("the board starts");
    assert_eq!(
        (b.platform.sent[0].ty, b.platform.sent[0].id),
        (ty::EV_BOOTED, 0)
    );
    assert!(!b.unlocked());
    b
}

/// The board started again from its flash as it is now.
pub fn restart(b: &TestBoard) -> TestBoard {
    let limit = b
        .store()
        .keys()
        .first()
        .map_or(KEY_LIMIT, |k| k.budget.limit);
    boot_with(Shared::from(b.platform.flash.snapshot()), limit)
}

// --- the link ---

pub fn request(b: &mut TestBoard, ty: u8, id: u16, payload: &[u8]) {
    b.frame(&Frame {
        version: proto::VERSION,
        ty,
        id,
        payload: payload.to_vec(),
    });
}

/// The last answer to request `id`, if sent.
pub fn answer(b: &TestBoard, id: u16) -> Option<&Frame> {
    b.platform.sent.iter().rev().find(|f| f.id == id)
}

/// The error answer to request `id`: its code and text.
pub fn error(b: &TestBoard, id: u16) -> (u8, String) {
    let f = answer(b, id).expect("an answer");
    assert_eq!(f.ty, ty::A_ERROR);
    let mut r = Reader::new(&f.payload);
    let (code, n) = (r.u8().unwrap(), r.u8().unwrap() as usize);
    let text = String::from_utf8(r.take(n).unwrap().to_vec()).unwrap();
    r.end().unwrap();
    (code, text)
}

/// STATUS as PROTOCOL.md describes it.
#[derive(Debug, PartialEq, Eq)]
pub struct Status {
    pub state: u8,
    pub busy: u8,
    pub used: u32,
    pub size: u32,
    /// Public key, digests recorded, limit.
    pub keys: Vec<([u8; 40], u32, u32)>,
}

pub fn parse_status(p: &[u8]) -> Status {
    let mut r = Reader::new(p);
    assert_eq!(r.u8().unwrap(), 7);
    let n = r.u8().unwrap() as usize;
    let version = if cfg!(feature = "test-hooks") {
        "WINTERLOCK-TEST-HOOKS test"
    } else {
        "test"
    };
    assert_eq!(r.take(n).unwrap(), version.as_bytes());
    let (state, busy, used, size) = (
        r.u8().unwrap(),
        r.u8().unwrap(),
        r.u32().unwrap(),
        r.u32().unwrap(),
    );
    let n = r.u8().unwrap();
    let keys = (0..n)
        .map(|_| (r.arr().unwrap(), r.u32().unwrap(), r.u32().unwrap()))
        .collect();
    r.end().unwrap();
    Status {
        state,
        busy,
        used,
        size,
        keys,
    }
}

pub fn status(b: &mut TestBoard) -> Status {
    request(b, ty::STATUS, 0x5757, &[]);
    let f = b.platform.sent.pop().unwrap();
    assert_eq!((f.ty, f.id), (ty::A_STATUS, 0x5757));
    parse_status(&f.payload)
}

// --- the buttons ---

pub fn press(b: &mut TestBoard, buttons: &[Button]) {
    buttons.iter().for_each(|&x| b.button(x));
}

pub fn title(b: &TestBoard) -> &str {
    &b.screen().title
}

pub fn text(b: &TestBoard) -> Vec<String> {
    b.screen().text()
}

pub fn enter_pin(b: &mut TestBoard, pin: &[u8]) {
    for &d in pin {
        for _ in 0..d {
            b.button(Right);
        }
        b.button(Both);
    }
    // from 0, one step left wraps to "done"
    b.button(Left);
    assert!(
        matches!(&b.screen().body, Body::Big { value, .. } if value.ends_with("[OK]")),
        "{:?}",
        text(b)
    );
    b.button(Both);
}

/// The setup's screens up to the moment when the key is made and stored.
pub fn start_setup(b: &mut TestBoard, id: u16, app_random: [u8; 32], pin: &[u8]) {
    request(b, ty::SETUP, id, &app_random);
    assert_eq!(title(b), "New board");
    b.button(Right);
    assert_eq!(title(b), "Choose a PIN");
    b.button(Right);
    enter_pin(b, pin);
    assert_eq!(title(b), "PIN again");
    enter_pin(b, pin);
}

/// Runs a whole setup through the screens and returns the key.
pub fn setup(b: &mut TestBoard, id: u16, app_random: [u8; 32], pin: &[u8]) -> [u8; 40] {
    start_setup(b, id, app_random, pin);
    let f = answer(b, id).unwrap();
    assert_eq!((f.ty, f.payload[0]), (ty::A_KEY, 0));
    let key = f.payload[1..].try_into().unwrap();
    assert_eq!(title(b), "Key check code");
    press(b, &[Right, Right]);
    assert_eq!(title(b), "Winterlock");
    key
}

/// The flash of a board that was set up, with the key.
pub fn ready_flash() -> (SimFlash, [u8; 40]) {
    let mut b = boot(Shared::new());
    let key = setup(&mut b, 1, [9; 32], PIN);
    (b.platform.flash.snapshot(), key)
}

/// Unlocks with the PIN: the board at its PIN screen.
pub fn unlock(b: &mut TestBoard) {
    assert_eq!(title(b), "Enter PIN");
    enter_pin(b, PIN);
    assert_eq!(title(b), "Winterlock", "{:?}", text(b));
    assert!(b.unlocked());
}

/// From home, or from the first warning of other data, to the erase.
pub fn erase_other(b: &mut TestBoard) {
    press(b, &[Right, Both, Both]);
}

// --- signing ---

pub fn page(title: &str, lines: &[&str]) -> Page {
    Page {
        title: title.into(),
        lines: lines.iter().map(|l| l.to_string()).collect(),
    }
}

pub fn statement(slot: u8, digest: [u8; 32]) -> Statement {
    Statement {
        slot,
        digest,
        pages: vec![
            page("Pay", &["0.5 ETH", "to 0x1234..5678"]),
            page("Sign it?", &["Safe nonce 7"]),
        ],
    }
}

/// Reviews and confirms a digest: what the request layer does, then the user.
pub fn confirm(b: &mut TestBoard, id: u16, slot: u8, digest: [u8; 32]) -> Result<(), Fail> {
    b.review(id, statement(slot, digest))?;
    assert_eq!((title(b), b.screen().corner.as_str()), ("Pay", "1/2"));
    press(b, &[Right, Both]);
    Ok(())
}

/// Takes a signature as the request layer does, and checks at this moment that its digest's record
/// is in the flash: a board started from a copy of the flash as it is now counts it.
pub fn take(b: &mut TestBoard) -> Option<Released> {
    let r = b.take_signed()?;
    let slot = r.slot as usize;
    let key = b.store().keys()[slot];
    let (store, _) = Store::open_with_limit(b.platform.flash.snapshot(), key.budget.limit)
        .expect("the flash opens");
    assert_eq!(
        store.keys()[slot].budget,
        key.budget,
        "a restart now counts what this board counts"
    );
    assert_eq!(
        key.budget.last,
        Some(r.digest),
        "the digest's record is the last one"
    );
    assert!(verify_proof(
        &key_material(&key.public_key),
        &r.digest,
        r.signed.member_proof()
    ));
    Some(r)
}

/// Signs a digest: the member's proof.
pub fn sign(b: &mut TestBoard, id: u16, slot: u8, digest: [u8; 32]) -> Vec<u8> {
    confirm(b, id, slot, digest).unwrap();
    assert_eq!(
        (title(b), text(b)[1].as_str()),
        ("Signed", "Pay"),
        "{:?}",
        text(b)
    );
    let r = take(b).expect("signed");
    assert_eq!((r.id, r.slot, r.digest), (id, slot, digest));
    assert!(b.take_signed().is_none(), "once");
    b.button(Right);
    r.signed.into_member_proof()
}
