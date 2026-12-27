//! The test bench: a board on a simulated flash, a platform that records what the board shows and
//! sends, and helpers that press the buttons through each flow.
#![allow(dead_code)]

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::OnceLock;

use embedded_storage::nor_flash::{ErrorType, NorFlash, ReadNorFlash};
use winterlock_board::input::Button::{self, Both, Right};
use winterlock_board::platform::Secret;
use winterlock_board::proto::{self, Deframer, Frame, Reader, ty};
use winterlock_board::sim::{SimError, SimFlash};
use winterlock_board::store::{Binding, KEY_LIMIT, NewKey, Store};
use winterlock_board::ui::{Body, Frame as Pixels, Screen};
use winterlock_board::{Board, Platform};
use winterlock_core::hex::{h20, h32};
use winterlock_core::leansphincs160::{Key, key_material, verify_proof};
use winterlock_core::leansphincs160_budget::DEVICE_LIMIT;
use winterlock_core::slip28;
use winterlock_request::Request;

/// A 64 KB partition: room for a setup, some keys and the PIN reserve, and quick to scan.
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
    pub rng: u64,
    pub sent: Vec<Frame>,
    /// Every screen shown, also those shown while the board worked.
    pub shown: Vec<Screen>,
    /// Run `both`'s jobs on two threads (as two cores would) or one after the other.
    pub threads: bool,
    pub jobs: usize,
    /// The last 32 bytes that the board asked its generator for at once.
    pub random32: [u8; 32],
}

impl TestPlatform {
    pub fn new(flash: Shared) -> Self {
        TestPlatform {
            flash,
            rng: 0x1234_5678_9ABC_DEF1,
            sent: Vec::new(),
            shown: Vec::new(),
            threads: false,
            jobs: 0,
            random32: [0; 32],
        }
    }
}

impl TestPlatform {
    /// At the moment a reply leaves: a board started from the flash as it is now has the key that
    /// signed, and the signature is of the digest that this key recorded last.
    fn check_recorded(&self, reply: &[u8]) {
        let proof = &reply[reply.len() - 6812..];
        let (st, _) =
            Store::open_with_limit(self.flash.snapshot(), DEVICE_LIMIT).expect("the flash opens");
        let signed = st.keys().iter().any(|k| {
            k.public_key[..] == proof[..40]
                && k.budget
                    .last
                    .is_some_and(|d| verify_proof(&k.material(), &d, proof))
        });
        assert!(signed, "a signature left the board without its record");
    }
}

impl Platform for TestPlatform {
    fn random(&mut self, out: &mut [u8]) {
        for b in out.iter_mut() {
            self.rng ^= self.rng << 13;
            self.rng ^= self.rng >> 7;
            self.rng ^= self.rng << 17;
            *b = self.rng as u8;
        }
        if let Ok(all) = (&*out).try_into() {
            self.random32 = all;
        }
    }

    fn show(&mut self, screen: &Screen, pixels: &Pixels) {
        if let Some(why) = screen.overflows() {
            panic!("a screen doesn't fit: {why}: {:?}", screen.text());
        }
        assert!(pixels.bits.iter().any(|&b| b != 0));
        self.shown.push(screen.clone());
    }

    fn send(&mut self, bytes: &[u8]) {
        let mut d = Deframer::new();
        d.push(bytes);
        let f = d.next_frame().expect("the board sends whole frames");
        assert_eq!((d.skipped, d.held()), (0, 0));
        if f.ty == ty::A_REPLY {
            self.check_recorded(&f.payload);
        }
        self.sent.push(f);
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
    assert_eq!(r.u8().unwrap(), 8);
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
    assert_eq!(r.u8().unwrap(), 4, "the slots");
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

/// Steps to a digit, or to "OK": the pad starts each one at a random digit.
pub fn step_to(b: &mut TestBoard, item: &str) {
    let shows = |b: &TestBoard| matches!(&b.screen().body, Body::Big { value, .. } if value.ends_with(item));
    for _ in 0..12 {
        if shows(b) {
            return;
        }
        b.button(Right);
    }
    panic!("no {item} on the pad: {:?}", text(b));
}

pub fn enter_pin(b: &mut TestBoard, pin: &[u8]) {
    for d in pin {
        step_to(b, &format!("[{d}]"));
        b.button(Both);
    }
    step_to(b, "[OK]");
    b.button(Both);
}

/// Runs a whole setup through the screens.
pub fn setup(b: &mut TestBoard, id: u16, pin: &[u8]) {
    request(b, ty::SETUP, id, &[]);
    assert_eq!(title(b), "New board");
    b.button(Right);
    assert_eq!(title(b), "Choose a PIN");
    b.button(Right);
    enter_pin(b, pin);
    assert_eq!(title(b), "PIN again");
    enter_pin(b, pin);
}

/// The flash of a board that was set up and has no key.
pub fn empty_flash() -> SimFlash {
    let mut b = boot(Shared::new());
    setup(&mut b, 1, PIN);
    assert_eq!(
        (answer(&b, 1).unwrap().ty, title(&b)),
        (ty::A_DONE, "Winterlock")
    );
    b.platform.flash.snapshot()
}

/// One key for all tests that need one: making it takes most of a second.
pub fn a_key() -> &'static Key {
    static KEY: OnceLock<Key> = OnceLock::new();
    KEY.get_or_init(|| slip28::leansphincs160_device_key(&ENTROPY).unwrap())
}

pub const ENTROPY: [u8; 32] = [0x77; 32];

/// The flash of a board with a key for each of these bindings.
pub fn flash_for(bindings: &[Binding]) -> SimFlash {
    let flash = Shared::from(empty_flash());
    let mut st = Store::open(flash.clone()).unwrap().0;
    let key = a_key();
    for &binding in bindings {
        let (public_key, nodes) = (key.public_key(), key.kept_nodes());
        st.add_key(&NewKey {
            public_key,
            binding,
            entropy: &Secret(ENTROPY),
            nodes,
        })
        .unwrap();
    }
    flash.snapshot()
}

/// The flash of a board with one key, for the wallet's own Safe on Sepolia, and the stamp that a
/// vote of that key has.
pub fn ready_flash() -> (SimFlash, [u8; 32]) {
    let r = Request::parse(&Enrol::default().bytes(), None).unwrap();
    let material = key_material(&a_key().public_key());
    let stamp = r.registration(material).unwrap();
    let e = Enrol::default();
    let place = r.place().unwrap();
    let binding = Binding {
        place,
        chain: e.chain,
        owner: r.owner,
        plan: e.plan,
        row: e.row,
        safe: e.scope,
        stamp,
    };
    (flash_for(&[binding]), stamp)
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

// --- requests, encoded here as docs/signer-protocol.md says ---

/// The wallet of the shared vectors: its first manager key and its own Safe.
pub const GENESIS: [u8; 32] =
    h32("6e030e565ee5c881a76bd7b71cd2da83edc80d7b7e7b1431e0a48a61c7eb8a36");
pub const SAFE: [u8; 20] = h20("64D059a3fBbe61D56C9624cAC425FC8c13ec5eD2");
pub const SHARED: [u8; 20] = [0x5A; 20];
pub const SEPOLIA: u64 = 11_155_111;
/// Rows that the request crate takes: the wallet's own Safe, and the first shared one.
pub const OWN: u128 = 1 << 64;
pub const TEAM: u128 = OWN + 2;

fn header(kind: u8, chain: u64) -> Vec<u8> {
    [b"WLQ1", &[kind][..], &chain.to_be_bytes(), &GENESIS].concat()
}

/// Kind 09.
#[derive(Clone)]
pub struct Enrol {
    pub chain: u64,
    pub plan: [u8; 32],
    pub stamp: [u8; 32],
    pub manager: u8,
    pub profile: u8,
    pub row: u128,
    pub epoch: u64,
    pub scope: [u8; 20],
    pub rights: u8,
    pub deadline: u64,
}

impl Default for Enrol {
    fn default() -> Self {
        Enrol {
            chain: SEPOLIA,
            plan: [0x91; 32],
            stamp: [0x92; 32],
            manager: 1,
            profile: 4,
            row: OWN,
            epoch: 0,
            scope: SAFE,
            rights: 24,
            deadline: 1_800_003_600,
        }
    }
}

impl Enrol {
    /// A key for a shared Safe.
    pub fn shared() -> Self {
        Enrol {
            row: TEAM,
            scope: SHARED,
            rights: 8,
            ..Default::default()
        }
    }

    pub fn bytes(&self) -> Vec<u8> {
        [
            &header(9, self.chain)[..],
            &self.plan,
            &self.stamp,
            &[self.manager],
            &GENESIS,
            &[self.profile],
            &self.row.to_be_bytes(),
            &[0; 32],
            &self.epoch.to_be_bytes(),
            &[0; 8],
            &self.scope,
            &[self.rights],
            &self.deadline.to_be_bytes(),
        ]
        .concat()
    }

    /// The vote of the key whose registration is `stamp`.
    pub fn vote(&self, stamp: [u8; 32]) -> Vote {
        Vote {
            chain: self.chain,
            plan: self.plan,
            row: self.row,
            stamp,
            safe: self.scope,
            site: String::new(),
        }
    }
}

/// Kinds 10 and 11, without their content.
#[derive(Clone)]
pub struct Vote {
    pub chain: u64,
    pub plan: [u8; 32],
    pub row: u128,
    pub stamp: [u8; 32],
    pub safe: [u8; 20],
    pub site: String,
}

impl Vote {
    pub fn bytes(&self, kind: u8, content: &[u8]) -> Vec<u8> {
        [
            &header(kind, self.chain)[..],
            &self.plan,
            &self.row.to_be_bytes(),
            &self.stamp,
            &self.safe,
            &(self.site.len() as u16).to_be_bytes(),
            self.site.as_bytes(),
            &(content.len() as u32).to_be_bytes(),
            content,
        ]
        .concat()
    }

    pub fn tx(&self, tx: &Tx) -> Vec<u8> {
        self.bytes(0x10, &tx.bytes())
    }

    /// 0.5 ETH at this nonce.
    pub fn pay(&self, nonce: u64) -> Vec<u8> {
        self.tx(&Tx {
            nonce,
            ..Default::default()
        })
    }

    pub fn message(&self, message: &[u8]) -> Vec<u8> {
        self.bytes(0x11, message)
    }
}

/// The ten fields of a Safe transaction.
#[derive(Clone)]
pub struct Tx {
    pub to: [u8; 20],
    pub value: u128,
    pub data: Vec<u8>,
    pub operation: u8,
    pub gas: [u128; 3],
    pub token: [u8; 20],
    pub receiver: [u8; 20],
    pub nonce: u64,
}

impl Default for Tx {
    fn default() -> Self {
        Tx {
            to: [0x11; 20],
            value: 500_000_000_000_000_000,
            data: vec![],
            operation: 0,
            gas: [0; 3],
            token: [0; 20],
            receiver: [0; 20],
            nonce: 7,
        }
    }
}

pub fn word(v: u128) -> [u8; 32] {
    let mut w = [0; 32];
    w[16..].copy_from_slice(&v.to_be_bytes());
    w
}

impl Tx {
    pub fn bytes(&self) -> Vec<u8> {
        [
            &self.to[..],
            &word(self.value),
            &[self.operation],
            self.gas.map(word).as_flattened(),
            &self.token,
            &self.receiver,
            &word(self.nonce as u128),
            &self.data,
        ]
        .concat()
    }

    /// transfer(address,uint256) to a token contract.
    pub fn token(token: [u8; 20], to: [u8; 20], units: u128) -> Tx {
        let data = [&[0xa9, 0x05, 0x9c, 0xbb][..], &[0; 12], &to, &word(units)].concat();
        Tx {
            to: token,
            value: 0,
            data,
            ..Default::default()
        }
    }
}

// --- approving ---

/// Sends a request: an enrolment in its own frame, with 32 bytes of the app's.
pub fn ask(b: &mut TestBoard, id: u16, bytes: &[u8]) {
    if bytes.get(4) == Some(&9) {
        request(b, ty::ENROL, id, &[&[id as u8; 32], bytes].concat());
    } else {
        request(b, ty::SIGN, id, bytes);
    }
}

/// The computer gives up the review on the screen, and the user leaves the screen that says so.
pub fn cancel(b: &mut TestBoard, id: u16) {
    request(b, ty::CANCEL, id, &[]);
    assert_eq!(
        (title(b), answer(b, id).unwrap().ty),
        ("Cancelled", ty::A_DONE)
    );
    b.button(Both);
    assert_eq!(title(b), "Winterlock");
}

/// The pages of the review on the screen, read by pressing through it, up to the last one. Both
/// buttons lead past a first approval.
pub fn read_pages(b: &mut TestBoard) -> Vec<Vec<String>> {
    let mut pages = vec![text(b)];
    while b.screen().right != "hold both: approve" {
        let gate = b.screen().right == "hold both: go on";
        b.button(if gate { Both } else { Right });
        let (page, of) = b.screen().corner.split_once('/').expect("a review");
        pages.push(text(b));
        assert!(
            page.parse::<usize>().unwrap() == pages.len() && pages.len() <= of.parse().unwrap()
        );
    }
    pages
}

/// Sends a request, reads its pages and approves it: the reply, or the refusal's code and text.
pub fn approve(b: &mut TestBoard, id: u16, bytes: &[u8]) -> Result<Vec<u8>, (u8, String)> {
    b.platform.sent.clear();
    ask(b, id, bytes);
    if answer(b, id).is_some() {
        return Err(error(b, id));
    }
    read_pages(b);
    b.button(Both);
    let f = answer(b, id).expect("a reply");
    if f.ty != ty::A_REPLY {
        let e = error(b, id);
        b.button(Right);
        return Err(e);
    }
    let reply = f.payload.clone();
    let hash = winterlock_core::keccak::keccak256(bytes);
    assert_eq!(reply[..37], [b"WLA1", &bytes[4..5], &hash].concat());
    while title(b) != "Winterlock" {
        b.button(Right);
    }
    Ok(reply)
}

/// Sends a request that the board refuses at once: no screen is shown and nothing is written. The
/// refusal's code and text.
pub fn refuses(b: &mut TestBoard, raw: &[u8]) -> (u8, String) {
    let before = (b.platform.shown.len(), b.platform.flash.ops());
    ask(b, 77, raw);
    let e = error(b, 77);
    assert_eq!(
        (b.platform.shown.len(), b.platform.flash.ops()),
        before,
        "{}",
        e.1
    );
    e
}

/// Approves a request that the board signs: the proof.
pub fn sign(b: &mut TestBoard, id: u16, bytes: &[u8]) -> Vec<u8> {
    let reply = approve(b, id, bytes).expect("signed");
    reply[reply.len() - 6812..].to_vec()
}

/// The material in an enrolment's reply.
pub fn material(reply: &[u8]) -> [u8; 32] {
    assert_eq!(reply.len(), 37 + 32 + 6812);
    reply[37..69].try_into().unwrap()
}
