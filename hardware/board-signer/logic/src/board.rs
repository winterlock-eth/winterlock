//! The board: button events and link frames in, screens and answers out. One request is worked on
//! at a time; it is answered when its flow ends.
//!
//! - **Setup** on a blank board: a PIN of 4 to 8 digits, twice; the board's first payment key, from
//!   its own randomness hashed with the app's; the key's check code on the screen. The board shows
//!   no words: a lost board is replaced by a new key that the wallet's manager allows.
//! - **Unlock:** the PIN at every start, each try counted in flash before it is checked; three
//!   wrong in a row erase the keys.
//! - **Sign:** the layer that reads requests hands a [`Statement`] to [`Board::review`]. The board
//!   shows its pages. Both buttons held on the last one make it an approved statement, and only
//!   that is signed: decide, write the digest's record, read it back, sign, release.
//! - **Erase** from the menu, of a damaged log, and of another firmware's data.
//!
//! The PIN keeps others from using the board through its buttons and its link. The flash isn't
//! encrypted: whoever reads the chip reads the keys.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use embedded_storage::nor_flash::NorFlash;
use winterlock_core::leansphincs160::Key;
use winterlock_core::leansphincs160_budget::{Signed, Step};
use winterlock_core::stateless::budget::{self, Decision, Digest};

use crate::entry::PinPad;
use crate::input::Button;
use crate::keys::{self, ROUNDS};
use crate::platform::{Platform, Secret};
use crate::proto::{self, Code, Fail, Request, Writer, ty};
use crate::store::{KEY_LIMIT, MAX_KEYS, NewKey, Opened, Other, Phase, Store, StoreError};
use crate::ui::{self, Body, Screen, wrap};

/// Wrong PINs in a row that erase the board.
pub const PIN_TRIES: u8 = 3;
/// The refusal of a key that has recorded as many digests as it may.
pub const SPENT: &str = "This key has given all its signatures. Replace it.";
const KEY_TIME: &str = "about 30 s";
const SIGN_TIME: &str = "about 5 s";

/// A page of a review: a title and up to four lines. The board adds the page's number and what
/// the buttons do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Page {
    pub title: String,
    pub lines: Vec<String>,
}

/// What the request layer asks the user to approve: the digest that the key of `slot` signs, and
/// the pages that say what it stands for. That the pages describe the digest is that layer's to
/// ensure: the board doesn't know what a digest means.
///
/// At least two pages. A request can arrive while the user already holds both buttons for another
/// screen; the step to the last page takes a press of its own, so that hold can't confirm it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub slot: u8,
    pub digest: Digest,
    pub pages: Vec<Page>,
}

/// A statement whose last page was confirmed with both buttons. Only [`Board::button`] makes one.
struct Approved {
    slot: u8,
    digest: Digest,
    /// The first page the review showed: its title and lines.
    lines: Vec<String>,
}

/// A signature that may leave the board: its digest's record is in the flash.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Released {
    /// The request's id, as [`Board::review`] got it.
    pub id: u16,
    pub slot: u8,
    pub digest: Digest,
    pub signed: Signed,
}

/// Why the board was erased.
#[derive(Clone, Copy)]
enum Why {
    /// The last wrong PIN.
    Pins,
    /// At the start: see [`Opened::Wiped`].
    Start,
    Asked,
}

struct Review {
    id: u16,
    statement: Statement,
}

enum Mode {
    Blank,
    /// Another firmware's data, then the two warnings before it is erased.
    Other(u8),
    Damaged(&'static str),
    /// An erase failed: nothing more until a restart.
    Failed,
    Erased(Why),
    Locked(PinPad),
    WrongPin(u8),
    /// The log has no room for a PIN try.
    Full,
    Home,
    Menu(usize),
    CheckCode(usize),
    EraseConfirm,
    SetupIntro,
    PinIntro,
    PinNew(PinPad),
    PinAgain(PinPad, Vec<u8>),
    PinMismatch,
    /// The new key's check code, then what to do with it.
    NewKey(u8),
    Review(Box<Review>, usize),
    Result {
        title: &'static str,
        lines: Vec<String>,
    },
}

const CODE: &str = "Key check code";
const ERASE: &str = "Erase this board";
const MENU: [&str; 3] = [CODE, ERASE, "Back"];

/// A setup under way.
struct Setup {
    id: u16,
    app_random: [u8; 32],
}

/// What an unlock gives: one key at a time, open, until the board restarts or is erased.
struct Session {
    slot: u8,
    key: Key,
}

/// The board.
pub struct Board<F: NorFlash, P: Platform> {
    store: Store<F>,
    pub platform: P,
    mode: Mode,
    setup: Option<Setup>,
    session: Option<Session>,
    released: Option<Released>,
    /// The review a TEST_SIGN asked for: its signature leaves in an answer of the test build.
    #[cfg(feature = "test-hooks")]
    test_sign: Option<u16>,
    screen: Screen,
    version: &'static str,
}

fn store_fail(e: StoreError) -> Fail {
    match e {
        StoreError::Full => Fail::new(Code::StorageFull, "the board's storage is full"),
        StoreError::Damaged => Fail::new(Code::Damaged, "the board's storage is damaged: erase it"),
        _ => Fail::new(
            Code::Storage,
            "the board's storage failed: nothing was signed; restart the board",
        ),
    }
}

fn progress(title: &str, text: &str, done: usize, total: usize, note: &str) -> Screen {
    let (done, total) = (done as u32, total as u32);
    let body = Body::Progress {
        text: text.into(),
        done,
        total,
        note: note.into(),
    };
    Screen {
        body,
        ..Screen::lines(title, &[], "", "")
    }
}

fn show<P: Platform>(platform: &mut P, screen: &Screen) {
    platform.show(screen, &screen.render());
}

impl<F: NorFlash, P: Platform> Board<F, P> {
    /// Opens the storage, shows the first screen and tells the app the board started. `version` is
    /// the firmware's version, for the status answer.
    pub fn new(flash: F, platform: P, version: &'static str) -> Result<Self, StoreError> {
        Self::with_limit(flash, platform, version, KEY_LIMIT)
    }

    /// [`Board::new`] with another limit of digests for every key, for the tests
    /// ([`Store::open_with_limit`]).
    pub fn with_limit(
        flash: F,
        mut platform: P,
        version: &'static str,
        limit: u64,
    ) -> Result<Self, StoreError> {
        let screen = Screen::lines(
            "Starting",
            &["Reading the storage.", "This can take some", "seconds."],
            "",
            "",
        );
        show(&mut platform, &screen);
        let (store, opened) = match Store::open_with_limit(flash, limit) {
            Ok(opened) => opened,
            Err(e) => {
                let lines = [
                    "The storage can't be",
                    "read or written.",
                    "Restart the board.",
                ];
                show(
                    &mut platform,
                    &Screen::lines("Storage error", &lines, "", ""),
                );
                return Err(e);
            }
        };
        let mut b = Board {
            store,
            platform,
            mode: Mode::Blank,
            setup: None,
            session: None,
            released: None,
            #[cfg(feature = "test-hooks")]
            test_sign: None,
            screen,
            version,
        };
        if opened == Opened::Wiped {
            b.go(Mode::Erased(Why::Start));
        } else {
            b.rest();
        }
        let payload = b.status_payload();
        b.send(ty::EV_BOOTED, 0, &payload);
        Ok(b)
    }

    /// The screen shown now.
    pub fn screen(&self) -> &Screen {
        &self.screen
    }

    pub fn store(&self) -> &Store<F> {
        &self.store
    }

    pub fn unlocked(&self) -> bool {
        self.session.is_some()
    }

    // --- for the layer that reads requests ---

    /// Shows a statement's pages and signs it if the user confirms the last one. An `Err` is a
    /// refusal at once: nothing was shown. Otherwise the review ends in one of two ways: its
    /// signature is at [`Board::take_signed`], or an ERROR answer to `id` has been sent (rejected
    /// or cancelled, a budget that is spent, a storage that failed).
    pub fn review(&mut self, id: u16, statement: Statement) -> Result<(), Fail> {
        self.usable()?;
        let key = self
            .store
            .key(statement.slot)
            .map_err(|_| Fail::new(Code::Refused, "the board has no such key"))?;
        match budget::decide(&key.budget, &statement.digest) {
            Decision::Spent => return Err(Fail::new(Code::Refused, SPENT)),
            Decision::Write(_) if self.store.stopped() => {
                return Err(store_fail(StoreError::Stopped));
            }
            _ => {}
        }
        let n = statement.pages.len();
        if n < 2 || !(0..n).all(|page| readable(&review_page(&statement, page))) {
            return Err(Fail::new(Code::Refused, "the board can't show this review"));
        }
        self.released = None;
        self.go(Mode::Review(Box::new(Review { id, statement }), 0));
        Ok(())
    }

    /// The signature of the last review that was confirmed, once.
    pub fn take_signed(&mut self) -> Option<Released> {
        self.released.take()
    }

    /// Makes a further payment key (about half a minute) and returns its slot. The key stays until
    /// the board is erased, and there are [`MAX_KEYS`] slots: call this only once the user has
    /// approved a new key on the board.
    pub fn add_key(&mut self, app_random: &[u8; 32]) -> Result<u8, Fail> {
        self.usable()?;
        if self.store.keys().len() >= MAX_KEYS {
            return Err(Fail::new(
                Code::Refused,
                "the board holds as many keys as it can",
            ));
        }
        let (entropy, key) = self.make_key(app_random, "New key")?;
        let new = NewKey {
            public_key: key.public_key(),
            entropy: &entropy,
            nodes: key.kept_nodes(),
        };
        let made = self.store.add_key(&new).map_err(store_fail);
        self.rest();
        made
    }

    /// Whether a request that needs an open key can start now.
    fn usable(&self) -> Result<(), Fail> {
        if self.pending().is_some() {
            return Err(Fail::new(
                Code::Busy,
                "the board is busy with another request",
            ));
        }
        match self.store.phase() {
            Phase::Ready if self.session.is_some() => Ok(()),
            Phase::Ready => Err(Fail::new(Code::Locked, "enter the PIN on the board first")),
            Phase::Blank => Err(Fail::new(Code::NotSetUp, "the board isn't set up")),
            p => Err(phase_fail(p)),
        }
    }

    // --- screens ---

    fn go(&mut self, mode: Mode) {
        self.mode = mode;
        self.screen = self.build_screen();
        show(&mut self.platform, &self.screen);
    }

    fn progress(&mut self, title: &str, text: &str, note: &str) {
        self.screen = progress(title, text, 0, 1, note);
        show(&mut self.platform, &self.screen);
    }

    /// Back to where the board rests: home if unlocked, else the PIN or what the storage says.
    fn rest(&mut self) {
        self.go(match self.store.phase() {
            Phase::Blank => Mode::Blank,
            Phase::Ready if self.session.is_some() => Mode::Home,
            Phase::Ready => Mode::Locked(PinPad::new()),
            Phase::Damaged(why) => Mode::Damaged(why),
            Phase::Other(_) => Mode::Other(0),
            Phase::Failed => Mode::Failed,
        });
    }

    fn result(&mut self, title: &'static str, text: &str) {
        self.go(Mode::Result {
            title,
            lines: wrap(text, ui::COLS),
        });
    }

    fn code_screen(&self, slot: usize) -> Screen {
        let w = keys::check_code(&self.store.keys()[slot].public_key);
        let lines = w.chunks(2).map(|two| two.join(" ")).collect();
        let s = Screen {
            body: Body::Lines(lines),
            ..Screen::lines(CODE, &[], "", "")
        };
        match self.store.keys().len() {
            1 => s,
            n => s.with_corner(&format!("{}/{n}", slot + 1)),
        }
    }

    fn build_screen(&self) -> Screen {
        let s = Screen::lines;
        let pad = |title: &str, pad: &PinPad, below: String| Screen {
            body: Body::Big {
                above: String::new(),
                value: pad.shown(),
                below,
            },
            ..s(title, &[], "< > change", pad.hint())
        };
        match &self.mode {
            Mode::Blank => s(
                "Winterlock",
                &[
                    "Payment signer.",
                    "Not set up. Open the",
                    "wallet to set up this",
                    "board.",
                ],
                "",
                "",
            ),
            Mode::Other(0) => {
                let lines = match self.store.phase() {
                    Phase::Other(Other::Earlier) => [
                        "From an earlier board",
                        "firmware. It can hold",
                        "your only key.",
                        "Nothing was changed.",
                    ],
                    Phase::Other(Other::Later) => [
                        "From another version",
                        "of this firmware. Not",
                        "read, and nothing was",
                        "changed.",
                    ],
                    _ => [
                        "Not this firmware's,",
                        "or an erase that was",
                        "cut short. Nothing",
                        "was changed.",
                    ],
                };
                s("Other data stored", &lines, "", "erase options >")
            }
            Mode::Other(1) => s(
                "Erase stored data?",
                &["This can destroy", "your only key."],
                "< back",
                "hold both: review",
            ),
            Mode::Other(_) => s(
                "Last warning",
                &[
                    "Cannot be undone.",
                    "Hold both again to",
                    "erase ALL board data.",
                ],
                "< cancel",
                "hold both: erase",
            ),
            Mode::Damaged(why) => {
                let mut lines = wrap(why, ui::COLS);
                lines.truncate(3);
                lines.push("It signs nothing.".into());
                Screen {
                    body: Body::Lines(lines),
                    ..s("Storage damaged", &[], "", "hold both: erase")
                }
            }
            Mode::Failed => s(
                "Erase failed",
                &["Data may remain.", "Restart the board."],
                "",
                "",
            ),
            Mode::Erased(why) => {
                let lines: &[&str] = match why {
                    Why::Pins => &[
                        "3 wrong PINs: the",
                        "keys are gone. The",
                        "wallet must allow a",
                        "new key.",
                    ],
                    Why::Start => &[
                        "An erase or a setup",
                        "didn't finish, or 3",
                        "wrong PINs: the board",
                        "erased itself.",
                    ],
                    Why::Asked => &[
                        "The storage is empty.",
                        "The wallet must allow",
                        "a new key.",
                    ],
                };
                s("Erased", lines, "", "next >")
            }
            Mode::Locked(p) => {
                let below = match self.store.tries() {
                    0 => String::new(),
                    n => format!("{} tries left", PIN_TRIES.saturating_sub(n)),
                };
                pad("Enter PIN", p, below)
            }
            Mode::WrongPin(left) => {
                let l = format!("{left} more wrong and");
                s(
                    "Wrong PIN",
                    &["That PIN is wrong.", &l, "the board erases", "itself."],
                    "",
                    "next >",
                )
            }
            Mode::Full => s(
                "Storage full",
                &[
                    "No room for another",
                    "PIN try. The board",
                    "can only be erased.",
                ],
                "",
                "hold both: erase",
            ),
            Mode::Home => {
                let keys = self.store.keys();
                let k = format!("Keys: {} of {MAX_KEYS}", keys.len());
                let n = format!(
                    "Signatures: {}",
                    keys.iter().map(|k| k.budget.count).sum::<u64>()
                );
                s("Winterlock", &["Payment signer.", &k, &n], "", "menu >")
            }
            Mode::Menu(cursor) => Screen {
                body: Body::Choices {
                    items: MENU.iter().map(|m| m.to_string()).collect(),
                    cursor: *cursor,
                },
                ..s("Menu", &[], "< > move", "hold both: open")
            },
            Mode::CheckCode(slot) => {
                let right = if slot + 1 < self.store.keys().len() {
                    "next key >"
                } else {
                    ""
                };
                Screen {
                    left: "< back".into(),
                    right: right.into(),
                    ..self.code_screen(*slot)
                }
            }
            Mode::EraseConfirm => s(
                "Erase board?",
                &[
                    "Deletes its keys. The",
                    "wallet must then",
                    "allow a new key.",
                ],
                "< no",
                "hold both: erase",
            ),
            Mode::SetupIntro => s(
                "New board",
                &[
                    "The board makes its",
                    "own payment key.",
                    "There are no words",
                    "to write down.",
                ],
                "< cancel",
                "next >",
            ),
            Mode::PinIntro => s(
                "Choose a PIN",
                &[
                    "4 to 8 digits. The",
                    "board asks for it at",
                    "every start. 3 wrong",
                    "in a row erase it.",
                ],
                "",
                "next >",
            ),
            Mode::PinNew(p) => pad("Choose a PIN", p, String::new()),
            Mode::PinAgain(p, _) => pad("PIN again", p, String::new()),
            Mode::PinMismatch => s(
                "PINs differ",
                &["The two PINs aren't", "the same. Choose it", "again."],
                "",
                "next >",
            ),
            Mode::NewKey(0) => Screen {
                right: "next >".into(),
                ..self.code_screen(0)
            },
            Mode::NewKey(_) => s(
                "Same words?",
                &[
                    "The wallet shows the",
                    "key's words too. If",
                    "they differ, don't",
                    "allow the key.",
                ],
                "< words",
                "next >",
            ),
            Mode::Review(r, page) => review_page(&r.statement, *page),
            Mode::Result { title, lines } => Screen {
                body: Body::Lines(lines.clone()),
                ..s(title, &[], "", "next >")
            },
        }
    }

    // --- buttons ---

    pub fn button(&mut self, b: Button) {
        use Button::*;
        let mode = core::mem::replace(&mut self.mode, Mode::Blank);
        let next = match (mode, b) {
            (Mode::Other(0), Right) => Mode::Other(1),
            (Mode::Other(1), Both) => Mode::Other(2),
            (Mode::Other(2), Both) => return self.erase(Why::Asked),
            (Mode::Other(_), _) => Mode::Other(0),
            (Mode::Damaged(_) | Mode::Full, Both) => Mode::EraseConfirm,
            (Mode::Erased(_), Right | Both) => Mode::Blank,
            // the PIN
            (Mode::Locked(mut pad), Left | Right) => {
                pad.step(if b == Left { -1 } else { 1 });
                Mode::Locked(pad)
            }
            (Mode::Locked(mut pad), Both) => match pad.take() {
                None => Mode::Locked(pad),
                Some(pin) => return self.check_pin(pin),
            },
            (Mode::WrongPin(_), Right | Both) => Mode::Locked(PinPad::new()),
            // home and the menu
            (Mode::Home, Right) => Mode::Menu(0),
            (Mode::Home, Left) => Mode::Menu(MENU.len() - 1),
            (Mode::Menu(c), Left) => Mode::Menu((c + MENU.len() - 1) % MENU.len()),
            (Mode::Menu(c), Right) => Mode::Menu((c + 1) % MENU.len()),
            (Mode::Menu(c), Both) => match MENU[c] {
                CODE => Mode::CheckCode(0),
                ERASE => Mode::EraseConfirm,
                _ => Mode::Home,
            },
            (Mode::CheckCode(0), Left) => Mode::Menu(0),
            (Mode::CheckCode(slot), Left) => Mode::CheckCode(slot - 1),
            (Mode::CheckCode(slot), Right) if slot + 1 < self.store.keys().len() => {
                Mode::CheckCode(slot + 1)
            }
            (Mode::EraseConfirm, Left) => return self.rest(),
            (Mode::EraseConfirm, Both) => return self.erase(Why::Asked),
            // setup
            (Mode::SetupIntro, Left) => {
                if let Some(s) = self.setup.take() {
                    self.fail(
                        s.id,
                        Fail::new(Code::Rejected, "setup cancelled on the board"),
                    );
                }
                return self.rest();
            }
            (Mode::SetupIntro, Right) => Mode::PinIntro,
            (Mode::PinIntro | Mode::PinMismatch, Right | Both) => Mode::PinNew(PinPad::new()),
            (Mode::PinNew(mut pad), Left | Right) => {
                pad.step(if b == Left { -1 } else { 1 });
                Mode::PinNew(pad)
            }
            (Mode::PinNew(mut pad), Both) => match pad.take() {
                None => Mode::PinNew(pad),
                Some(pin) => Mode::PinAgain(PinPad::new(), pin),
            },
            (Mode::PinAgain(mut pad, first), Left | Right) => {
                pad.step(if b == Left { -1 } else { 1 });
                Mode::PinAgain(pad, first)
            }
            (Mode::PinAgain(mut pad, mut first), Both) => match pad.take() {
                None => Mode::PinAgain(pad, first),
                Some(mut pin) => {
                    let same = pin == first;
                    forget(&mut first);
                    if same {
                        return self.finish_setup(pin);
                    }
                    forget(&mut pin);
                    Mode::PinMismatch
                }
            },
            (Mode::NewKey(0), Right | Both) => Mode::NewKey(1),
            (Mode::NewKey(1), Left) => Mode::NewKey(0),
            (Mode::NewKey(_), Right | Both) => Mode::Home,
            // a review
            (Mode::Review(r, 0), Left) => {
                self.fail(r.id, Fail::new(Code::Rejected, "rejected on the board"));
                return self.result("Rejected", "Nothing was signed.");
            }
            (Mode::Review(r, page), Left) => Mode::Review(r, page - 1),
            (Mode::Review(r, page), Right) if page + 1 < r.statement.pages.len() => {
                Mode::Review(r, page + 1)
            }
            (Mode::Review(r, page), Both) if page + 1 == r.statement.pages.len() => {
                let Review {
                    id,
                    statement:
                        Statement {
                            slot,
                            digest,
                            mut pages,
                        },
                } = *r;
                let first = pages.swap_remove(0);
                let lines = core::iter::once(first.title).chain(first.lines).collect();
                return self.sign(
                    id,
                    Approved {
                        slot,
                        digest,
                        lines,
                    },
                );
            }
            (Mode::Result { .. }, Right | Both) => return self.rest(),
            // any other press changes nothing
            (mode, _) => mode,
        };
        self.go(next);
    }

    // --- the PIN ---

    fn check_pin(&mut self, mut pin: Vec<u8>) {
        let tries = match self.store.pin_try() {
            Ok(tries) => tries,
            Err(e) => {
                forget(&mut pin);
                return match e {
                    StoreError::Full => self.go(Mode::Full),
                    e => self.storage_failed(None, e),
                };
            }
        };
        let (salt, check) = *self.store.pin().expect("set up");
        let right = keys::pin_check(&salt, &pin) == check;
        forget(&mut pin);
        if !right {
            if tries >= PIN_TRIES {
                return self.erase(Why::Pins);
            }
            return self.go(Mode::WrongPin(PIN_TRIES - tries));
        }
        if let Err(e) = self.store.pin_ok() {
            return self.storage_failed(None, e);
        }
        self.progress("Unlocking", "Reading the key", "");
        match self.open_key(0) {
            Ok(()) => self.go(Mode::Home),
            Err(e) => self.storage_failed(None, e),
        }
    }

    /// Makes the key of `slot` the open one. A key whose record doesn't give its public key damages
    /// the board.
    fn open_key(&mut self, slot: u8) -> Result<(), StoreError> {
        if self.session.as_ref().is_some_and(|s| s.slot == slot) {
            return Ok(());
        }
        let public_key = self.store.key(slot)?.public_key;
        let (entropy, nodes) = self.store.key_parts(slot)?;
        let Some(key) = keys::open(&entropy, nodes, &public_key) else {
            self.session = None;
            self.store
                .mark_damaged("A stored key isn't what its record says.");
            return Err(StoreError::Damaged);
        };
        self.session = Some(Session { slot, key });
        Ok(())
    }

    fn storage_failed(&mut self, id: Option<u16>, e: StoreError) {
        if let Some(id) = id {
            self.fail(id, store_fail(e));
        }
        match e {
            StoreError::Damaged => self.rest(),
            StoreError::Full => self.result(
                "Storage full",
                "Nothing was signed. The board takes no more signatures.",
            ),
            _ => self.result(
                "Storage error",
                "The storage failed. Nothing was signed. Restart the board.",
            ),
        }
    }

    fn erase(&mut self, why: Why) {
        self.session = None;
        self.setup = None;
        self.released = None;
        self.progress("Erasing", "Erasing the storage", "keep the power on");
        match self.store.wipe() {
            Ok(()) => self.go(Mode::Erased(why)),
            Err(_) => self.rest(),
        }
    }

    // --- keys ---

    /// Makes a key from the board's randomness and the app's, on both cores.
    fn make_key(&mut self, app_random: &[u8; 32], title: &str) -> Result<(Secret, Key), Fail> {
        let mut board_random = Secret([0; 32]);
        self.platform.random(&mut board_random.0);
        let entropy = keys::mix_entropy(&board_random, app_random);
        let text = "Making the key";
        show(
            &mut self.platform,
            &progress(title, text, 0, ROUNDS, KEY_TIME),
        );
        let made = keys::make(&mut self.platform, &entropy, |platform, round| {
            show(platform, &progress(title, text, round, ROUNDS, KEY_TIME));
        });
        made.map(|key| (entropy, key))
            .map_err(|_| Fail::new(Code::Storage, "the key could not be made"))
    }

    fn finish_setup(&mut self, mut pin: Vec<u8>) {
        let Setup { id, app_random } = self.setup.take().expect("a setup");
        let mut salt = [0u8; 32];
        self.platform.random(&mut salt);
        let check = keys::pin_check(&salt, &pin);
        forget(&mut pin);
        let (entropy, key) = match self.make_key(&app_random, "Setting up") {
            Ok(made) => made,
            Err(f) => {
                self.fail(id, f);
                return self.result("Failed", "The key could not be made.");
            }
        };
        let public_key = key.public_key();
        let new = NewKey {
            public_key,
            entropy: &entropy,
            nodes: key.kept_nodes(),
        };
        if let Err(e) = self.store.setup(&new, &salt, &check) {
            self.fail(id, store_fail(e));
            return self.result(
                "Storage error",
                "The storage failed. The board isn't set up. Restart it.",
            );
        }
        self.session = Some(Session { slot: 0, key });
        let mut w = Writer::new();
        w.u8(0).bytes(&public_key);
        self.send(ty::A_KEY, id, &w.0);
        self.go(Mode::NewKey(0));
    }

    /// Signs an approved statement. Each turn asks the key's budget machine: it names the digest's
    /// record first, which is written, read back and read into the machine; then it says sign. So a
    /// signature exists only once its record is in the flash, and a power cut at any point leaves
    /// either no record, or a record that is counted and whose digest signs again without another.
    fn sign(&mut self, id: u16, a: Approved) {
        self.progress("Signing", &a.lines[0], SIGN_TIME);
        if let Err(e) = self.open_key(a.slot) {
            return self.storage_failed(Some(id), e);
        }
        let mut written = false;
        let signed = loop {
            let budget = match self.store.key(a.slot) {
                Ok(key) => key.budget,
                Err(e) => return self.storage_failed(Some(id), e),
            };
            let key = &self.session.as_ref().expect("opened above").key;
            match keys::sign(&mut self.platform, key, &budget, &a.digest) {
                Ok(Step::Signed(signed)) => break signed,
                Ok(Step::Write(d)) if !written => {
                    if let Err(e) = self.store.record(a.slot, &d) {
                        return self.storage_failed(Some(id), e);
                    }
                    written = true;
                }
                Ok(Step::Spent) => return self.refuse(id, SPENT),
                Ok(Step::Write(_)) | Err(_) => {
                    return self.refuse(id, "the signature could not be made");
                }
            }
        };
        self.released = Some(Released {
            id,
            slot: a.slot,
            digest: a.digest,
            signed,
        });
        #[cfg(feature = "test-hooks")]
        if self.test_sign.take() == Some(id)
            && let Some(r) = self.take_signed()
        {
            self.send(ty::A_TEST_PROOF, id, r.signed.member_proof());
        }
        let mut lines = a.lines;
        lines.truncate(ui::ROWS);
        self.go(Mode::Result {
            title: "Signed",
            lines,
        });
    }

    fn refuse(&mut self, id: u16, text: &'static str) {
        self.fail(id, Fail::new(Code::Refused, text));
        self.result("Refused", text);
    }

    // --- the link ---

    fn send(&mut self, ty: u8, id: u16, payload: &[u8]) {
        self.platform.send(&proto::encode(ty, id, payload));
    }

    fn fail(&mut self, id: u16, f: Fail) {
        self.send(ty::A_ERROR, id, &proto::error_payload(&f));
    }

    /// The request that waits for the user, if any.
    fn pending(&self) -> Option<u16> {
        match &self.mode {
            Mode::Review(r, _) => Some(r.id),
            _ => self.setup.as_ref().map(|s| s.id),
        }
    }

    /// Handles a frame from the app.
    pub fn frame(&mut self, f: &proto::Frame) {
        if f.version != proto::VERSION {
            return self.fail(f.id, Fail::new(Code::BadVersion, "unknown frame version"));
        }
        let answer = match proto::parse_request(f.ty, &f.payload) {
            Err(e) => Err(e),
            Ok(Request::Status) => {
                let p = self.status_payload();
                self.send(ty::A_STATUS, f.id, &p);
                Ok(())
            }
            Ok(Request::Setup { app_random }) => self.request_setup(f.id, app_random),
            Ok(Request::Cancel) => {
                self.cancel();
                self.send(ty::A_DONE, f.id, &[]);
                Ok(())
            }
            #[cfg(feature = "test-hooks")]
            Ok(Request::TestButtons(events)) => {
                events.into_iter().for_each(|e| self.button(e));
                self.send_screen(f.id);
                Ok(())
            }
            #[cfg(feature = "test-hooks")]
            Ok(Request::TestScreen) => {
                self.send_screen(f.id);
                Ok(())
            }
            #[cfg(feature = "test-hooks")]
            Ok(Request::TestSign { slot, digest }) => {
                let hex = winterlock_core::hex::encode(&digest);
                let lines = (0..4)
                    .map(|i| hex[16 * i..16 * i + 16].to_string())
                    .collect();
                let page = |title: &str, lines| Page {
                    title: title.into(),
                    lines,
                };
                let pages = alloc::vec![
                    page("Test digest", lines),
                    page(
                        "Sign it?",
                        alloc::vec!["A test build's".into(), "request.".into()]
                    )
                ];
                let shown = self.review(
                    f.id,
                    Statement {
                        slot,
                        digest,
                        pages,
                    },
                );
                if shown.is_ok() {
                    self.test_sign = Some(f.id);
                }
                shown
            }
        };
        if let Err(e) = answer {
            self.fail(f.id, e);
        }
    }

    #[cfg(feature = "test-hooks")]
    fn send_screen(&mut self, id: u16) {
        let p = proto::screen_payload(&self.screen.text());
        self.send(ty::A_SCREEN, id, &p);
    }

    fn request_setup(&mut self, id: u16, app_random: [u8; 32]) -> Result<(), Fail> {
        if self.pending().is_some() {
            return Err(Fail::new(
                Code::Busy,
                "the board is busy with another request",
            ));
        }
        match self.store.phase() {
            Phase::Blank => {}
            Phase::Ready => {
                return Err(Fail::new(
                    Code::AlreadySetUp,
                    "the board is set up: erase it first",
                ));
            }
            p => return Err(phase_fail(p)),
        }
        self.setup = Some(Setup { id, app_random });
        self.go(Mode::SetupIntro);
        Ok(())
    }

    /// The app gives up: the request that waits is answered, and a warning before an erase is left.
    fn cancel(&mut self) {
        if let Some(id) = self.pending() {
            self.fail(id, Fail::new(Code::Cancelled, "cancelled by the app"));
            self.setup = None;
            self.rest();
        } else if matches!(self.mode, Mode::Other(_) | Mode::EraseConfirm) {
            self.rest();
        }
    }

    fn status_payload(&self) -> Vec<u8> {
        let state = match self.store.phase() {
            Phase::Blank => 0,
            Phase::Ready if self.session.is_none() => 1,
            Phase::Ready => 2,
            Phase::Damaged(_) => 3,
            Phase::Other(_) => 4,
            Phase::Failed => 5,
        };
        #[cfg(feature = "test-hooks")]
        let version = &format!("{} {}", proto::TEST_HOOKS_MARK, self.version);
        #[cfg(not(feature = "test-hooks"))]
        let version = self.version;
        let (used, size) = self.store.usage();
        // the keys of a log that can't be read aren't the board's to give
        let keys = if self.store.phase() == Phase::Ready {
            self.store.keys()
        } else {
            &[]
        };
        let mut w = Writer::new();
        w.u8(proto::LEVEL)
            .text(version)
            .u8(state)
            .u8(self.pending().is_some() as u8)
            .u32(used)
            .u32(size)
            .u8(keys.len() as u8);
        for k in keys {
            w.bytes(&k.public_key)
                .u32(k.budget.count as u32)
                .u32(k.budget.limit as u32);
        }
        w.0
    }
}

fn phase_fail(p: Phase) -> Fail {
    match p {
        Phase::Other(_) => Fail::new(
            Code::OtherData,
            "the board holds another firmware's data: erase it on the board first",
        ),
        Phase::Failed => store_fail(StoreError::Stopped),
        _ => store_fail(StoreError::Damaged),
    }
}

/// A review's page as the board shows it.
fn review_page(s: &Statement, page: usize) -> Screen {
    let last = page + 1 == s.pages.len();
    let left = if page == 0 { "< reject" } else { "< back" };
    let right = if last { "hold both: sign" } else { "next >" };
    let Page { title, lines } = &s.pages[page];
    let screen = Screen {
        body: Body::Lines(lines.clone()),
        ..Screen::lines(title, &[], left, right)
    };
    screen.with_corner(&format!("{}/{}", page + 1, s.pages.len()))
}

/// Whether the display shows all of a page: it fits, and the fonts have its characters.
fn readable(s: &Screen) -> bool {
    s.overflows().is_none()
        && s.text()
            .iter()
            .all(|l| l.bytes().all(|b| b == b' ' || b.is_ascii_graphic()))
}

/// Clears a PIN.
fn forget(pin: &mut [u8]) {
    pin.fill(0);
    core::hint::black_box(pin);
}
