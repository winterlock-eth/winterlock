//! The board: button events and link frames in, screens and answers out. One request is worked on
//! at a time; it is answered when its flow ends.
//!
//! - **Setup** on a blank board: a PIN of 4 to 8 digits, twice. The board shows no words and has no
//!   recovery: a lost board is replaced by a new key that the wallet's manager allows.
//! - **Unlock:** the PIN at every start, each try counted in flash before it is checked; three
//!   wrong in a row erase the keys.
//! - **Requests:** a payment key made here (kind 09), payments and messages signed with it (kinds 10
//!   and 11). See [`requests`].
//! - **Erase** from the menu, of a damaged log, and of another firmware's data.
//!
//! The PIN keeps others from using the board through its buttons and its link. The flash isn't
//! encrypted: whoever reads the chip reads the keys.

pub mod requests;

use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use embedded_storage::nor_flash::NorFlash;
use winterlock_core::leansphincs160::{Key, check_code};
use winterlock_core::leansphincs160_budget::{Signed, Step};
use winterlock_core::stateless::budget::{self, Decision, Digest};

use crate::entry::PinPad;
use crate::input::{Button, Buttons, Timing};
use crate::keys::{self, ROUNDS};
use crate::platform::{Platform, Secret};
use crate::proto::{self, Code, Fail, Request, Writer, ty};
use crate::review::network;
use crate::store::{KEY_LIMIT, MAX_KEYS, NewKey, Opened, Other, Phase, Store, StoreError};
use crate::ui::{self, Body, Screen, address_lines, wrap};

use self::requests::{Approved, Job, page_screen};

/// Wrong PINs in a row that erase the board.
pub const PIN_TRIES: u8 = 3;
const KEY_TIME: &str = "about 30 s";
const SIGN_TIME: &str = "about 5 s";

/// Why the board was erased.
#[derive(Clone, Copy)]
enum Why {
    /// The last wrong PIN.
    Pins,
    /// At the start: see [`Opened::Wiped`].
    Start,
    Asked,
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
    /// Two pages for each key: its check code, and what it is for.
    Keys(usize),
    EraseConfirm,
    SetupIntro,
    PinIntro,
    PinNew(PinPad),
    PinAgain(PinPad, Vec<u8>),
    PinMismatch,
    /// The new key's check code, then what to do with it.
    NewKey(u8, u8),
    Review(Box<Job>, usize),
    /// The computer gave up a request that was shown. A hold of both buttons leaves this screen, so
    /// a press that was meant for the review can't.
    Cancelled,
    Result {
        title: &'static str,
        lines: Vec<String>,
    },
}

const CODE: &str = "Key check code";
/// Beside a check code: nobody should write these words down, or type them anywhere.
const NOT_WORDS: &str = "Not recovery words";
const ERASE: &str = "Erase this board";
const MENU: [&str; 3] = [CODE, ERASE, "Back"];

/// The board.
pub struct Board<F: NorFlash, P: Platform> {
    store: Store<F>,
    pub platform: P,
    mode: Mode,
    /// The request whose setup is under way.
    setup: Option<u16>,
    /// The PIN was right, and the board wasn't erased since.
    unlocked: bool,
    /// The key that signed last, open until another one signs.
    open: Option<(u8, Key)>,
    screen: Screen,
    /// Screens drawn so far.
    drawn: u32,
    buttons: Buttons,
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
            unlocked: false,
            open: None,
            screen,
            drawn: 0,
            buttons: Buttons::new(Timing::default()),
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
        self.unlocked
    }

    /// Whether a signer request can start now: only on the home screen. So it never takes the place
    /// of something that the user is reading or answering, and what the board says stays until the
    /// user leaves it.
    fn usable(&self) -> Result<(), Fail> {
        if self.pending().is_some() {
            return Err(Fail::new(
                Code::Busy,
                "the board is busy with another request",
            ));
        }
        match self.store.phase() {
            Phase::Ready if self.unlocked && matches!(self.mode, Mode::Home) => Ok(()),
            Phase::Ready if self.unlocked => Err(Fail::new(
                Code::Busy,
                "the board shows something: finish that on the board first",
            )),
            Phase::Ready => Err(Fail::new(Code::Locked, "enter the PIN on the board first")),
            Phase::Blank => Err(Fail::new(Code::NotSetUp, "the board isn't set up")),
            p => Err(phase_fail(p)),
        }
    }

    // --- screens ---

    fn go(&mut self, mode: Mode) {
        self.mode = mode;
        self.drawn = self.drawn.wrapping_add(1);
        self.screen = self.build_screen();
        show(&mut self.platform, &self.screen);
    }

    fn progress(&mut self, title: &str, text: &str, note: &str) {
        self.screen = progress(title, text, 0, 1, note);
        show(&mut self.platform, &self.screen);
    }

    /// A PIN pad whose digits start at random.
    fn pad(&mut self) -> PinPad {
        PinPad::new(self.digit())
    }

    /// A digit from the board's generator, each as likely as the others.
    fn digit(&mut self) -> u8 {
        let mut b = [0u8];
        loop {
            self.platform.random(&mut b);
            if b[0] < 250 {
                return b[0] % 10;
            }
        }
    }

    /// Back to where the board rests: home if unlocked, else the PIN or what the storage says.
    fn rest(&mut self) {
        let mode = match self.store.phase() {
            Phase::Blank => Mode::Blank,
            Phase::Ready if self.unlocked => Mode::Home,
            Phase::Ready => Mode::Locked(self.pad()),
            Phase::Damaged(why) => Mode::Damaged(why),
            Phase::Other(_) => Mode::Other(0),
            Phase::Failed => Mode::Failed,
        };
        self.go(mode);
    }

    fn result(&mut self, title: &'static str, text: &str) {
        self.go(Mode::Result {
            title,
            lines: wrap(text, ui::COLS),
        });
    }

    /// A key's check code (`page` 0), or what the key is for.
    fn key_screen(&self, slot: usize, page: usize) -> Screen {
        let key = &self.store.keys()[slot];
        let (title, lines) = if page == 0 {
            let words = check_code(&key.material());
            (CODE, words.chunks(2).map(|two| two.join(" ")).collect())
        } else {
            let mut lines = address_lines(&key.binding.safe).to_vec();
            lines.push(
                network(key.binding.chain)
                    .unwrap_or("Unknown network")
                    .into(),
            );
            ("Key for Safe", lines)
        };
        let corner = format!("{}/{}", slot + 1, self.store.keys().len());
        Screen {
            body: Body::Lines(lines),
            ..Screen::lines(title, &[], "", "")
        }
        .with_corner(&corner)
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
                if keys.is_empty() {
                    let lines = [
                        "Payment signer.",
                        "No key yet. Ask for",
                        "one in the wallet.",
                    ];
                    return s("Winterlock", &lines, "", "menu >");
                }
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
            Mode::Keys(_) if self.store.keys().is_empty() => {
                s(CODE, &["No key yet."], "< back", "")
            }
            Mode::Keys(i) => {
                let last = i + 1 == 2 * self.store.keys().len();
                Screen {
                    left: if i % 2 == 0 { NOT_WORDS } else { "< back" }.into(),
                    right: if last { "" } else { "next >" }.into(),
                    ..self.key_screen(i / 2, i % 2)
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
                    "Choose a PIN now. The",
                    "wallet asks for a key",
                    "later. There are no",
                    "words to write down.",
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
            Mode::NewKey(slot, 0) => Screen {
                left: NOT_WORDS.into(),
                right: "next >".into(),
                ..self.key_screen(*slot as usize, 0)
            },
            Mode::NewKey(..) => s(
                "Same words?",
                &[
                    "The device with the",
                    "wallet's words shows",
                    "them too. If they",
                    "differ, stop there.",
                ],
                "< words",
                "next >",
            ),
            Mode::Review(job, page) => page_screen(&job.pages, *page),
            Mode::Cancelled => s(
                "Cancelled",
                &["Cancelled by the", "computer. Nothing was", "signed."],
                "",
                "hold both: ok",
            ),
            Mode::Result { title, lines } => Screen {
                body: Body::Lines(lines.clone()),
                ..s(title, &[], "", "next >")
            },
        }
    }

    // --- buttons ---

    /// One sample of the two buttons' levels (true: pressed), every few milliseconds. A press that
    /// was under way when the link changed the screen counts for nothing.
    pub fn sample(&mut self, now_ms: u64, left: bool, right: bool) {
        if let Some(b) = self.buttons.sample(now_ms, left, right) {
            self.button(b);
        }
    }

    /// A button event: from [`Board::sample`], or from a board without buttons of its own.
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
            (Mode::Locked(mut pad), Both) => match pad.take(self.digit()) {
                None => Mode::Locked(pad),
                Some(pin) => return self.check_pin(pin),
            },
            (Mode::WrongPin(_), Right | Both) => Mode::Locked(self.pad()),
            // home and the menu
            (Mode::Home, Right) => Mode::Menu(0),
            (Mode::Home, Left) => Mode::Menu(MENU.len() - 1),
            (Mode::Menu(c), Left) => Mode::Menu((c + MENU.len() - 1) % MENU.len()),
            (Mode::Menu(c), Right) => Mode::Menu((c + 1) % MENU.len()),
            (Mode::Menu(c), Both) => match MENU[c] {
                CODE => Mode::Keys(0),
                ERASE => Mode::EraseConfirm,
                _ => Mode::Home,
            },
            (Mode::Keys(0), Left) => Mode::Menu(0),
            (Mode::Keys(i), Left) => Mode::Keys(i - 1),
            (Mode::Keys(i), Right) if i + 1 < 2 * self.store.keys().len() => Mode::Keys(i + 1),
            (Mode::EraseConfirm, Left) => return self.rest(),
            (Mode::EraseConfirm, Both) => return self.erase(Why::Asked),
            // setup
            (Mode::SetupIntro, Left) => {
                if let Some(id) = self.setup.take() {
                    self.fail(
                        id,
                        Fail::new(Code::Rejected, "setup cancelled on the board"),
                    );
                }
                return self.rest();
            }
            (Mode::SetupIntro, Right) => Mode::PinIntro,
            (Mode::PinIntro | Mode::PinMismatch, Right | Both) => Mode::PinNew(self.pad()),
            (Mode::PinNew(mut pad), Left | Right) => {
                pad.step(if b == Left { -1 } else { 1 });
                Mode::PinNew(pad)
            }
            (Mode::PinNew(mut pad), Both) => match pad.take(self.digit()) {
                None => Mode::PinNew(pad),
                Some(pin) => Mode::PinAgain(self.pad(), pin),
            },
            (Mode::PinAgain(mut pad, first), Left | Right) => {
                pad.step(if b == Left { -1 } else { 1 });
                Mode::PinAgain(pad, first)
            }
            (Mode::PinAgain(mut pad, mut first), Both) => match pad.take(self.digit()) {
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
            (Mode::NewKey(slot, 0), Right | Both) => Mode::NewKey(slot, 1),
            (Mode::NewKey(slot, 1), Left) => Mode::NewKey(slot, 0),
            (Mode::NewKey(..), Right | Both) => Mode::Home,
            // a review
            (Mode::Review(job, 0), Left) => {
                self.fail(job.id, Fail::new(Code::Rejected, "rejected on the board"));
                return self.result("Rejected", "Nothing was signed.");
            }
            (Mode::Review(job, page), Left) => Mode::Review(job, page - 1),
            (Mode::Review(job, page), Both) if page + 1 == job.pages.len() => {
                return self.approved(Approved(*job));
            }
            // the first of two approvals takes a hold of its own, any other page a press
            (Mode::Review(job, page), b)
                if page + 1 < job.pages.len() && job.pages[page].gate == (b == Both) =>
            {
                Mode::Review(job, page + 1)
            }
            (Mode::Cancelled, Both) => return self.rest(),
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
        self.unlocked = true;
        self.go(Mode::Home);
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
        self.unlocked = false;
        self.open = None;
        self.setup = None;
        self.progress("Erasing", "Erasing the storage", "keep the power on");
        match self.store.wipe() {
            Ok(()) => self.go(Mode::Erased(why)),
            Err(_) => self.rest(),
        }
    }

    fn finish_setup(&mut self, mut pin: Vec<u8>) {
        let id = self.setup.take().expect("a setup");
        let mut salt = [0u8; 32];
        self.platform.random(&mut salt);
        let check = keys::pin_check(&salt, &pin);
        forget(&mut pin);
        if let Err(e) = self.store.setup(&salt, &check) {
            self.fail(id, store_fail(e));
            return self.result(
                "Storage error",
                "The storage failed. The board isn't set up. Restart it.",
            );
        }
        self.unlocked = true;
        self.send(ty::A_DONE, id, &[]);
        self.go(Mode::Home);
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
            Mode::Review(job, _) => Some(job.id),
            _ => self.setup,
        }
    }

    /// Handles a frame from the app. If it changes the screen, the press that is under way was for
    /// the old one, and it counts for nothing.
    pub fn frame(&mut self, f: &proto::Frame) {
        let drawn = self.drawn;
        self.handle(f);
        if self.drawn != drawn {
            self.buttons.forget();
        }
    }

    fn handle(&mut self, f: &proto::Frame) {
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
            Ok(Request::Setup) => self.request_setup(f.id),
            Ok(Request::Sign {
                request,
                app_random,
            }) => self.request(f.id, &request, app_random),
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

    fn request_setup(&mut self, id: u16) -> Result<(), Fail> {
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
        self.setup = Some(id);
        self.go(Mode::SetupIntro);
        Ok(())
    }

    /// The app gives up: the request that waits is answered, and a warning before an erase is left.
    /// A review that was on the screen isn't replaced by the next one: the board says that it was
    /// cancelled, and it stays busy until the user has left that screen.
    fn cancel(&mut self) {
        if let Some(id) = self.pending() {
            self.fail(id, Fail::new(Code::Cancelled, "cancelled by the app"));
            match self.setup.take() {
                Some(_) => self.rest(),
                None => self.go(Mode::Cancelled),
            }
        } else if matches!(self.mode, Mode::Other(_) | Mode::EraseConfirm) {
            self.rest();
        }
    }

    fn status_payload(&self) -> Vec<u8> {
        let state = match self.store.phase() {
            Phase::Blank => 0,
            Phase::Ready if !self.unlocked => 1,
            Phase::Ready => 2,
            Phase::Damaged(_) => 3,
            Phase::Other(_) => 4,
            Phase::Failed => 5,
        };
        #[cfg(feature = "test-hooks")]
        let version = &format!("{} {}", proto::TEST_HOOKS_MARK, self.version);
        #[cfg(not(feature = "test-hooks"))]
        let version = self.version;
        // whether a request would be told to wait
        let busy = self.pending().is_some() || self.unlocked && !matches!(self.mode, Mode::Home);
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
            .u8(busy as u8)
            .u32(used)
            .u32(size)
            .u8(MAX_KEYS as u8)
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

/// Clears a PIN.
fn forget(pin: &mut [u8]) {
    pin.fill(0);
    core::hint::black_box(pin);
}
