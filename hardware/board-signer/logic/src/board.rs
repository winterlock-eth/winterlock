//! Diagnostic screens and strictly read-only wire protocol. Only local button
//! events can erase an occupied partition. No credential records are decoded.
use crate::{
    Platform,
    input::Button,
    proto::{self, Code, Fail, Frame, Request, Writer, ty},
    store::{Phase, Store, log::LogError},
    ui::Screen,
};
use alloc::vec::Vec;
use embedded_storage::nor_flash::NorFlash;

#[derive(Clone, Copy)]
enum Page {
    Home,
    Warning,
    Confirm,
}

impl Page {
    fn screen(self, phase: Phase) -> Screen {
        match (phase, self) {
            (Phase::Blank, _) => Screen::lines(
                "Diagnostics",
                &["Signing disabled", "Storage empty"],
                "",
                "",
            ),
            (Phase::Failed, _) => Screen::lines(
                "Erase failed",
                &[
                    "Data may remain.",
                    "Restart to inspect.",
                    "Signing disabled",
                ],
                "",
                "",
            ),
            (Phase::Occupied, Self::Home) => Screen::lines(
                "Diagnostics",
                &["Signing disabled", "Stored data present"],
                "",
                "Erase options",
            ),
            (Phase::Occupied, Self::Warning) => Screen::lines(
                "Erase stored data?",
                &["This can destroy", "your only key.", "Hold both to review."],
                "Back",
                "",
            ),
            (Phase::Occupied, Self::Confirm) => Screen::lines(
                "Last warning",
                &[
                    "Cannot be undone.",
                    "Hold both again to",
                    "erase ALL board data.",
                ],
                "Cancel",
                "",
            ),
        }
    }

    fn next(self, phase: Phase, button: Button) -> Self {
        match (phase, self, button) {
            (Phase::Occupied, Self::Home, Button::Right) => Self::Warning,
            (Phase::Occupied, Self::Warning, Button::Both) => Self::Confirm,
            _ => Self::Home,
        }
    }
}

pub struct Board<F: NorFlash, P: Platform> {
    store: Store<F>,
    pub platform: P,
    page: Page,
    screen: Screen,
    version: &'static str,
}

impl<F: NorFlash, P: Platform> Board<F, P> {
    pub fn new(flash: F, mut platform: P, version: &'static str) -> Result<Self, LogError> {
        let store = Store::open(flash)?;
        let page = Page::Home;
        let screen = page.screen(store.phase);
        platform.show(&screen, &screen.render());
        let mut board = Self {
            store,
            platform,
            page,
            screen,
            version,
        };
        let status = board.status_payload();
        board
            .platform
            .send(&proto::encode(ty::EV_BOOTED, 0, &status));
        Ok(board)
    }

    pub fn screen(&self) -> &Screen {
        &self.screen
    }
    pub fn phase(&self) -> Phase {
        self.store.phase
    }
    pub fn unlocked(&self) -> bool {
        false
    }

    fn draw(&mut self, page: Page) {
        self.page = page;
        self.screen = page.screen(self.phase());
        self.platform.show(&self.screen, &self.screen.render());
    }

    /// Local input only. Each Both requires a separate hold and release.
    pub fn button(&mut self, button: Button) {
        if matches!((self.page, button), (Page::Confirm, Button::Both)) {
            self.store.wipe();
        }
        self.draw(self.page.next(self.phase(), button));
    }

    fn status_payload(&self) -> Vec<u8> {
        let mut w = Writer::new();
        #[cfg(feature = "test-hooks")]
        let version = &alloc::format!("{} {}", proto::TEST_HOOKS_MARK, self.version);
        #[cfg(not(feature = "test-hooks"))]
        let version = self.version;
        w.u8(proto::LEVEL).text(version).u8(self.phase() as u8);
        w.0
    }

    pub fn frame(&mut self, f: &Frame) {
        let request = if f.version == proto::VERSION {
            proto::parse_request(f.ty, &f.payload)
        } else {
            Err(Fail::new(Code::BadVersion, "unknown frame version"))
        };
        let (ty, payload) = match request {
            Err(error) => (ty::A_ERROR, proto::error_payload(&error)),
            Ok(Request::Status) => (ty::A_STATUS, self.status_payload()),
            Ok(Request::Cancel) => {
                self.draw(Page::Home);
                (ty::A_DONE, Vec::new())
            }
            #[cfg(feature = "test-hooks")]
            Ok(Request::TestScreen) => (ty::A_SCREEN, proto::screen_payload(&self.screen.text())),
            #[cfg(feature = "test-hooks")]
            Ok(Request::TestButtons(buttons)) => {
                // A preview cannot arm or confirm an erase, even across frames.
                let page = buttons
                    .into_iter()
                    .fold(self.page, |p, b| p.next(self.phase(), b));
                (
                    ty::A_SCREEN,
                    proto::screen_payload(&page.screen(self.phase()).text()),
                )
            }
        };
        self.platform.send(&proto::encode(ty, f.id, &payload));
    }
}
