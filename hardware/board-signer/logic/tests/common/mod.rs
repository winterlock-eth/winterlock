//! Diagnostics should neither need randomness nor invoke cryptographic jobs.
use winterlock_board::{
    Board, Platform,
    input::Button::{Both, Right},
    proto::{Deframer, Frame},
    sim::SimFlash,
    ui::{Frame as Pixels, Screen},
};

#[derive(Default)]
pub struct Host {
    pub sent: Vec<Frame>,
}

impl Platform for Host {
    fn random(&mut self, _: &mut [u8]) {
        panic!("unexpected randomness")
    }
    fn both(&mut self, _: &mut (dyn FnMut() + Send), _: &mut (dyn FnMut() + Send)) {
        panic!("unexpected dual-core work")
    }
    fn show(&mut self, screen: &Screen, pixels: &Pixels) {
        assert_eq!(screen.overflows(), None);
        assert!(pixels.bits.iter().any(|b| *b != 0));
    }
    fn send(&mut self, bytes: &[u8]) {
        let mut d = Deframer::new();
        d.push(bytes);
        self.sent.push(d.next_frame().unwrap());
        assert_eq!((d.skipped, d.held()), (0, 0));
    }
}

pub type TestBoard<'a> = Board<&'a mut SimFlash, Host>;

pub fn boot(flash: &mut SimFlash) -> TestBoard<'_> {
    let board = Board::new(flash, Host::default(), "test").unwrap();
    assert!(!board.unlocked());
    board
}

pub fn confirm_erase(board: &mut TestBoard) {
    for button in [Right, Both, Both] {
        board.button(button);
    }
}
