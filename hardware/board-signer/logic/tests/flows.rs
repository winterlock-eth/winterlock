mod common;
use common::*;
use winterlock_board::{
    Board,
    input::Button::{Both, Left, Right},
    proto::{self, Code, Frame, ty},
    sim::SimFlash,
    store::Phase,
};

fn send(board: &mut TestBoard, ty: u8, payload: &[u8], version: u8) -> Frame {
    let count = board.platform.sent.len();
    board.frame(&Frame {
        version,
        ty,
        id: 0xfedc,
        payload: payload.to_vec(),
    });
    assert_eq!(board.platform.sent.len(), count + 1);
    let response = board.platform.sent.pop().unwrap();
    assert_eq!((response.id, response.version), (0xfedc, proto::VERSION));
    response
}

#[test]
fn blank_or_occupied_boot_and_status_never_reveal_partition_contents() {
    for offset in [None, Some(0), Some(1), Some(4096), Some(8191)] {
        let mut flash = SimFlash::new(2);
        if let Some(at) = offset {
            flash.mem[at] = 0x7f;
        }
        let bytes = flash.mem.clone();
        let mut board = boot(&mut flash);
        let occupied = offset.is_some();
        let phase = if occupied {
            Phase::Occupied
        } else {
            Phase::Blank
        };
        assert_eq!(board.phase(), phase);
        let event = board.platform.sent.pop().unwrap();
        assert_eq!((event.ty, event.id), (ty::EV_BOOTED, 0));
        let status = send(&mut board, ty::STATUS, &[], 1);
        assert_eq!(status.ty, ty::A_STATUS);
        let version = if cfg!(feature = "test-hooks") {
            "WINTERLOCK-TEST-HOOKS test"
        } else {
            "test"
        };
        let expected = [
            &[0, version.len() as u8][..],
            version.as_bytes(),
            &[occupied as u8],
        ]
        .concat();
        assert_eq!(status.payload, expected);
        assert_eq!(event.payload, expected);
        assert_eq!(flash.ops, 0);
        assert_eq!(flash.mem, bytes);
    }
}

#[test]
fn every_other_request_is_refused_even_on_replay() {
    let mut flash = SimFlash::new(2);
    flash.mem.fill(0x3c);
    let mut board = boot(&mut flash);
    for ty in 0..=u8::MAX {
        let hooks = cfg!(feature = "test-hooks") && matches!(ty, 0x70 | 0x71);
        if !matches!(ty, ty::STATUS | ty::CANCEL) && !hooks {
            for payload in [&[][..], &[1], &[1; 33], &[1; 33]] {
                let error = send(&mut board, ty, payload, 1);
                assert_eq!(
                    (error.ty, error.payload[0]),
                    (ty::A_ERROR, Code::UnknownType as u8)
                );
            }
        }
        let bad = send(&mut board, ty, &[], 2);
        assert_eq!(
            (bad.ty, bad.payload[0]),
            (ty::A_ERROR, Code::BadVersion as u8)
        );
    }
    for ty in [ty::STATUS, ty::CANCEL] {
        let error = send(&mut board, ty, &[0], 1);
        assert_eq!(
            (error.ty, error.payload[0]),
            (ty::A_ERROR, Code::BadPayload as u8)
        );
    }
    assert_eq!(board.phase(), Phase::Occupied);
    assert!(!board.unlocked());
    assert_eq!(flash.ops, 0);
    assert!(flash.mem.iter().all(|&b| b == 0x3c));
}

#[test]
fn only_a_local_double_confirmation_after_review_can_erase() {
    let mut flash = SimFlash::new(3);
    flash.mem[9000] = 0x55;
    let mut board = boot(&mut flash);
    for button in [
        Both, Both, Right, Left, Right, Both, Left, Both, Right, Both,
    ] {
        board.button(button);
    }
    assert_eq!(board.screen().title, "Last warning");
    let cancel = send(&mut board, ty::CANCEL, &[], 1);
    assert_eq!(cancel.ty, ty::A_DONE);
    assert!(cancel.payload.is_empty());
    board.button(Both);
    assert_eq!(board.phase(), Phase::Occupied);
    assert_eq!(flash.ops, 0);
    let mut board = boot(&mut flash);
    confirm_erase(&mut board);
    assert_eq!(board.phase(), Phase::Blank);
    confirm_erase(&mut board);
    assert_eq!(flash.ops, 2, "first and last sectors exactly once");
    assert!(flash.mem.iter().all(|b| *b == 0xff));
}

#[test]
fn unreadable_or_incomplete_partition_fails_without_writes() {
    for mut flash in [SimFlash::new(0), SimFlash::new(1), SimFlash::new(2)] {
        match flash.mem.len() {
            4096 => flash.off = true,
            8192 => flash.mem.push(0x55),
            _ => {}
        }
        assert!(Board::new(&mut flash, Host::default(), "test").is_err());
        assert_eq!(flash.ops, 0);
    }
}

#[cfg(feature = "test-hooks")]
#[test]
fn preview_buttons_neither_arm_nor_confirm_a_wipe() {
    let mut flash = SimFlash::new(1);
    flash.mem.fill(0);
    let mut board = boot(&mut flash);
    let preview = send(&mut board, ty::TEST_BUTTONS, &[2, 3], 1);
    assert_eq!(preview.ty, ty::A_SCREEN);
    assert!(String::from_utf8_lossy(&preview.payload).contains("Last warning"));
    assert_eq!(board.screen().title, "Diagnostics");
    board.button(Right);
    board.button(Both);
    for input in [&[3][..], &[2, 3, 3], &[3, 3, 3]] {
        assert_eq!(
            send(&mut board, ty::TEST_BUTTONS, input, 1).ty,
            ty::A_SCREEN
        );
    }
    assert_eq!(send(&mut board, ty::TEST_BUTTONS, &[4], 1).ty, ty::A_ERROR);
    assert_eq!(board.screen().title, "Last warning");
    assert_eq!(flash.ops, 0);
}
