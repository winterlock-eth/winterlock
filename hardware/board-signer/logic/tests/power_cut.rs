mod common;
use common::*;
use winterlock_board::{input::Button::Both, sim::SimFlash, store::Phase};

#[test]
fn interrupted_wipe_never_resumes_on_its_own_or_hides_residual_data() {
    for sector in 0..4 {
        for pattern in 1..=16 {
            let mut flash = SimFlash::new(4);
            flash.mem.fill(0);
            flash.cut_after(sector, pattern);
            let mut board = boot(&mut flash);
            confirm_erase(&mut board);
            assert_eq!(board.phase(), Phase::Failed);
            assert!(flash.off);
            let mut restart = flash.reboot();
            let mut board = boot(&mut restart);
            assert_eq!(board.phase(), Phase::Occupied);
            board.button(Both);
            assert_eq!(restart.ops, 0);
            assert_eq!(restart.mem, flash.mem);
            let mut board = boot(&mut restart);
            confirm_erase(&mut board);
            assert_eq!(board.phase(), Phase::Blank);
            assert!(restart.mem.iter().all(|&b| b == 0xff));
        }
    }
}

#[test]
fn silent_erase_failure_blocks_another_attempt_until_reboot() {
    let mut flash = SimFlash::new(2);
    flash.mem.fill(0);
    flash.corrupt_at = Some(1);
    let mut board = boot(&mut flash);
    confirm_erase(&mut board);
    assert_eq!(board.phase(), Phase::Failed);
    confirm_erase(&mut board);
    assert_eq!(board.phase(), Phase::Failed);
    assert_eq!(flash.ops, 2);
    assert_eq!(boot(&mut flash).phase(), Phase::Occupied);
}
