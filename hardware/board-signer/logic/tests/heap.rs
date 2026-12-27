//! The most heap that the board's logic uses at once. The chip has 180,224 bytes in two parts, for
//! this and the firmware. Counted here with 64-bit pointers, so a little more than on the chip.
mod common;

use common::*;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use winterlock_board::input::Button::{Both, Right};
use winterlock_board::proto::{self, Deframer, ty};
use winterlock_board::ui::{Frame as Pixels, Screen};
use winterlock_board::{Board, Platform};

struct Count;
static NOW: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

// SAFETY: the system's allocator, with a count beside it.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        PEAK.fetch_max(NOW.fetch_add(l.size(), Relaxed) + l.size(), Relaxed);
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        NOW.fetch_sub(l.size(), Relaxed);
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

/// Keeps nothing of what the board shows or sends but the number of replies.
struct Quiet(usize);

impl Platform for Quiet {
    fn random(&mut self, out: &mut [u8]) {
        out.fill(2);
    }
    fn show(&mut self, _: &Screen, _: &Pixels) {}
    fn send(&mut self, bytes: &[u8]) {
        self.0 += (bytes[5] == ty::A_REPLY) as usize;
    }
    fn both(&mut self, here: &mut (dyn FnMut() + Send), there: &mut (dyn FnMut() + Send)) {
        here();
        there();
    }
}

/// One test in this file: another one's memory would be counted too.
#[test]
fn the_most_heap_at_once() {
    let (flash, stamp) = ready_flash();
    let vote = Enrol::default().vote(stamp);
    let call = |n: usize| {
        vote.tx(&Tx {
            data: vec![0xEE; n],
            ..Default::default()
        })
    };
    let mut most = 0;
    for (name, raw) in [
        ("the longest call", call(proto::MAX_PAYLOAD - call(0).len())),
        ("2,000 line ends", vote.message(&[b'\n'; 2000])),
        (
            "1,000 lines of a letter",
            vote.message("a\n".repeat(1000).as_bytes()),
        ),
        ("2,000 control characters", vote.message(&[1; 2000])),
        ("2,000 spaces", vote.message(&[b' '; 2000])),
        ("2,000 bytes that are no text", vote.message(&[0xFF; 2000])),
        ("a new key", Enrol::shared().bytes()),
    ] {
        let first = proto::encode(ty::SIGN, 8, &vote.pay(1));
        let new_key = raw[4] == 9;
        let payload = if new_key {
            [&[1; 32][..], &raw].concat()
        } else {
            raw
        };
        let frame = proto::encode(if new_key { ty::ENROL } else { ty::SIGN }, 9, &payload);
        // the start of a further frame waits in the reader while the user reads
        let waiting = &proto::encode(ty::SIGN, 10, &vec![0; proto::MAX_PAYLOAD])[..16_399];
        let sent = [&first[..], &frame].map(|bytes| [bytes, waiting].concat());
        let shared = Shared::from(flash.reboot());
        let base = NOW.load(Relaxed);
        let mut b = Board::new(shared, Quiet(0), "test").ok().unwrap();
        let mut link = Deframer::new();
        let text = |b: &Board<Shared, Quiet>| b.screen().text().concat();
        for item in ["[2]", "[0]", "[2]", "[6]", "[OK]"] {
            while !text(&b).contains(item) {
                b.button(Right);
            }
            b.button(Both);
        }
        for (bytes, n) in sent.iter().zip(1..) {
            PEAK.store(0, Relaxed);
            for part in bytes.chunks(256) {
                link.push(part);
                while let Some(f) = link.next_frame() {
                    b.frame(&f);
                }
            }
            while b.screen().right != "hold both: approve" {
                b.button(if b.screen().right == "hold both: go on" {
                    Both
                } else {
                    Right
                });
            }
            b.button(Both);
            while b.screen().title != "Winterlock" {
                b.button(Right);
            }
            assert_eq!(b.platform.0, n, "{name}");
            link = Deframer::new();
        }
        let peak = PEAK.load(Relaxed) - base;
        println!("{name}: {peak} bytes");
        most = most.max(peak);
    }
    assert!(most < 130_000, "{most} bytes");
}
