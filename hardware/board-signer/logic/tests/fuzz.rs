//! Random frames, changed requests and button events: no panic, no signature without a hold on a
//! review's last page, and never more than one record for a signature. `ROUNDS` and `SEED` in the
//! environment make longer or other runs.
mod common;

use common::*;
use winterlock_board::input::Button::{Both, Left, Right};
use winterlock_board::proto::{self, Deframer, ty};
use winterlock_board::store::Phase;

fn env(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) % n
    }
}

fn replies(b: &TestBoard) -> usize {
    b.platform
        .sent
        .iter()
        .filter(|f| f.ty == ty::A_REPLY)
        .count()
}

fn records(b: &TestBoard) -> u64 {
    b.store().keys().iter().map(|k| k.budget.count).sum()
}

#[test]
fn nothing_is_signed_without_an_approval() {
    let mut rnd = Random(env("SEED", 0x1357_9BDF));
    let (flash, stamp) = ready_flash();
    let vote = Enrol::default().vote(stamp);
    let requests = [
        vote.pay(1),
        vote.pay(2),
        vote.message("hello \u{fc} there\nagain".as_bytes()),
        vote.message(&[0xFF; 40]),
        vote.tx(&Tx {
            data: vec![1; 40],
            ..Default::default()
        }),
        vote.tx(&Tx {
            gas: [60_000, 150_000, 1],
            receiver: [0x22; 20],
            ..Default::default()
        }),
        Vote {
            site: "example.org".into(),
            ..vote.clone()
        }
        .pay(3),
        Enrol::default().bytes(),
        Enrol {
            deadline: 5,
            ..Default::default()
        }
        .bytes(),
    ];
    let mut b = boot(Shared::from(flash.reboot()));
    let (mut reviews, mut signed) = (0, 0);
    for round in 0..env("ROUNDS", 15_000) {
        // now and then a restart, on a fresh flash before this one is full, or once wrong PINs have
        // erased it
        if b.store().usage().0 > 45_000 || b.store().phase() != Phase::Ready {
            b = boot(Shared::from(flash.reboot()));
        } else if rnd.below(5_000) == 0 {
            b = restart(&b);
        }
        if title(&b) == "Enter PIN" && rnd.below(3) == 0 {
            b = restart(&b);
            enter_pin(&mut b, PIN);
        }
        // often enough back to the home screen, where requests are taken
        if rnd.below(3) == 0 {
            match b.screen().title.as_str() {
                "Cancelled" => b.button(Both),
                "Signed" | "Rejected" | "Same words?" | "Refused" => b.button(Right),
                "Erase board?" | "Key for Safe" | "Key check code" => b.button(Left),
                _ => {}
            }
        }
        let last = b.screen().right == "hold both: approve";
        let before = (replies(&b), records(&b));
        let mut held = false;
        match rnd.below(12) {
            0..=3 => {
                let mut raw = requests[rnd.below(requests.len() as u64) as usize].clone();
                match rnd.below(4) {
                    0 => {
                        for _ in 0..=rnd.below(3) {
                            let i = rnd.below(raw.len() as u64) as usize;
                            raw[i] = rnd.below(256) as u8;
                        }
                    }
                    1 => raw.truncate(rnd.below(raw.len() as u64 + 1) as usize),
                    2 => {
                        let i = 45 + rnd.below(raw.len() as u64 - 45) as usize;
                        raw[i] ^= 1 << rnd.below(8);
                    }
                    _ => {}
                }
                let id = rnd.below(65_536) as u16;
                if rnd.below(20) == 0 {
                    let kind = rnd.below(256) as u8;
                    // a test build's button events are presses, and not what is tried here
                    request(&mut b, if kind == 0x70 { 0x55 } else { kind }, id, &raw);
                } else {
                    ask(&mut b, id, &raw);
                }
                reviews += (b.screen().left == "< reject") as u32;
            }
            4 if rnd.below(4) == 0 => request(&mut b, ty::CANCEL, 1, &[]),
            4 | 5 => request(&mut b, ty::STATUS, 1, &[]),
            6..=8 => b.button(Right),
            9 => b.button(if rnd.below(4) == 0 { Left } else { Right }),
            // an erase would end what is interesting here
            _ if b.screen().right.contains("erase") => b.button(Left),
            _ => {
                held = true;
                b.button(Both);
            }
        }
        let new = replies(&b) - before.0;
        assert!(
            new == 0 || new == 1 && last && held,
            "round {round}: a reply without an approval"
        );
        assert!(
            records(&b) <= before.1 + new as u64,
            "round {round}: a record without a reply"
        );
        signed += new;
        if b.platform.sent.len() > 200 {
            b.platform.sent.clear();
            b.platform.shown.clear();
        }
    }
    println!("{reviews} reviews, {signed} signatures");
    assert!(
        reviews > 200 && signed > 40,
        "{reviews} reviews, {signed} signatures"
    );
}

/// Random bytes, whole frames and cut ones into the reader: no panic, and it holds no more than one
/// frame.
#[test]
fn the_reader_holds_one_frame_at_most() {
    let mut rnd = Random(env("SEED", 0xDEAD_BEEF));
    let mut d = Deframer::new();
    let (mut most, mut frames) = (0, 0);
    for _ in 0..env("ROUNDS", 30_000) {
        let mut bytes = match rnd.below(4) {
            0 => proto::encode(
                rnd.below(256) as u8,
                7,
                &vec![rnd.below(256) as u8; rnd.below(600) as usize],
            ),
            1 => {
                // a whole header that names any length
                let mut f = proto::encode(1, 7, &[]);
                f[8..10].copy_from_slice(&(rnd.below(65_536) as u16).to_be_bytes());
                let crc = winterlock_board::crc::crc16(&f[4..10]).to_be_bytes();
                f[10..12].copy_from_slice(&crc);
                f
            }
            _ => (0..rnd.below(256)).map(|_| rnd.below(256) as u8).collect(),
        };
        if rnd.below(3) == 0 {
            bytes.truncate(rnd.below(bytes.len() as u64 + 1) as usize);
        }
        for part in bytes.chunks(256) {
            d.push(part);
            while d.next_frame().is_some() {
                frames += 1;
            }
            most = most.max(d.held());
        }
        if rnd.below(50) == 0 {
            d.stalled();
        }
    }
    assert!(
        frames > 100 && most < proto::MAX_PAYLOAD + proto::OVERHEAD,
        "{frames} frames, {most} bytes"
    );
}
