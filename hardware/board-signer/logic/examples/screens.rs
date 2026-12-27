//! Renders every screen of every flow to PNG, for reviewing the board's UI before anything is
//! soldered: one file per screen (3x, white on black like the OLED) and a contact sheet of all of
//! them with their names.
//!
//!     cargo run --release --example screens -- [OUT_DIR]     (default: ../screens/all)

use std::path::{Path, PathBuf};

use embedded_graphics::mono_font::{MonoTextStyle, ascii::FONT_6X10};
use embedded_graphics::pixelcolor::BinaryColor;
use embedded_graphics::prelude::*;
use embedded_graphics::text::{Baseline, Text};
use winterlock_board::input::Button::{self, Both, Left, Right};
use winterlock_board::proto::ty;
use winterlock_board::sim::{SimFlash, WriteFault};
use winterlock_board::store::log::Log;
use winterlock_board::store::rec;
use winterlock_board::ui::{Frame, HEIGHT, Screen, WIDTH};
use winterlock_request::tokens::TOKENS;

#[path = "../tests/common/mod.rs"]
mod common;

use common::*;

#[derive(Default)]
struct Album {
    list: Vec<(String, Screen)>,
}

impl Album {
    fn add(&mut self, name: &str, screen: &Screen) {
        self.list.push((format!("{:02}-{name}", self.list.len() + 1), screen.clone()));
    }
    fn now(&mut self, name: &str, b: &TestBoard) {
        self.add(name, b.screen());
    }
    /// Presses the buttons, then keeps the screen.
    fn after(&mut self, name: &str, b: &mut TestBoard, buttons: &[Button]) {
        press(b, buttons);
        self.now(name, b);
    }
    /// A screen that was shown while the board worked: the last one with this title.
    fn working(&mut self, name: &str, b: &TestBoard, title: &str) {
        let s = b.platform.shown.iter().rfind(|s| s.title == title).expect("shown");
        self.add(name, s);
    }
    /// Every page of a request's review. The board stays at the last one.
    fn pages(&mut self, name: &str, b: &mut TestBoard, raw: &[u8]) {
        let from = b.platform.shown.len();
        ask(b, 2, raw);
        let n = read_pages(b).len();
        for i in 0..n {
            let s = b.platform.shown[from + i].clone();
            self.add(&format!("{name}-{}", i + 1), &s);
        }
    }
}

/// Enters the PIN up to its "OK", which isn't taken yet.
fn enter_digits(b: &mut TestBoard) {
    for d in PIN {
        step_to(b, &format!("[{d}]"));
        b.button(Both);
    }
    step_to(b, "[OK]");
}

fn main() {
    let out = PathBuf::from(std::env::args_os().nth(1).unwrap_or_else(|| "../screens/all".into()));
    std::fs::create_dir_all(&out).unwrap();
    let mut a = Album::default();
    let small = |flash: SimFlash| boot_with(Shared::from(flash), 2);

    // setup
    let mut b = small(SimFlash::new(SECTORS));
    a.working("starting", &b, "Starting");
    a.now("blank", &b);
    request(&mut b, ty::SETUP, 1, &[]);
    a.now("setup", &b);
    a.after("setup-pin", &mut b, &[Right]);
    a.after("pin-new", &mut b, &[Right]);
    enter_digits(&mut b);
    a.now("pin-new-4-digits", &b);
    a.after("pin-again", &mut b, &[Both]);
    enter_pin(&mut b, WRONG);
    a.now("pins-differ", &b);
    b.button(Right);
    enter_pin(&mut b, PIN);
    enter_pin(&mut b, PIN);
    a.now("home-without-a-key", &b);

    // an enrolment
    b.platform.threads = true;
    a.pages("new-key", &mut b, &Enrol::default().bytes());
    b.button(Both);
    let s = b.platform.shown.iter().filter(|s| s.title == "New key").nth(7).unwrap().clone();
    a.add("making-the-key", &s);
    a.now("new-key-check-code", &b);
    a.after("new-key-same-words", &mut b, &[Right]);
    a.after("home", &mut b, &[Right]);
    a.after("menu", &mut b, &[Right]);
    a.after("menu-check-code", &mut b, &[Both]);
    a.after("menu-key-for", &mut b, &[Right]);
    press(&mut b, &[Left, Left, Left, Both]);
    let shared = Enrol::shared();
    a.pages("new-key-shared", &mut b, &shared.bytes());
    cancel(&mut b, 3);
    let again = Enrol { epoch: 1, ..Default::default() };
    a.pages("one-more-key", &mut b, &again.bytes());
    cancel(&mut b, 3);
    a.pages("same-key-again", &mut b, &Enrol::default().bytes());
    request(&mut b, ty::CANCEL, 5, &[]);
    a.now("cancelled", &b);

    // votes and their ends
    let (ready, stamp) = ready_flash();
    let own = Enrol::default().vote(stamp);
    let mut b = small(ready.reboot());
    unlock(&mut b);
    a.pages("pay", &mut b, &own.pay(7));
    b.button(Both);
    a.working("signing", &b, "Signing");
    a.now("signed", &b);
    b.button(Right);
    ask(&mut b, 3, &own.pay(7));
    a.after("rejected", &mut b, &[Left]);
    b.button(Right);
    let cancelled = |b: &mut TestBoard| cancel(b, 9);
    let fee = Tx { gas: [60_000, 150_000, 1], receiver: [0x22; 20], ..Default::default() };
    a.pages("pay-with-a-fee", &mut b, &Vote { site: "app.example.org".into(), ..own.clone() }.tx(&fee));
    cancelled(&mut b);
    a.pages("cancel", &mut b, &own.tx(&Tx { to: SAFE, value: 0, ..Default::default() }));
    cancelled(&mut b);
    let listed = TOKENS.iter().find(|t| t.chain == SEPOLIA).unwrap().address;
    a.pages("token", &mut b, &own.tx(&Tx::token(listed, [0x22; 20], 2_500_000)));
    cancelled(&mut b);
    a.pages("unknown-token", &mut b, &own.tx(&Tx::token([0x44; 20], [0x22; 20], 2_500_000)));
    cancelled(&mut b);
    let approval = [&[0x09, 0x5e, 0xa7, 0xb3][..], &[0; 12], &[0x22; 20], &[0xFF; 32]].concat();
    a.pages("call", &mut b, &own.tx(&Tx { value: 0, data: approval, ..Default::default() }));
    cancelled(&mut b);
    a.pages("message", &mut b, &own.message("Sign in to example.org\nas Gr\u{fc}n\nhttps://example.org/a/long/path".as_bytes()));
    cancelled(&mut b);
    a.pages("message-hex", &mut b, &own.message(&[0xFF; 40]));
    cancelled(&mut b);
    b.platform.flash.0.borrow_mut().fail_after(0, WriteFault::Torn, 1);
    ask(&mut b, 6, &own.pay(8));
    read_pages(&mut b);
    a.after("storage-error", &mut b, &[Both]);

    // a vote in a shared Safe
    let raw = shared.vote(stamp).pay(7);
    let binding = winterlock_board::store::Binding { safe: SHARED, row: TEAM, ..small(ready.reboot()).store().keys()[0].binding };
    let mut b = small(flash_for(&[binding]));
    unlock(&mut b);
    a.pages("pay-shared", &mut b, &raw);

    // locked, wrong PINs
    let mut b = small(ready.reboot());
    a.now("locked", &b);
    enter_pin(&mut b, WRONG);
    a.now("wrong-pin", &b);
    a.after("locked-tries-left", &mut b, &[Right]);
    enter_pin(&mut b, WRONG);
    b.button(Right);
    enter_pin(&mut b, WRONG);
    a.working("erasing", &b, "Erasing");
    a.now("erased-by-pins", &b);

    // erase from the menu
    let mut b = small(ready.reboot());
    unlock(&mut b);
    a.after("erase-confirm", &mut b, &[Right, Right, Both]);
    a.after("erased", &mut b, &[Both]);

    // what a start can find
    let log = |flash: SimFlash| {
        let mut log = Log::new(flash);
        log.scan(|_, _| {}).unwrap();
        log
    };
    let mut wiping = log(ready.reboot());
    wiping.append(rec::WIPE, &[b"WLBP"]).unwrap();
    a.now("erased-at-start", &small(wiping.flash.reboot()));
    let mut damaged = log(ready.reboot());
    damaged.append(rec::DIGEST | 3, &[&[0; 32]]).unwrap();
    a.now("damaged", &small(damaged.flash.reboot()));
    let mut setup = ready.reboot();
    setup.mem[3000] ^= 1;
    a.now("damaged-setup", &small(setup));
    let mut limit = log(ready.reboot());
    for d in 0..3 {
        limit.append(rec::DIGEST, &[&[d; 32]]).unwrap();
    }
    a.now("damaged-limit", &small(limit.flash.reboot()));
    let mut full = log(ready.reboot());
    while full.end() + 40 <= full.size() {
        full.append(rec::PIN_TRY, &[]).unwrap();
        full.append(rec::PIN_OK, &[]).unwrap();
    }
    let mut b = small(full.flash.reboot());
    enter_pin(&mut b, PIN);
    a.now("storage-full", &b);

    // another firmware's data, and an erase that fails
    let mut earlier = Log::new(SimFlash::new(4));
    earlier.append(1, &[b"WLBS\0\x01\0\0\x40\0"]).unwrap();
    a.now("other-data-earlier", &small(earlier.flash.reboot()));
    let mut later = Log::new(SimFlash::new(4));
    later.append(rec::FORMAT, &[b"WLBP\0\x02\0\0\0\0\x40\0"]).unwrap();
    a.now("other-data-later", &small(later.flash.reboot()));
    let mut unknown = SimFlash::new(4);
    unknown.mem.fill(0);
    unknown.corrupt_at = Some(1);
    let mut b = small(unknown);
    a.now("other-data", &b);
    a.after("other-data-warning", &mut b, &[Right]);
    a.after("other-data-last-warning", &mut b, &[Both]);
    a.after("erase-failed", &mut b, &[Both]);

    write_all(&out, &a.list);
    println!("{} screens in {}", a.list.len(), out.display());
}

fn png(path: &Path, w: usize, h: usize, gray: &[u8]) {
    let file = std::fs::File::create(path).unwrap();
    let mut e = png::Encoder::new(std::io::BufWriter::new(file), w as u32, h as u32);
    e.set_color(png::ColorType::Grayscale);
    e.set_depth(png::BitDepth::Eight);
    e.set_compression(png::Compression::Best);
    e.write_header().unwrap().write_image_data(gray).unwrap();
}

/// One screen at `scale`, pixels as the OLED lights them (a 1-pixel dark gap between them).
fn pixels(f: &Frame, scale: usize) -> Vec<u8> {
    let (w, h) = (WIDTH * scale, HEIGHT * scale);
    let mut g = vec![0u8; w * h];
    for y in 0..HEIGHT {
        for x in 0..WIDTH {
            if f.get(x, y) {
                for dy in 0..scale {
                    for dx in 0..scale {
                        let lit = scale < 3 || (dx < scale - 1 && dy < scale - 1);
                        if lit {
                            g[(y * scale + dy) * w + x * scale + dx] = 0xF0;
                        }
                    }
                }
            }
        }
    }
    g
}

fn write_all(out: &Path, list: &[(String, Screen)]) {
    for (name, s) in list {
        let f = s.render();
        png(&out.join(format!("{name}.png")), WIDTH * 3, HEIGHT * 3, &pixels(&f, 3));
    }
    // the contact sheet: 2x screens, 8 across, names under them
    let (cols, scale, pad, label) = (8usize, 2usize, 12usize, 12usize);
    let cw = WIDTH * scale + pad;
    let ch = HEIGHT * scale + label + pad;
    let rows = list.len().div_ceil(cols);
    let (sw, sh) = (cols * cw + pad, rows * ch + pad);
    let mut sheet = vec![0x30u8; sw * sh];
    let mut text = Canvas { w: sw, h: sh, px: vec![false; sw * sh] };
    for (i, (name, s)) in list.iter().enumerate() {
        let (cx, cy) = (pad + (i % cols) * cw, pad + (i / cols) * ch);
        let px = pixels(&s.render(), scale);
        for y in 0..HEIGHT * scale {
            for x in 0..WIDTH * scale {
                sheet[(cy + y) * sw + cx + x] = px[y * WIDTH * scale + x];
            }
        }
        let _ = Text::with_baseline(name, Point::new(cx as i32, (cy + HEIGHT * scale + 2) as i32), MonoTextStyle::new(&FONT_6X10, BinaryColor::On), Baseline::Top).draw(&mut text);
    }
    for (i, &on) in text.px.iter().enumerate() {
        if on {
            sheet[i] = 0xC8;
        }
    }
    png(&out.join("contact-sheet.png"), sw, sh, &sheet);
}

struct Canvas {
    w: usize,
    h: usize,
    px: Vec<bool>,
}

impl OriginDimensions for Canvas {
    fn size(&self) -> Size {
        Size::new(self.w as u32, self.h as u32)
    }
}

impl DrawTarget for Canvas {
    type Color = BinaryColor;
    type Error = core::convert::Infallible;
    fn draw_iter<I: IntoIterator<Item = Pixel<BinaryColor>>>(&mut self, it: I) -> Result<(), Self::Error> {
        for Pixel(p, c) in it {
            if p.x >= 0 && p.y >= 0 && (p.x as usize) < self.w && (p.y as usize) < self.h {
                self.px[p.y as usize * self.w + p.x as usize] = c.is_on();
            }
        }
        Ok(())
    }
}
