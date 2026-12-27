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
use winterlock_board::proto::{Frame as Message, ty};
use winterlock_board::sim::{SimFlash, WriteFault};
use winterlock_board::store::log::Log;
use winterlock_board::store::rec;
use winterlock_board::ui::{Frame, HEIGHT, Screen, WIDTH};
use winterlock_board::{Board, Page, Platform, Statement};

/// Keeps what was shown while the board worked.
#[derive(Default)]
struct Host {
    shown: Vec<Screen>,
}

impl Platform for Host {
    fn random(&mut self, out: &mut [u8]) {
        out.iter_mut().enumerate().for_each(|(i, b)| *b = i as u8);
    }
    fn show(&mut self, s: &Screen, _: &Frame) {
        assert_eq!(s.overflows(), None, "{:?}", s.text());
        self.shown.push(s.clone());
    }
    fn send(&mut self, _: &[u8]) {}
    fn both(&mut self, here: &mut (dyn FnMut() + Send), there: &mut (dyn FnMut() + Send)) {
        std::thread::scope(|s| {
            s.spawn(there);
            here();
        });
    }
}

type Bench = Board<SimFlashHandle, Host>;

/// The board's flash, which the tool can also change.
#[derive(Clone)]
struct SimFlashHandle(std::rc::Rc<std::cell::RefCell<SimFlash>>);

mod handle {
    use super::SimFlashHandle;
    use embedded_storage::nor_flash::{ErrorType, NorFlash, ReadNorFlash};
    use winterlock_board::sim::SimError;

    impl ErrorType for SimFlashHandle {
        type Error = SimError;
    }
    impl ReadNorFlash for SimFlashHandle {
        const READ_SIZE: usize = 4;
        fn read(&mut self, offset: u32, bytes: &mut [u8]) -> Result<(), SimError> {
            self.0.borrow_mut().read(offset, bytes)
        }
        fn capacity(&self) -> usize {
            self.0.borrow().mem.len()
        }
    }
    impl NorFlash for SimFlashHandle {
        const WRITE_SIZE: usize = 4;
        const ERASE_SIZE: usize = 4096;
        fn erase(&mut self, from: u32, to: u32) -> Result<(), SimError> {
            self.0.borrow_mut().erase(from, to)
        }
        fn write(&mut self, offset: u32, bytes: &[u8]) -> Result<(), SimError> {
            self.0.borrow_mut().write(offset, bytes)
        }
    }
}

struct Album {
    list: Vec<(String, Screen)>,
}

impl Album {
    fn add(&mut self, name: &str, screen: &Screen) {
        self.list.push((format!("{:02}-{name}", self.list.len() + 1), screen.clone()));
    }
    fn now(&mut self, name: &str, b: &Bench) {
        self.add(name, b.screen());
    }
    /// Presses the buttons, then keeps the screen.
    fn after(&mut self, name: &str, b: &mut Bench, buttons: &[Button]) {
        buttons.iter().for_each(|&x| b.button(x));
        self.now(name, b);
    }
    /// A screen that was shown while the board worked: the first with this title from `from` on.
    fn working(&mut self, name: &str, b: &Bench, title: &str, skip: usize) {
        let s = b.platform.shown.iter().filter(|s| s.title == title).nth(skip).expect("shown");
        self.add(name, s);
    }
}

fn boot(flash: SimFlash) -> (Bench, SimFlashHandle) {
    let handle = SimFlashHandle(std::rc::Rc::new(std::cell::RefCell::new(flash)));
    (Board::with_limit(handle.clone(), Host::default(), "test", 2).unwrap(), handle)
}

fn copy(h: &SimFlashHandle) -> SimFlash {
    h.0.borrow().reboot()
}

/// The PIN 2 0 2 6, up to its "OK".
const PIN: [Button; 15] = [Right, Right, Both, Both, Right, Right, Both, Right, Right, Right, Right, Right, Right, Both, Left];

fn statement(slot: u8) -> Statement {
    let page = |title: &str, lines: &[&str]| Page { title: title.into(), lines: lines.iter().map(|l| l.to_string()).collect() };
    let pages = vec![page("Pay", &["0.5 ETH", "to 0x1234..5678", "Safe nonce 7"]), page("Sign it?", &["The payment key signs", "for this Safe."])];
    Statement { slot, digest: [1; 32], pages }
}

fn main() {
    let out = PathBuf::from(std::env::args_os().nth(1).unwrap_or_else(|| "../screens/all".into()));
    std::fs::create_dir_all(&out).unwrap();
    let mut a = Album { list: Vec::new() };

    // setup
    let (mut b, flash) = boot(SimFlash::new(24));
    a.working("starting", &b, "Starting", 0);
    a.now("blank", &b);
    b.frame(&Message { version: 1, ty: ty::SETUP, id: 1, payload: vec![7; 32] });
    a.now("setup", &b);
    a.after("setup-pin", &mut b, &[Right]);
    a.after("pin-new", &mut b, &[Right]);
    a.after("pin-new-4-digits", &mut b, &PIN);
    a.after("pin-again", &mut b, &[Both]);
    a.after("pins-differ", &mut b, &[&[Right][..], &PIN, &[Both]].concat());
    b.button(Right);
    [&PIN[..], &[Both], &PIN, &[Both]].concat().into_iter().for_each(|x| b.button(x));
    a.working("setup-making-the-key", &b, "Setting up", 7);
    a.now("setup-check-code", &b);
    a.after("setup-same-words", &mut b, &[Right]);
    a.after("home", &mut b, &[Right]);
    let ready = copy(&flash);

    // the menu
    a.after("menu", &mut b, &[Right]);
    a.after("menu-check-code", &mut b, &[Both]);
    b.add_key(&[1; 32]).unwrap();
    a.after("menu-check-code-of-two", &mut b, &[Right, Both]);

    // a review and its ends
    b.review(2, statement(0)).unwrap();
    a.now("review-first-page", &b);
    a.after("review-last-page", &mut b, &[Right]);
    b.button(Both);
    a.working("signing", &b, "Signing", 0);
    a.now("signed", &b);
    b.review(3, statement(0)).unwrap();
    a.after("rejected", &mut b, &[Left]);
    flash.0.borrow_mut().fail_after(0, WriteFault::Torn, 1);
    b.review(4, statement(1)).unwrap();
    a.after("storage-error", &mut b, &[Right, Both]);

    // locked, wrong PINs
    let (mut b, _) = boot(ready.reboot());
    a.now("locked", &b);
    a.after("wrong-pin", &mut b, &[Both, Both, Both, Both, Left, Both]);
    a.after("locked-tries-left", &mut b, &[Right]);
    b.button(Both);
    [Both, Both, Both, Left, Both, Right, Both, Both, Both, Both, Left, Both].into_iter().for_each(|x| b.button(x));
    a.working("erasing", &b, "Erasing", 0);
    a.now("erased-by-pins", &b);

    // erase from the menu
    let (mut b, _) = boot(ready.reboot());
    PIN.into_iter().chain([Both]).for_each(|x| b.button(x));
    a.working("unlocking", &b, "Unlocking", 0);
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
    a.now("erased-at-start", &boot(wiping.flash.reboot()).0);
    let mut damaged = log(ready.reboot());
    damaged.append(rec::DIGEST | 3, &[&[0; 32]]).unwrap();
    a.now("damaged", &boot(damaged.flash.reboot()).0);
    let mut setup = ready.reboot();
    setup.mem[3000] ^= 1;
    a.now("damaged-setup", &boot(setup).0);
    let mut limit = log(ready.reboot());
    for d in 0..3 {
        limit.append(rec::DIGEST, &[&[d; 32]]).unwrap();
    }
    a.now("damaged-limit", &boot(limit.flash.reboot()).0);
    let mut full = log(ready.reboot());
    while full.end() + 40 <= full.size() {
        full.append(rec::PIN_TRY, &[]).unwrap();
        full.append(rec::PIN_OK, &[]).unwrap();
    }
    let (mut b, _) = boot(full.flash.reboot());
    a.after("storage-full", &mut b, &[&PIN[..], &[Both]].concat());

    // another firmware's data, and an erase that fails
    let mut earlier = Log::new(SimFlash::new(4));
    earlier.append(1, &[b"WLBS\0\x01\0\0\x40\0"]).unwrap();
    a.now("other-data-earlier", &boot(earlier.flash.reboot()).0);
    let mut later = Log::new(SimFlash::new(4));
    later.append(rec::FORMAT, &[b"WLBP\0\x02\0\0\0\0\x40\0"]).unwrap();
    a.now("other-data-later", &boot(later.flash.reboot()).0);
    let mut unknown = SimFlash::new(4);
    unknown.mem.fill(0);
    unknown.corrupt_at = Some(1);
    let (mut b, _) = boot(unknown);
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
    // the contact sheet: 2x screens, 5 across, names under them
    let (cols, scale, pad, label) = (5usize, 2usize, 12usize, 12usize);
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
