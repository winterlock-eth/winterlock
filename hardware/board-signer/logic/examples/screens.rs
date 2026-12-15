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
use winterlock_board::input::Button::{Right, Both};
use winterlock_board::sim::SimFlash;
use winterlock_board::ui::{Frame, HEIGHT, Screen, WIDTH};
use winterlock_board::{Board, Platform};

struct Host;
impl Platform for Host {
    fn random(&mut self, _: &mut [u8]) { unreachable!() }
    fn show(&mut self, s: &Screen, _: &Frame) { assert_eq!(s.overflows(), None); }
    fn send(&mut self, _: &[u8]) {}
    fn both(&mut self, _: &mut (dyn FnMut() + Send), _: &mut (dyn FnMut() + Send)) { unreachable!() }
}

fn main() {
    let out = PathBuf::from(std::env::args_os().nth(1).unwrap_or_else(|| "../screens/all".into()));
    std::fs::create_dir_all(&out).unwrap();
    let blank = Board::new(SimFlash::new(1), Host, "test").unwrap();
    let mut list = vec![("01-blank".into(), blank.screen().clone())];
    let mut flash = SimFlash::new(1);
    flash.mem.fill(0x55);
    flash.corrupt_at = Some(0);
    let mut board = Board::new(flash, Host, "test").unwrap();
    list.push(("02-occupied".into(), board.screen().clone()));
    for (name, button) in [("03-warning", Right), ("04-confirm", Both), ("05-failed", Both)] {
        board.button(button);
        list.push((name.into(), board.screen().clone()));
    }
    write_all(&out, &list);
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
