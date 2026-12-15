//! Reusable on-device input controls. Diagnostics do not collect credentials.
use alloc::{format, string::String, vec::Vec};
use winterlock_core::phrase;

pub const PIN_MIN: usize = 4;
pub const PIN_MAX: usize = 8;

// --- the PIN pad ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PinItem {
    Digit(u8),
    Del,
    Done,
}

/// Left and right step through the digits (then delete and done), both takes the one shown.
#[derive(Default)]
pub struct PinPad {
    digits: Vec<u8>,
    cur: usize,
}

impl Drop for PinPad {
    fn drop(&mut self) {
        self.digits.fill(0);
        core::hint::black_box(&mut self.digits);
    }
}

impl PinPad {
    pub fn new() -> Self {
        PinPad {
            digits: Vec::with_capacity(PIN_MAX),
            cur: 0,
        }
    }

    fn items(&self) -> Vec<PinItem> {
        let n = self.digits.len();
        let mut v: Vec<PinItem> = if n < PIN_MAX {
            (0..10).map(PinItem::Digit).collect()
        } else {
            Vec::new()
        };
        if n >= 1 {
            v.push(PinItem::Del);
        }
        if n >= PIN_MIN {
            v.push(PinItem::Done);
        }
        v
    }

    fn item(&self) -> PinItem {
        let it = self.items();
        it[self.cur % it.len()]
    }

    pub fn step(&mut self, by: isize) {
        let n = self.items().len() as isize;
        self.cur = ((self.cur as isize + by.rem_euclid(n)).rem_euclid(n)) as usize;
    }

    /// Takes the item shown; returns the PIN when it is done.
    pub fn take(&mut self) -> Option<Vec<u8>> {
        match self.item() {
            PinItem::Digit(d) => self.digits.push(d),
            PinItem::Del => {
                *self.digits.last_mut().unwrap() = 0;
                self.digits.pop();
            }
            PinItem::Done => return Some(core::mem::take(&mut self.digits)),
        }
        // the next position starts at 0, or at done when no digit fits
        self.cur = if self.digits.len() >= PIN_MAX {
            self.items().len() - 1
        } else {
            0
        };
        None
    }

    pub fn shown(&self) -> String {
        let cur = match self.item() {
            PinItem::Digit(d) => format!("{d}"),
            PinItem::Del => "<-".into(),
            PinItem::Done => "OK".into(),
        };
        format!("{}[{}]", "*".repeat(self.digits.len()), cur)
    }

    pub fn hint(&self) -> &'static str {
        match self.item() {
            PinItem::Digit(_) => "both: next",
            PinItem::Del => "both: delete",
            PinItem::Done => "both: done",
        }
    }
}

// --- the word wheel (recovery) ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WheelItem {
    Letter(u8),
    /// The prefix is itself a word, and also the start of others ("add": add, addict, address).
    Word(u16),
    Del,
}

#[derive(Default)]
pub struct Wheel {
    prefix: String,
    cur: usize,
}

/// The words of the list that start with `prefix`: (first index, count).
fn candidates(prefix: &str) -> (usize, usize) {
    let list = phrase::wordlist();
    let first = list.partition_point(|w| *w < prefix);
    let count = list[first..]
        .iter()
        .take_while(|w| w.starts_with(prefix))
        .count();
    (first, count)
}

impl Wheel {
    pub fn new() -> Self {
        Wheel {
            prefix: String::new(),
            cur: 0,
        }
    }

    fn items(&self) -> Vec<WheelItem> {
        let list = phrase::wordlist();
        let (first, count) = candidates(&self.prefix);
        let n = self.prefix.len();
        let mut v = Vec::new();
        let mut last = 0u8;
        for w in &list[first..first + count] {
            if let Some(&c) = w.as_bytes().get(n)
                && c != last
            {
                v.push(WheelItem::Letter(c));
                last = c;
            }
        }
        if count > 1 && list[first] == self.prefix {
            v.push(WheelItem::Word(first as u16));
        }
        v.push(WheelItem::Del);
        v
    }

    pub fn item(&self) -> WheelItem {
        let it = self.items();
        it[self.cur % it.len()]
    }

    pub fn step(&mut self, by: isize) {
        let n = self.items().len() as isize;
        self.cur = ((self.cur as isize + by.rem_euclid(n)).rem_euclid(n)) as usize;
    }

    pub fn prefix(&self) -> &str {
        &self.prefix
    }

    /// Take a choice, yielding an index once the prefix identifies a word.
    pub fn take(&mut self) -> Option<u16> {
        let item = self.item();
        self.cur = 0;
        match item {
            WheelItem::Del => {
                self.prefix.pop();
                None
            }
            WheelItem::Word(w) => Some(w),
            WheelItem::Letter(c) => {
                self.prefix.push(c as char);
                let (first, count) = candidates(&self.prefix);
                (count == 1).then_some(first as u16)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pin_length_delete_and_mask() {
        let mut pad = PinPad::new();
        for n in 0..PIN_MAX {
            assert_eq!(pad.items().contains(&PinItem::Done), n >= PIN_MIN);
            pad.step(4);
            assert_eq!(pad.take(), None);
            assert!(!pad.shown().contains('4'));
        }
        assert_eq!(pad.items(), [PinItem::Del, PinItem::Done]);
        pad.step(-1);
        assert!(pad.take().is_none());
        pad.step(-1);
        assert_eq!(pad.take().unwrap(), [4; PIN_MAX - 1]);
    }

    #[test]
    fn every_word_is_reachable_including_shorter_prefixes() {
        for (index, word) in phrase::wordlist().iter().enumerate() {
            let mut wheel = Wheel::new();
            loop {
                let item = match word.as_bytes().get(wheel.prefix().len()) {
                    Some(&letter) => WheelItem::Letter(letter),
                    None => WheelItem::Word(index as u16),
                };
                let pos = wheel.items().iter().position(|&i| i == item).unwrap();
                wheel.step(pos as isize);
                if let Some(selected) = wheel.take() {
                    assert_eq!(selected as usize, index);
                    break;
                }
            }
        }
    }
}
