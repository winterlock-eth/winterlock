//! The PIN pad: two buttons enter the digits.
use alloc::{format, string::String, vec::Vec};

pub const PIN_MIN: usize = 4;
pub const PIN_MAX: usize = 8;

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
}
