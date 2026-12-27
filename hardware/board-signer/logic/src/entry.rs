//! The PIN pad: two buttons enter the digits. Each digit starts at a random one, so the number of
//! presses says next to nothing about it.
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
    /// `start` (0 to 9) is the digit shown first.
    pub fn new(start: u8) -> Self {
        PinPad {
            digits: Vec::with_capacity(PIN_MAX),
            cur: start as usize % 10,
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

    /// Takes the item shown; returns the PIN when it is done. The next digit starts at `start`.
    pub fn take(&mut self, start: u8) -> Option<Vec<u8>> {
        match self.item() {
            PinItem::Digit(d) => self.digits.push(d),
            PinItem::Del => {
                *self.digits.last_mut().unwrap() = 0;
                self.digits.pop();
            }
            PinItem::Done => return Some(core::mem::take(&mut self.digits)),
        }
        // done, when no further digit fits
        self.cur = if self.digits.len() >= PIN_MAX {
            self.items().len() - 1
        } else {
            start as usize % 10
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

    /// Every digit can be entered from every start, and what is shown never has a digit taken.
    #[test]
    fn pin_length_delete_and_mask() {
        for start in 0..10 {
            let mut pad = PinPad::new(start);
            for n in 0..PIN_MAX {
                assert_eq!(pad.items().contains(&PinItem::Done), n >= PIN_MIN);
                assert_eq!(pad.item(), PinItem::Digit(start));
                while pad.item() != PinItem::Digit(4) {
                    pad.step(1);
                }
                assert_eq!(pad.take(start), None);
                assert_eq!(
                    pad.shown().matches('4').count(),
                    (start == 4 && n + 1 < PIN_MAX) as usize
                );
            }
            assert_eq!(pad.items(), [PinItem::Del, PinItem::Done]);
            assert_eq!(pad.item(), PinItem::Done);
            pad.step(-1);
            assert!(pad.take(start).is_none());
            while pad.item() != PinItem::Done {
                pad.step(-1);
            }
            assert_eq!(pad.take(start).unwrap(), [4; PIN_MAX - 1]);
        }
    }
}
