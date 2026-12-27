//! The board's payment signer without its hardware, shared by the ESP32 firmware, the virtual
//! board and the host tests: button events and link frames in, screens and frames out, over a NOR
//! flash. The board makes its payment keys itself (leanSPHINCS:160-v1, experimental), shows their
//! check codes and signs a digest only after its record is in the flash. It has no recovery words.
//!
//! The requests to sign are not in this crate yet. The layer that reads them calls
//! [`Board::review`], and takes the signature from [`Board::take_signed`].

#![no_std]
#![forbid(unsafe_code)]
#![allow(clippy::large_enum_variant, clippy::manual_is_multiple_of)]

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod board;
pub mod crc;
pub mod entry;
pub mod input;
pub mod keys;
pub mod platform;
pub mod proto;
pub mod sim;
pub mod store;
pub mod ui;

pub use board::{Board, Page, Released, Statement};
pub use platform::Platform;
