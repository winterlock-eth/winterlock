//! The board's payment signer without its hardware, shared by the ESP32 firmware, the virtual
//! board and the host tests: button events and link frames in, screens and frames out, over a NOR
//! flash. The board makes its payment keys itself (leanSPHINCS:160-v1, experimental), shows their
//! check codes, and signs what the signer's requests ask for (docs/signer-protocol.md, the crate
//! `winterlock-request`): a digest leaves with a signature only after its pages were approved on
//! the screen and its record is in the flash. The board has no recovery words.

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
pub mod review;
pub mod sim;
pub mod store;
pub mod ui;

pub use board::Board;
pub use platform::Platform;
