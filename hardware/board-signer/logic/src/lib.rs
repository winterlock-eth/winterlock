//! Board diagnostics shared by ESP32, virtual board and host tests. No signing,
//! credential setup, recovery or unlocking is available. The reusable input,
//! key and journal helpers are isolated from the diagnostic request handler.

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

pub use board::Board;
pub use platform::Platform;
