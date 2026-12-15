//! Pure rules for one-time and stateless signing. Callers must persist each proposed record
//! and read it back before signing. The device proofs cover these transitions, given the
//! specified storage assumptions. They do not establish which firmware follows this protocol.
//!
//! - [`onetime`]: a device's tree of one-time keys: which key signs a Safe transaction, one digest
//!   a key, two versions a nonce.
//! - [`stateless`]: a device key's stateless signatures (enrolments, Safe messages) within its
//!   budget.
//!
//! The code is kept to what Aeneas translates: loops are `while` loops over indices, no closures,
//! no traits of its own, no `?`.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod onetime;
pub mod stateless;
