//! The signature budget of a leanSPHINCS:160-v1 key: signing only through the budget machine of
//! [`crate::stateless::budget`] (`winterlock_device::stateless`: `Budget`, `decide`, `read`), the
//! one that counts the signatures of the other stateless keys.
//!
//! Experimental, as [`crate::leansphincs160`] is. This module adds no rule of its own to the
//! machine and holds no storage. The caller holds the budget (the limit, the count and the digest
//! recorded last) and the durable records behind it. [`sign`] asks the machine, and signs only
//! when it says sign: for the digest recorded last. [`sign_spread`] is the same over two cores.
//!
//! The caller's loop, the one in `device/src/stateless.rs` with [`sign`] in the place of `decide`:
//!
//! ```text
//!   b = the key's budget from storage: Budget::new(limit) with every record read in ([`replay`]),
//!       or Budget { limit, count, last } from a stored count and last digest
//!   loop:
//!     match sign(key, &b, digest):
//!       Spent      -> refuse: the key has given all its signatures
//!       Write(d)   -> append d to storage, durably (written and read back); read(&mut b, &d)
//!       Signed(s)  -> s.member_proof() or s.signature(); stop
//! ```
//!
//! The record is durable before the signature exists. That order is the caller's: this module sees
//! a budget, not storage. `decide` on the same budget tells beforehand, without a key, which of
//! the three it will be.
//!
//! What is counted. A record is one 32-byte digest. The budget counts records: `count` is their
//! number and `last` the newest. Any digest other than the last needs a new record, also one that
//! was recorded earlier: A, B, A are three records. The last digest signs again without a record,
//! because signing is deterministic: the same key and digest give the same 6,772 bytes, so a
//! repeat shows nothing new. A record stays counted whatever follows it: a crash before the
//! signature, or a signature that failed its own check. Upstream's limit counts signing requests,
//! also repeated ones. Not counting the repeat of the last digest rests on that determinism, which
//! is tested against the reference signer and not proved.
//!
//! The limit is at most the profile's ([`crate::leansphincs160::STANDARD_LIMIT`], 130,687, or
//! [`crate::leansphincs160::AUTOMATED_LIMIT`]): [`sign`] refuses a budget with a higher one. A
//! caller may set a lower one.
//!
//! One budget for both uses of a key. A key signs 40-byte messages, and both of its uses sign 32
//! bytes followed by eight zero bytes: a Winterlock member's digest (the adapter takes the public
//! key and the signature, 6,812 bytes) and the hash that a Safe passes to Safe's own
//! `LeanSphincsSigner` (the signature alone, 6,772 bytes). For the same 32 bytes the two are the
//! same signature, so one record covers both and [`Signed`] gives both forms. Nothing but those 32
//! bytes separates the two uses: what they stand for is the caller's to check and to show.
//!
//! What the caller persists, for each key: every digest that `Write` names, in order, or the count
//! and the last digest. One list per key for all its uses: both forms, every chain, every Safe.
//!
//! What this cannot see. It cannot tell whether the budget it is given is the one the records
//! give, or whether the records are complete. A second device with the same key, a restored
//! backup and storage set back to an earlier state each sign more than one budget counts. A key
//! made again from recovery words (the `slip28` module) comes with no records: it may have signed
//! before.
//!
//! What is proved, and what is not. `formal/device` proves about the machine that from a key with
//! no signature given, in every run of its model (writes that complete, writes that fail, restarts
//! that read every record again), every digest it says to sign is one of at most `limit` digests.
//! That proof assumes one history with every record of the key, and its restarts read every
//! record again: that a stored count and last digest are what the records would give is the
//! caller's. Nothing is proved about this module, about the signer (tested against upstream's
//! reference signer), or about the limits, which are upstream's numbers.

use alloc::vec::Vec;

use crate::Error;
use crate::leansphincs160::{Both, Key, PK_BYTES, STANDARD_LIMIT};
use crate::stateless::budget::{self, Budget, Decision, Digest};

/// The limit a device sets for a key of the standard profile that it made itself: half of
/// upstream's limit, 65,343 records.
///
/// Why half. A device that loses its whole count once (its records set back to none, for example
/// by a restored backup or cleared storage) and then counts to this limit again has recorded at
/// most twice this limit, 130,686 digests, which is still inside upstream's limit. This is a
/// margin chosen here, not something proved. It covers one such loss, not two, and not a second
/// device with the same key.
pub const DEVICE_LIMIT: u64 = STANDARD_LIMIT / 2;
const _: () = assert!(2 * DEVICE_LIMIT <= STANDARD_LIMIT);

/// What a request to sign gives: the machine's `Decision`, with the signature in the place of
/// `Sign`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// The budget is spent: refuse. Only the digest recorded last still signs.
    Spent,
    /// Append a record of this digest durably, `read` it into the budget, then ask again.
    Write(Digest),
    /// The digest is the one recorded last: its signature.
    Signed(Signed),
}

/// A signature of a recorded digest followed by eight zero bytes, checked against the key's public
/// key before it was returned, in the two forms its users take.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signed(Vec<u8>);

impl Signed {
    /// A member's proof: the public key, then the signature, 6,812 bytes.
    pub fn member_proof(&self) -> &[u8] {
        &self.0
    }

    /// The signature alone, 6,772 bytes: what upstream's verifier and Safe's `LeanSphincsSigner`
    /// take for the 32 bytes as a hash.
    pub fn signature(&self) -> &[u8] {
        &self.0[PK_BYTES..]
    }

    /// The member's proof, owned.
    pub fn into_member_proof(self) -> Vec<u8> {
        self.0
    }
}

/// The budget of `limit` signatures with `records` read in: a key's durable records, 32 bytes
/// each, in the order they were written. An error for a length that is no multiple of 32 and for
/// more records than `limit`: storage that this signer didn't write, so nothing signs from it.
pub fn replay(limit: u64, records: &[u8]) -> Result<Budget, Error> {
    let digests = records.chunks_exact(32);
    if !digests.remainder().is_empty() {
        return Err(Error::Invalid("the records of a key's signatures are 32 bytes each"));
    }
    let mut b = Budget::new(limit);
    for d in digests {
        let d: &Digest = d.try_into().expect("32 bytes");
        if budget::read(&mut b, d).is_err() {
            return Err(Error::Invalid("the records of a key's signatures hold more than its limit: nothing is signed"));
        }
    }
    Ok(b)
}

/// The key's signature of `digest` followed by eight zero bytes, if `decide` on `budget` says
/// sign; otherwise what the caller does first. One call of `decide`, and no other rule.
///
/// An error, and no signature, for a budget that no records of this key give: a limit above the
/// profile's, a count above the limit, or a last digest without a count. Also the signer's own
/// errors ([`Key::member_proof`]): the record of that digest stays counted.
pub fn sign(key: &Key, budget: &Budget, digest: &Digest) -> Result<Step, Error> {
    step(key, budget, digest, || key.member_proof(digest))
}

/// [`sign`] over two cores: the same answer, the same bytes and the same errors, by the same call
/// of `decide`. `both` runs two pieces of work at the same time ([`Both`]); on the board it is
/// `&mut |here, there| platform.both(here, there)`. It is called only when the machine says sign.
///
/// The caller waits for about 48,000 permutations on average with a key of the standard profile
/// stored from level 1, where [`sign`] takes about 87,000: the longer half of each phase, and
/// about 8,200 on one core at the end, of which 920 are the check of the signature.
///
/// Also an error, and no signature, if `both` did not run each of its two pieces.
pub fn sign_spread(key: &Key, budget: &Budget, digest: &Digest, both: &mut Both<'_>) -> Result<Step, Error> {
    step(key, budget, digest, || key.member_proof_spread(digest, both))
}

/// What the machine says about `digest`. `prove` makes the member's proof of it, checked, and is
/// called only when the machine says sign.
fn step(
    key: &Key,
    budget: &Budget,
    digest: &Digest,
    prove: impl FnOnce() -> Result<Vec<u8>, Error>,
) -> Result<Step, Error> {
    if budget.limit > key.profile().limit() {
        return Err(Error::Invalid("a budget above the limit of the key's profile"));
    }
    if budget.count > budget.limit || (budget.count == 0 && budget.last.is_some()) {
        return Err(Error::Invalid("a budget that no records give"));
    }
    Ok(match budget::decide(budget, digest) {
        Decision::Spent => Step::Spent,
        Decision::Write(d) => Step::Write(d),
        Decision::Sign => Step::Signed(Signed(prove()?)),
    })
}
