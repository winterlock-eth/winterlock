//! What the board keeps in its flash partition, as records in an append-only log ([`log`]):
//!
//! ```text
//!   FORMAT       "WLBP", format 1, the partition's size    always the first record, at offset 0
//!   PIN          a 32-byte salt, the PIN's check value, zeros
//!   READY        setup is complete
//!   KEY | slot   a payment key: its public key (40 bytes), what it was made for ([`Binding`], 160),
//!                its entropy (32) and its kept nodes (10,240). The slots are filled in order
//!   PIN_TRY      a PIN was entered (written before it is checked)
//!   PIN_OK       the PIN was right: the tries start again
//!   DIGEST | slot   the key of this slot signs this 32-byte digest
//!   WIPE         "WLBP": the board is being erased
//! ```
//!
//! **The budget.** Every digest is a record of its own. A start reads every record again and gives
//! each digest, in order, to the budget machine of its key (`winterlock_device::stateless`), so
//! the state the board signs from is the one its records give. That is the restart that the
//! machine's proof assumes (formal/device). While the board runs, a digest is read into the
//! machine only once its record is written and read back ([`Store::record`]).
//!
//! **What a start finds.** Nothing but this firmware's own data is interpreted, and nothing else
//! is ever overwritten without a confirmed erase:
//!
//! - A blank partition is formatted. So is one that holds nothing but a torn FORMAT record.
//! - With this format's FORMAT record in place, the log is read. A setup that didn't finish, an
//!   erase that was cut short and a third wrong PIN that was counted are erased. A log that this
//!   firmware doesn't write damages the board: it signs nothing until it is erased.
//! - Without that record, the partition is erased only if its last bytes are this firmware's WIPE
//!   record: an erase starts at the first sector, so the record is still there when the erase was
//!   cut short. Anything else is another firmware's data ([`Phase::Other`]): it stays as it is
//!   until an erase is confirmed on the board.
//!
//! Records before READY must be exactly FORMAT, PIN and READY, one after the other.
//! After READY, a torn record is skipped: only the last write before a cut can be torn, and
//! nothing that depends on a record is done until the record has been written and read back.
//!
//! Those three fill the first sector, with the PIN record's zeros, and nothing else is in it. An
//! erase begins there. So an erase that was cut in that sector leaves a record whose checksum is
//! wrong, and never a setup that reads as complete with fewer records after it.

pub mod log;

use alloc::vec;
use alloc::vec::Vec;

use embedded_storage::nor_flash::NorFlash;
use winterlock_core::flat_owner::{Address, Word};
use winterlock_core::leansphincs160::{Node, PK_BYTES, key_material};
use winterlock_core::leansphincs160_budget::DEVICE_LIMIT;
use winterlock_core::stateless::budget::{self, Budget, Digest};

use self::log::{Found, HEADER, Log, LogError, SECTOR, record_size};
use crate::board::PIN_TRIES;
use crate::crc::crc32;
use crate::keys::NODES;
use crate::platform::Secret;

/// Record types. None is a type of the earlier firmware (0x01 to 0x05, 0x10, 0x11, 0x20 to 0x30).
pub mod rec {
    pub const FORMAT: u8 = 0x51;
    pub const PIN: u8 = 0x52;
    pub const READY: u8 = 0x53;
    pub const PIN_TRY: u8 = 0x54;
    pub const PIN_OK: u8 = 0x55;
    pub const WIPE: u8 = 0x56;
    /// The key of slot s is 0x60 + s.
    pub const KEY: u8 = 0x60;
    /// A digest of slot s is 0x70 + s.
    pub const DIGEST: u8 = 0x70;
}

pub const MAGIC: [u8; 4] = *b"WLBP";
pub const FORMAT_VERSION: u16 = 1;
/// The magic of the firmware that kept an admin key or a member key here (up to 0.5.1).
const EARLIER_MAGIC: [u8; 4] = *b"WLBS";

/// The keys a board holds at most: the wallet's own Safe and three more.
pub const MAX_KEYS: usize = 4;
/// The digests a key records at most.
pub const KEY_LIMIT: u64 = 10_000;
/// Room kept for PIN tries once the log is otherwise full: 341 unlocks of a try and a right PIN.
pub const UNLOCK_RESERVE: u32 = 8 * 1024;
/// The firmware's `signer` partition (firmware/partitions.csv).
pub const PARTITION: u32 = 0x2F_0000;

const FORMAT_LEN: usize = 12;
const NODES_LEN: usize = NODES * 20;
/// KEY's first part: the public key and the binding.
const KEY_HEAD: usize = PK_BYTES + Binding::LEN;
/// KEY: its first part, the entropy, the kept nodes.
const KEY_LEN: usize = KEY_HEAD + 32 + NODES_LEN;
/// PIN: salt, check value, and zeros, so that READY ends the first sector. (A record without a
/// payload has the bytes that every record has around its own.)
const PIN_LEN: usize = (SECTOR - capacity::FORMAT - 2 * capacity::EMPTY) as usize;
const PIN_FILL: [u8; PIN_LEN - 64] = [0; PIN_LEN - 64];

/// The capacity, checked when the crate is built: a full set of keys, each with all its digests,
/// fits into the partition with the setup, the PIN tries' reserve and the WIPE record.
pub mod capacity {
    use super::*;

    /// [`record_size`] as a constant (a test compares the two).
    pub const fn size(len: usize) -> u32 {
        HEADER + (len as u32).div_ceil(4) * 4 + 4
    }

    pub const FORMAT: u32 = size(FORMAT_LEN);
    pub const KEY: u32 = size(KEY_LEN);
    pub const PIN: u32 = size(PIN_LEN);
    /// READY, a PIN try, a right PIN.
    pub const EMPTY: u32 = size(0);
    pub const DIGEST: u32 = size(32);
    pub const WIPE: u32 = size(MAGIC.len());
    /// Every key with all its digests.
    pub const KEYS: u32 = MAX_KEYS as u32 * (KEY + KEY_LIMIT as u32 * DIGEST);
    /// What the setup writes, and the WIPE record.
    pub const FIXED: u32 = FORMAT + PIN + EMPTY + WIPE;
    /// The unlocks that fit besides [`KEYS`] and [`FIXED`]: a try and a right PIN each.
    pub const UNLOCKS: u32 = (PARTITION - KEYS - FIXED) / (2 * EMPTY);

    const _: () = assert!(FORMAT + PIN + EMPTY == SECTOR);
    const _: () = assert!(KEYS + FIXED + UNLOCK_RESERVE <= PARTITION);
    const _: () = assert!(KEY_LIMIT <= DEVICE_LIMIT);
    // a start's slot numbers are the low bits of the record types
    const _: () = assert!(MAX_KEYS <= 16);
}

const FORMAT_SIZE: usize = capacity::FORMAT as usize;
const WIPE_SIZE: usize = capacity::WIPE as usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreError {
    Flash,
    /// No room left (the WIPE record's room is always kept).
    Full,
    /// A record didn't read back as written.
    NotDurable,
    /// The storage holds something the board can't read.
    Damaged,
    /// A write failed since the board started: nothing more is written until it restarts.
    Stopped,
    /// Not in a state that allows it (not set up, no such key, a digest past the limit).
    State,
}

impl From<LogError> for StoreError {
    fn from(e: LogError) -> Self {
        match e {
            LogError::Flash => StoreError::Flash,
            LogError::Full => StoreError::Full,
            LogError::ReadBack => StoreError::NotDurable,
            LogError::Stopped => StoreError::Stopped,
        }
    }
}

/// Data that this firmware didn't write, as far as its first bytes tell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Other {
    /// The firmware up to 0.5.1: it kept the words of an admin key or a member key.
    Earlier,
    /// This firmware's magic with another format or partition size.
    Later,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// No key: a setup may start.
    Blank,
    /// Set up: the PIN unlocks it.
    Ready,
    /// The log can't be read as the board wrote it: it signs nothing until erased.
    Damaged(&'static str),
    /// Another firmware's data: not read, and not written over until an erase is confirmed.
    Other(Other),
    /// An erase failed with the power on: nothing more until a restart.
    Failed,
}

/// What happened when the store was opened.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opened {
    /// The partition was empty and is now formatted.
    Formatted,
    /// Nothing was written.
    Read,
    /// It was erased: a setup or an erase that didn't finish, or a last wrong PIN that was counted
    /// before the erase.
    Wiped,
}

/// What a payment key was made for. A vote must name all of it but the place, or the key doesn't
/// sign it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binding {
    /// What an enrolment is found again by (`winterlock_request::Request::place`).
    pub place: Word,
    pub chain: u64,
    /// The wallet's signer contract.
    pub owner: Address,
    pub plan: Word,
    pub row: u128,
    pub safe: Address,
    /// The registration that the grant of this key writes: a vote's stamp.
    pub stamp: Word,
}

impl Binding {
    const LEN: usize = 32 + 8 + 20 + 32 + 16 + 20 + 32;

    fn encode(&self) -> [u8; Binding::LEN] {
        let mut out = [0u8; Binding::LEN];
        let mut at = 0;
        for part in [
            &self.place[..],
            &self.chain.to_be_bytes(),
            &self.owner,
            &self.plan,
            &self.row.to_be_bytes(),
            &self.safe,
            &self.stamp,
        ] {
            out[at..at + part.len()].copy_from_slice(part);
            at += part.len();
        }
        out
    }

    fn decode(bytes: &[u8; Binding::LEN]) -> Binding {
        fn take<const N: usize>(rest: &mut &[u8]) -> [u8; N] {
            let (head, tail) = rest.split_first_chunk().expect("the parts add up to LEN");
            *rest = tail;
            *head
        }
        let rest = &mut &bytes[..];
        Binding {
            place: take(rest),
            chain: u64::from_be_bytes(take(rest)),
            owner: take(rest),
            plan: take(rest),
            row: u128::from_be_bytes(take(rest)),
            safe: take(rest),
            stamp: take(rest),
        }
    }
}

/// A payment key as the log gives it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeySlot {
    pub public_key: [u8; PK_BYTES],
    pub binding: Binding,
    /// The digests recorded: every DIGEST record of this slot, read in one by one.
    pub budget: Budget,
    /// Where the KEY record's payload starts.
    at: u32,
}

impl KeySlot {
    /// What the member stores for this key.
    pub fn material(&self) -> Word {
        key_material(&self.public_key)
    }
}

/// A key to store: what a KEY record holds.
pub struct NewKey<'a> {
    pub public_key: [u8; PK_BYTES],
    pub binding: Binding,
    pub entropy: &'a Secret,
    pub nodes: &'a [Node],
}

/// What the first bytes and the last ones say about a partition.
enum Content {
    Blank,
    /// Only bits that this firmware's FORMAT record clears are clear: its write was cut short.
    TornFormat,
    Ours,
    /// An erase of this firmware's was cut short.
    Erasing,
    Other(Other),
}

/// A whole record as [`log`] writes it, for the two whose bytes are known beforehand: the payload
/// is a whole number of words.
fn fixed<const N: usize>(ty: u8, payload: &[u8]) -> [u8; N] {
    let mut r = [0u8; N];
    r[..4].copy_from_slice(&[ty, 0xA5, 0, payload.len() as u8]);
    let complement = !u32::from_be_bytes(r[..4].try_into().unwrap());
    r[4..8].copy_from_slice(&complement.to_be_bytes());
    r[8..N - 4].copy_from_slice(payload);
    let crc = crc32(&r[..N - 4]);
    r[N - 4..].copy_from_slice(&crc.to_be_bytes());
    r
}

fn format_payload(size: u32) -> [u8; FORMAT_LEN] {
    let mut p = [0u8; FORMAT_LEN];
    p[..4].copy_from_slice(&MAGIC);
    p[4..6].copy_from_slice(&FORMAT_VERSION.to_be_bytes());
    p[8..].copy_from_slice(&size.to_be_bytes());
    p
}

/// The end of the last word that isn't blank; 0 for a blank partition.
fn last_used<F: NorFlash>(log: &mut Log<F>) -> Result<u32, LogError> {
    let mut buf = [0u8; 256];
    let mut end = log.size();
    while end > 0 {
        end -= buf.len() as u32;
        log.read(end, &mut buf)?;
        if let Some(i) = buf.iter().rposition(|&b| b != 0xFF) {
            return Ok(end + (i as u32 / 4 + 1) * 4);
        }
    }
    Ok(0)
}

/// Whether the partition's last bytes, which end at `used`, are the WIPE record.
fn ends_with_wipe<F: NorFlash>(log: &mut Log<F>, used: u32) -> Result<bool, LogError> {
    let Some(at) = used.checked_sub(WIPE_SIZE as u32) else {
        return Ok(false);
    };
    let mut tail = [0u8; WIPE_SIZE];
    log.read(at, &mut tail)?;
    Ok(tail == fixed(rec::WIPE, &MAGIC))
}

fn content<F: NorFlash>(log: &mut Log<F>) -> Result<Content, LogError> {
    let format: [u8; FORMAT_SIZE] = fixed(rec::FORMAT, &format_payload(log.size()));
    let mut head = [0u8; FORMAT_SIZE];
    log.read(0, &mut head)?;
    if head == format {
        return Ok(Content::Ours);
    }
    let used = last_used(log)?;
    if used == 0 {
        return Ok(Content::Blank);
    }
    if used <= capacity::FORMAT && head.iter().zip(&format).all(|(h, f)| h & f == *f) {
        return Ok(Content::TornFormat);
    }
    if ends_with_wipe(log, used)? {
        return Ok(Content::Erasing);
    }
    Ok(Content::Other(match &head[8..12] {
        m if m == EARLIER_MAGIC => Other::Earlier,
        m if m == MAGIC => Other::Later,
        _ => Other::Unknown,
    }))
}

/// The log as a start reads it.
struct Reading {
    limit: u64,
    /// The setup record that comes next, and where.
    next: u8,
    next_at: u32,
    ready: bool,
    /// Something else than the setup's next record came before READY.
    broken: bool,
    /// And one of them was READY, or a record that only follows it, or an unknown one: this isn't a
    /// setup that didn't finish.
    late: bool,
    wipe: bool,
    tries: u8,
    /// Where each key's payload starts, and its budget.
    keys: Vec<(u32, Budget)>,
    pin: Option<([u8; 32], [u8; 32])>,
    damaged: Option<&'static str>,
}

impl Reading {
    fn new(limit: u64) -> Self {
        Reading {
            limit,
            next: rec::FORMAT,
            next_at: 0,
            ready: false,
            broken: false,
            late: false,
            wipe: false,
            tries: 0,
            keys: Vec::new(),
            pin: None,
            damaged: None,
        }
    }

    fn visit(&mut self, f: Found, head: &[u8]) {
        let len = f.len as usize;
        if f.ty == rec::WIPE && len == MAGIC.len() {
            self.wipe = true;
        } else if self.ready {
            self.after_ready(f, len, head);
        } else {
            self.setup(f, len, head);
        }
    }

    fn setup(&mut self, f: Found, len: usize, head: &[u8]) {
        let expected = match f.ty {
            rec::FORMAT => FORMAT_LEN,
            rec::PIN => PIN_LEN,
            _ => 0,
        };
        if self.broken || f.ty != self.next || f.offset != self.next_at || len != expected {
            self.broken = true;
            self.late |= !matches!(f.ty, rec::FORMAT | rec::PIN);
            return;
        }
        self.next_at = f.offset + record_size(f.len);
        self.next = match f.ty {
            rec::FORMAT => rec::PIN,
            rec::PIN => {
                self.pin = Some((
                    head[..32].try_into().unwrap(),
                    head[32..64].try_into().unwrap(),
                ));
                rec::READY
            }
            _ => {
                self.ready = true;
                0
            }
        };
    }

    fn after_ready(&mut self, f: Found, len: usize, head: &[u8]) {
        let slot = (f.ty & 0x0F) as usize;
        match f.ty {
            rec::PIN_TRY if len == 0 => self.tries = self.tries.saturating_add(1),
            rec::PIN_OK if len == 0 => self.tries = 0,
            // once damaged, only the PIN tries and an erase are still read
            _ if self.damaged.is_some() => {}
            ty if ty & 0xF0 == rec::DIGEST && len == 32 && slot < self.keys.len() => {
                let digest: &Digest = head[..32].try_into().unwrap();
                if budget::read(&mut self.keys[slot].1, digest).is_err() {
                    self.damaged = Some("A key has more signatures than its limit.");
                }
            }
            ty if ty & 0xF0 == rec::KEY
                && len == KEY_LEN
                && slot == self.keys.len()
                && slot < MAX_KEYS =>
            {
                self.keys.push((f.payload(), Budget::new(self.limit)));
            }
            _ => self.damaged = Some("A record this firmware doesn't write."),
        }
    }
}

/// The board's storage: the log, and what it says, read once at start.
pub struct Store<F> {
    log: Log<F>,
    limit: u64,
    phase: Phase,
    tries: u8,
    keys: Vec<KeySlot>,
    pin: Option<([u8; 32], [u8; 32])>,
}

impl<F: NorFlash> Store<F> {
    /// Reads the partition and acts on what it finds (see the top of this file).
    pub fn open(flash: F) -> Result<(Store<F>, Opened), StoreError> {
        Store::open_with_limit(flash, KEY_LIMIT)
    }

    /// [`Store::open`] with another limit for every key, for the tests: a log is always read with
    /// the limit it was written with. Refused above [`DEVICE_LIMIT`].
    pub fn open_with_limit(flash: F, limit: u64) -> Result<(Store<F>, Opened), StoreError> {
        let size = u32::try_from(flash.capacity()).map_err(|_| StoreError::Flash)?;
        if size == 0 || size % SECTOR != 0 {
            return Err(StoreError::Flash);
        }
        if limit > DEVICE_LIMIT {
            return Err(StoreError::State);
        }
        let mut store = Store {
            log: Log::new(flash),
            limit,
            phase: Phase::Blank,
            tries: 0,
            keys: Vec::new(),
            pin: None,
        };
        match content(&mut store.log)? {
            Content::Blank => {
                store.format()?;
                return Ok((store, Opened::Formatted));
            }
            Content::TornFormat | Content::Erasing => {
                store.erase()?;
                return Ok((store, Opened::Wiped));
            }
            Content::Other(what) => {
                store.phase = Phase::Other(what);
                return Ok((store, Opened::Read));
            }
            Content::Ours => {}
        }
        let mut r = Reading::new(limit);
        let scanned = store.log.scan(|f, head| r.visit(f, head))?;
        if !r.ready && !r.wipe {
            // a setup is the last thing written: what follows the log's end must be blank
            let used = last_used(&mut store.log)?;
            if used <= store.log.end() && !r.late {
                if scanned.records == 1 && scanned.skipped == 0 {
                    return Ok((store, Opened::Read));
                }
                store.wipe_marked()?;
                return Ok((store, Opened::Wiped));
            }
            if !ends_with_wipe(&mut store.log, used)? {
                store.phase = Phase::Damaged("The setup's records can't be read.");
                return Ok((store, Opened::Read));
            }
            r.wipe = true;
        }
        if r.wipe {
            store.erase()?;
            return Ok((store, Opened::Wiped));
        }
        if r.tries >= PIN_TRIES {
            store.wipe_marked()?;
            return Ok((store, Opened::Wiped));
        }
        store.phase = r.damaged.map_or(Phase::Ready, Phase::Damaged);
        store.tries = r.tries;
        store.pin = r.pin;
        for (at, budget) in r.keys {
            let (public_key, binding) = store.read_head(at)?;
            store.keys.push(KeySlot {
                public_key,
                binding,
                budget,
                at,
            });
        }
        Ok((store, Opened::Read))
    }

    fn format(&mut self) -> Result<(), StoreError> {
        let p = format_payload(self.log.size());
        self.log.append(rec::FORMAT, &[&p])?;
        self.phase = Phase::Blank;
        Ok(())
    }

    /// Erases the partition and formats it.
    fn erase(&mut self) -> Result<(), StoreError> {
        self.tries = 0;
        self.keys.clear();
        self.pin = None;
        self.phase = Phase::Failed;
        self.log.wipe()?;
        self.format()
    }

    /// Writes the WIPE record, so that the next start finishes an erase that is cut short, then
    /// erases.
    fn wipe_marked(&mut self) -> Result<(), StoreError> {
        // the room for this record is always kept; a failure here still erases
        let _ = self.log.append(rec::WIPE, &[&MAGIC]);
        self.erase()
    }

    /// Erases everything in the partition, keys and another firmware's data alike: only after a
    /// confirmation on the board, or after the last wrong PIN. An erase of a board that can be read
    /// is finished by the next start if it is cut short. One of other data, or of a damaged log,
    /// has no WIPE record that is sure to be the last one: cut short, it asks again.
    pub fn wipe(&mut self) -> Result<(), StoreError> {
        match self.phase {
            Phase::Ready | Phase::Blank => self.wipe_marked(),
            Phase::Damaged(_) | Phase::Other(_) => self.erase(),
            Phase::Failed => Err(StoreError::Stopped),
        }
    }

    /// Appends a record. The last bytes of the partition are kept: the WIPE record's room for
    /// everything, room for a right PIN after each try, and [`UNLOCK_RESERVE`] more for everything
    /// but PIN tries, so a board that is otherwise full can still be unlocked and erased.
    fn append(&mut self, ty: u8, parts: &[&[u8]]) -> Result<u32, StoreError> {
        let len: usize = parts.iter().map(|p| p.len()).sum();
        let keep = capacity::WIPE
            + match ty {
                rec::PIN_OK => 0,
                rec::PIN_TRY => capacity::EMPTY,
                _ => UNLOCK_RESERVE,
            };
        if self.log.end() + record_size(len as u32) + keep > self.log.size() {
            return Err(StoreError::Full);
        }
        Ok(self.log.append(ty, parts)?)
    }

    pub fn phase(&self) -> Phase {
        self.phase
    }

    /// Wrong PINs in a row so far.
    pub fn tries(&self) -> u8 {
        self.tries
    }

    /// The payment keys, by slot.
    pub fn keys(&self) -> &[KeySlot] {
        &self.keys
    }

    /// The key of a slot of a board that is set up.
    pub fn key(&self, slot: u8) -> Result<&KeySlot, StoreError> {
        self.ready()?;
        self.keys.get(slot as usize).ok_or(StoreError::State)
    }

    /// (bytes in use, partition size)
    pub fn usage(&self) -> (u32, u32) {
        (self.log.end(), self.log.size())
    }

    /// Whether a write failed since the board started: then nothing more is written until it
    /// restarts.
    pub fn stopped(&self) -> bool {
        self.log.stopped()
    }

    /// A set-up board whose stored key doesn't open: it signs nothing until it is erased. Not
    /// written to flash; the next unlock finds it again.
    pub fn mark_damaged(&mut self, why: &'static str) {
        if self.phase == Phase::Ready {
            self.phase = Phase::Damaged(why);
        }
    }

    fn ready(&self) -> Result<(), StoreError> {
        match self.phase {
            Phase::Ready => Ok(()),
            Phase::Damaged(_) => Err(StoreError::Damaged),
            _ => Err(StoreError::State),
        }
    }

    /// The public key and the binding of the KEY record whose payload starts at `at`.
    fn read_head(&mut self, at: u32) -> Result<([u8; PK_BYTES], Binding), StoreError> {
        let mut head = [0u8; KEY_HEAD];
        self.log.read(at, &mut head)?;
        let (public_key, binding) = head.split_first_chunk().expect("longer than a public key");
        Ok((*public_key, Binding::decode(binding.try_into().unwrap())))
    }

    /// Writes a new board's records: the PIN, then READY. Only on a blank board. If a write fails,
    /// the board erases what it wrote.
    pub fn setup(&mut self, pin_salt: &[u8; 32], pin_check: &[u8; 32]) -> Result<(), StoreError> {
        if self.phase != Phase::Blank {
            return Err(StoreError::State);
        }
        let written = self
            .append(rec::PIN, &[pin_salt, pin_check, &PIN_FILL])
            .and_then(|_| self.append(rec::READY, &[]));
        if let Err(e) = written {
            // a log that a write failed in takes no WIPE record; the next start knows an
            // unfinished setup without one
            let _ = self.erase();
            return Err(e);
        }
        self.pin = Some((*pin_salt, *pin_check));
        self.tries = 0;
        self.phase = Phase::Ready;
        Ok(())
    }

    /// Writes a key and what it was made for, and returns its slot.
    pub fn add_key(&mut self, key: &NewKey<'_>) -> Result<u8, StoreError> {
        self.ready()?;
        let slot = self.keys.len();
        if key.nodes.len() != NODES || slot >= MAX_KEYS {
            return Err(StoreError::State);
        }
        let binding = key.binding.encode();
        let parts: [&[u8]; 4] = [
            &key.public_key,
            &binding,
            &key.entropy.0,
            key.nodes.as_flattened(),
        ];
        let at = self.append(rec::KEY | slot as u8, &parts)? + HEADER;
        self.keys.push(KeySlot {
            public_key: key.public_key,
            binding: key.binding,
            budget: Budget::new(self.limit),
            at,
        });
        Ok(slot as u8)
    }

    /// A key's entropy and kept nodes.
    pub fn key_parts(&mut self, slot: u8) -> Result<(Secret, Vec<Node>), StoreError> {
        let at = self.key(slot)?.at + KEY_HEAD as u32;
        let mut entropy = Secret([0; 32]);
        let mut nodes = vec![[0u8; 20]; NODES];
        self.log.read(at, &mut entropy.0)?;
        self.log.read(at + 32, nodes.as_flattened_mut())?;
        Ok((entropy, nodes))
    }

    /// Writes the record of a digest that the budget machine named for this key (its `Write`), and
    /// reads it into the machine once it is written and read back.
    pub fn record(&mut self, slot: u8, digest: &Digest) -> Result<(), StoreError> {
        let mut next = self.key(slot)?.budget;
        budget::read(&mut next, digest).map_err(|_| StoreError::State)?;
        self.append(rec::DIGEST | slot, &[digest])?;
        self.keys[slot as usize].budget = next;
        Ok(())
    }

    /// The PIN's salt and check value.
    pub fn pin(&self) -> Option<&([u8; 32], [u8; 32])> {
        self.pin.as_ref()
    }

    /// Counts a PIN try, durably, before the PIN is checked. Returns the tries in a row.
    pub fn pin_try(&mut self) -> Result<u8, StoreError> {
        self.ready()?;
        self.append(rec::PIN_TRY, &[])?;
        self.tries = self.tries.saturating_add(1);
        Ok(self.tries)
    }

    /// The PIN was right: the count starts again.
    pub fn pin_ok(&mut self) -> Result<(), StoreError> {
        self.ready()?;
        if self.tries > 0 {
            self.append(rec::PIN_OK, &[])?;
            self.tries = 0;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::SimFlash;

    const SALT: [u8; 32] = [3; 32];
    const CHECK: [u8; 32] = [4; 32];

    fn binding(fill: u8) -> Binding {
        Binding {
            place: [fill; 32],
            chain: 11_155_111 + fill as u64,
            owner: [fill ^ 1; 20],
            plan: [fill ^ 2; 32],
            row: (1 << 64) + fill as u128,
            safe: [fill ^ 3; 20],
            stamp: [fill ^ 4; 32],
        }
    }

    fn with_key<R>(fill: u8, f: impl FnOnce(&NewKey<'_>) -> R) -> R {
        let nodes = vec![[fill; 20]; NODES];
        f(&NewKey {
            public_key: [fill; PK_BYTES],
            binding: binding(fill),
            entropy: &Secret([fill ^ 0xFF; 32]),
            nodes: &nodes,
        })
    }

    fn set_up(sectors: usize, limit: u64) -> Store<SimFlash> {
        let (mut st, opened) = Store::open_with_limit(SimFlash::new(sectors), limit).unwrap();
        assert_eq!((opened, st.phase()), (Opened::Formatted, Phase::Blank));
        st.setup(&SALT, &CHECK).unwrap();
        assert_eq!((st.phase(), st.log.end()), (Phase::Ready, SECTOR));
        assert_eq!(with_key(1, |k| st.add_key(k)), Ok(0));
        st
    }

    fn reopen(st: Store<SimFlash>) -> (Store<SimFlash>, Opened) {
        let limit = st.limit;
        Store::open_with_limit(st.log.flash.reboot(), limit).unwrap()
    }

    fn state(st: &Store<SimFlash>) -> (Phase, u8, Vec<KeySlot>, u32) {
        (st.phase, st.tries, st.keys.clone(), st.log.end())
    }

    #[test]
    fn the_record_sizes_and_what_fits() {
        for (len, size) in [
            (FORMAT_LEN, capacity::FORMAT),
            (KEY_LEN, capacity::KEY),
            (PIN_LEN, capacity::PIN),
            (0, capacity::EMPTY),
            (32, capacity::DIGEST),
            (MAGIC.len(), capacity::WIPE),
        ] {
            assert_eq!(record_size(len as u32), size);
        }
        // the numbers of README.md, "Storage"
        assert_eq!(
            (
                capacity::FORMAT,
                capacity::KEY,
                capacity::PIN,
                capacity::EMPTY,
                capacity::DIGEST,
                capacity::WIPE
            ),
            (24, 10_484, 4_060, 12, 44, 16)
        );
        assert_eq!(
            (capacity::KEYS, capacity::FIXED, capacity::UNLOCKS),
            (1_801_936, 4_112, 53_089)
        );
        assert_eq!(PARTITION, 3_080_192);
    }

    /// The whole partition, filled as the arithmetic says: every key with all its digests, an unlock
    /// before each of them, then unlocks until no try fits. A start counts all of it.
    #[test]
    fn four_full_keys_and_their_unlocks_fit_the_partition() {
        let (mut st, _) = Store::open(SimFlash::new((PARTITION / SECTOR) as usize)).unwrap();
        st.setup(&SALT, &CHECK).unwrap();
        for fill in 1..=MAX_KEYS as u8 {
            with_key(fill, |k| st.add_key(k)).unwrap();
        }
        let mut digest = [0u8; 32];
        let mut unlocks = 0;
        for n in 0..KEY_LIMIT as u32 {
            for slot in 0..MAX_KEYS as u8 {
                st.pin_try().unwrap();
                st.pin_ok().unwrap();
                unlocks += 1;
                digest[..4].copy_from_slice(&n.to_be_bytes());
                digest[4] = slot;
                st.record(slot, &digest).unwrap();
            }
        }
        while st.pin_try().is_ok() {
            st.pin_ok().unwrap();
            unlocks += 1;
        }
        assert_eq!(unlocks, capacity::UNLOCKS);
        let before = state(&st);
        let (mut st, opened) = Store::open(st.log.flash.reboot()).unwrap();
        assert_eq!((opened, state(&st)), (Opened::Read, before));
        for (slot, key) in st.keys().iter().enumerate() {
            digest[4] = slot as u8;
            assert_eq!(
                (key.budget.count, key.budget.last),
                (KEY_LIMIT, Some(digest))
            );
        }
        st.wipe().unwrap();
        assert_eq!(st.phase(), Phase::Blank);
    }

    #[test]
    fn the_fixed_records_are_the_logs() {
        let st = set_up(8, 10);
        let size = st.log.size();
        assert_eq!(
            st.log.flash.mem[..FORMAT_SIZE],
            fixed::<FORMAT_SIZE>(rec::FORMAT, &format_payload(size))
        );
        let mut log = st.log;
        let at = log.append(rec::WIPE, &[&MAGIC]).unwrap() as usize;
        assert_eq!(
            log.flash.mem[at..at + WIPE_SIZE],
            fixed::<WIPE_SIZE>(rec::WIPE, &MAGIC)
        );
        assert!(ends_with_wipe(&mut log, (at + WIPE_SIZE) as u32).unwrap());
        assert_eq!(last_used(&mut log).unwrap() as usize, at + WIPE_SIZE);
    }

    #[test]
    fn a_restart_reads_every_record_again() {
        let mut st = set_up(16, 10);
        for fill in [2, 3, 4] {
            assert_eq!(with_key(fill, |k| st.add_key(k)), Ok(fill - 1));
            st.record(0, &[fill; 32]).unwrap();
            st.record(fill - 1, &[fill + 100; 32]).unwrap();
        }
        assert_eq!(
            with_key(5, |k| st.add_key(k)),
            Err(StoreError::State),
            "four keys at most"
        );
        st.pin_try().unwrap();
        let before = state(&st);
        let (mut st, opened) = reopen(st);
        assert_eq!(opened, Opened::Read);
        assert_eq!(state(&st), before);
        assert_eq!(
            st.keys()
                .iter()
                .map(|k| (k.budget.count, k.budget.last))
                .collect::<Vec<_>>(),
            [
                (3, Some([4; 32])),
                (1, Some([102; 32])),
                (1, Some([103; 32])),
                (1, Some([104; 32]))
            ]
        );
        for slot in 0..4 {
            let (entropy, nodes) = st.key_parts(slot).unwrap();
            assert_eq!(
                (entropy.0, nodes),
                ([(slot + 1) ^ 0xFF; 32], vec![[slot + 1; 20]; NODES])
            );
        }
        assert!(matches!(st.key_parts(4), Err(StoreError::State)));
        assert_eq!(st.record(4, &[1; 32]), Err(StoreError::State));
    }

    #[test]
    fn a_key_records_no_digest_past_its_limit() {
        let mut st = set_up(8, 3);
        for d in 1..=3 {
            st.record(0, &[d; 32]).unwrap();
        }
        let end = st.log.end();
        assert_eq!(st.record(0, &[4; 32]), Err(StoreError::State));
        assert_eq!(st.log.end(), end, "nothing written");
        let (st, _) = reopen(st);
        assert_eq!((st.phase(), st.keys()[0].budget.count), (Phase::Ready, 3));
        // one record more than the limit isn't a log this firmware writes
        let mut log = st.log;
        log.append(rec::DIGEST, &[&[4; 32]]).unwrap();
        let (st, opened) = Store::open_with_limit(log.flash.reboot(), 3).unwrap();
        assert_eq!(
            (opened, st.phase()),
            (
                Opened::Read,
                Phase::Damaged("A key has more signatures than its limit.")
            )
        );
        assert!(matches!(
            Store::open_with_limit(SimFlash::new(1), DEVICE_LIMIT + 1),
            Err(StoreError::State)
        ));
    }

    /// A log with no room for a digest still takes PIN tries and an erase; without room for a try
    /// and its right PIN it takes only an erase.
    #[test]
    fn a_full_board_still_unlocks_and_erases() {
        let mut st = set_up(8, DEVICE_LIMIT);
        let mut n = 0u64;
        let full = loop {
            let mut d = [0u8; 32];
            d[..8].copy_from_slice(&n.to_be_bytes());
            match st.record(0, &d) {
                Ok(()) => n += 1,
                Err(e) => break e,
            }
        };
        assert_eq!((full, st.stopped()), (StoreError::Full, false));
        assert_eq!(n, (8 * 4096 - 4096 - 10_484 - 16 - 8192) / 44);
        let mut unlocks = 0;
        while st.pin_try().is_ok() {
            st.pin_ok().unwrap();
            unlocks += 1;
        }
        assert!(unlocks >= 341, "{unlocks}");
        assert_eq!(st.pin_try(), Err(StoreError::Full));
        assert_eq!(st.keys()[0].budget.count, n);
        let (mut st, _) = reopen(st);
        assert_eq!((st.phase(), st.tries()), (Phase::Ready, 0));
        st.wipe().unwrap();
        assert_eq!((st.phase(), st.log.end()), (Phase::Blank, capacity::FORMAT));
        assert_eq!(reopen(st).0.phase(), Phase::Blank);
    }

    /// Data this firmware didn't write stays as it is, whatever it looks like, until it is erased.
    #[test]
    fn other_data_is_never_written_to() {
        let blank = || SimFlash::new(8);
        let logged = |records: &[(u8, &[u8])]| {
            let mut log = Log::new(blank());
            for (ty, payload) in records {
                log.append(*ty, &[payload]).unwrap();
            }
            log.flash.reboot()
        };
        let bytes = |at: usize, data: &[u8]| {
            let mut f = blank();
            f.mem[at..at + data.len()].copy_from_slice(data);
            f
        };
        let mut later = format_payload(8 * SECTOR);
        later[5] = 2;
        let earlier = [&b"WLBS\x00\x01"[..], &(8 * SECTOR).to_be_bytes()].concat();
        let ours = fixed::<FORMAT_SIZE>(rec::FORMAT, &format_payload(8 * SECTOR));
        for (flash, want) in [
            // the earlier firmware: blank, and with a seed and what followed it
            (logged(&[(1, &earlier)]), Other::Earlier),
            (
                logged(&[
                    (1, &earlier),
                    (2, &[7; 17]),
                    (0x10, &[]),
                    (0x10, &[]),
                    (0x10, &[]),
                    (0x30, &[]),
                ]),
                Other::Earlier,
            ),
            // this firmware's magic with another version, or another partition size
            (logged(&[(rec::FORMAT, &later)]), Other::Later),
            (
                logged(&[(rec::FORMAT, &format_payload(9 * SECTOR))]),
                Other::Later,
            ),
            // anything else: a clear bit that FORMAT doesn't clear, zeros, text, a FORMAT record in
            // the wrong place
            (bytes(0, &[0xEF]), Other::Unknown),
            (bytes(8 * 4096 - 1, &[0xFE]), Other::Unknown),
            (bytes(5000, &[0; 300]), Other::Unknown),
            (bytes(0, b"some other firmware"), Other::Unknown),
            (bytes(4096, &ours), Other::Unknown),
            // a torn FORMAT record with something after it
            (
                bytes(0, &[&ours[..8], &[0xFF; 16], &[0]].concat()),
                Other::Unknown,
            ),
        ] {
            let before = flash.mem.clone();
            let (mut st, opened) = Store::open(flash).unwrap();
            assert_eq!((opened, st.phase()), (Opened::Read, Phase::Other(want)));
            assert_eq!(st.setup(&SALT, &CHECK), Err(StoreError::State));
            assert_eq!(with_key(1, |k| st.add_key(k)), Err(StoreError::State));
            assert_eq!(
                (st.pin_try(), st.record(0, &[1; 32])),
                (Err(StoreError::State), Err(StoreError::State))
            );
            assert_eq!((st.log.flash.ops, &st.log.flash.mem), (0, &before));
            st.wipe().unwrap();
            assert_eq!(st.phase(), Phase::Blank);
            assert!(st.log.flash.mem[FORMAT_SIZE..].iter().all(|&b| b == 0xFF));
        }
    }

    /// A log that this firmware doesn't write signs nothing, and is erased only when that is asked
    /// for.
    #[test]
    fn a_damaged_log_stays_until_it_is_erased() {
        let base = || {
            let mut st = set_up(8, 10);
            st.record(0, &[9; 32]).unwrap();
            st.log
        };
        let appended = |ty: u8, payload: &[u8]| {
            let mut log = base();
            log.append(ty, &[payload]).unwrap();
            log.flash.reboot()
        };
        let flipped = |at: usize| {
            let mut f = base().flash.reboot();
            f.mem[at] ^= 0x10;
            f
        };
        let unknown = "A record this firmware doesn't write.";
        let setup = "The setup's records can't be read.";
        for (flash, why) in [
            (appended(rec::DIGEST | 1, &[1; 32]), unknown),
            (appended(rec::DIGEST, &[1; 31]), unknown),
            (appended(rec::KEY | 2, &[1; KEY_LEN]), unknown),
            (appended(rec::KEY, &[1; KEY_LEN]), unknown),
            (appended(rec::FORMAT, &format_payload(8 * SECTOR)), unknown),
            (appended(rec::READY, &[]), unknown),
            (appended(0x2A, &[1, 2]), unknown),
            // a bit of the setup's records changed: the salt, the zeros after the PIN, READY
            (flipped(24 + 20), setup),
            (flipped(3000), setup),
            (flipped(SECTOR as usize - 12), setup),
            // a kept node: the key's record isn't read, and a digest of it follows
            (flipped(SECTOR as usize + 3000), unknown),
        ] {
            let before = flash.mem.clone();
            let (mut st, opened) = Store::open_with_limit(flash, 10).unwrap();
            assert_eq!((opened, st.phase()), (Opened::Read, Phase::Damaged(why)));
            assert_eq!(
                (st.pin_try(), st.record(0, &[1; 32])),
                (Err(StoreError::Damaged), Err(StoreError::Damaged))
            );
            assert_eq!((st.log.flash.ops, &st.log.flash.mem), (0, &before));
            st.wipe().unwrap();
            assert_eq!(reopen(st).0.phase(), Phase::Blank);
        }
    }

    /// An erase that was cut in the first sector, wherever the cut left it: a word of that sector
    /// that is blank again, or everything up to it or from it on. The board is never ready: it
    /// finishes the erase, or without the WIPE record it signs nothing.
    #[test]
    fn a_part_of_the_first_sector_is_never_a_setup() {
        let mut st = set_up(8, 10);
        st.record(0, &[9; 32]).unwrap();
        let unmarked = st.log.flash.reboot();
        st.log.append(rec::WIPE, &[&MAGIC]).unwrap();
        let marked = st.log.flash.reboot();
        let sector = SECTOR as usize;
        for at in (0..sector).step_by(4) {
            for blank in [at..at + 4, 0..at + 4, at..sector] {
                let open = |flash: &SimFlash| {
                    let mut flash = flash.reboot();
                    flash.mem[blank.clone()].fill(0xFF);
                    Store::open_with_limit(flash, 10).unwrap().0.phase()
                };
                assert_eq!(open(&marked), Phase::Blank, "{blank:?}");
                assert!(
                    matches!(open(&unmarked), Phase::Damaged(_) | Phase::Other(_)),
                    "{blank:?}"
                );
            }
        }
    }

    /// Three counted tries erase the board at the next start, also when its log is damaged.
    #[test]
    fn counted_tries_erase_at_the_next_start() {
        for damaged in [false, true] {
            let mut st = set_up(8, 10);
            if damaged {
                st.log.append(0x2A, &[]).unwrap();
            }
            for _ in 0..PIN_TRIES {
                st.log.append(rec::PIN_TRY, &[]).unwrap();
            }
            let (st, opened) = reopen(st);
            assert_eq!((opened, st.phase()), (Opened::Wiped, Phase::Blank));
            assert!(st.log.flash.mem[FORMAT_SIZE..].iter().all(|&b| b == 0xFF));
        }
    }
}
