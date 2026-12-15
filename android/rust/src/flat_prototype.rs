//! Local Anvil rehearsal only. The scanner supplies context and nonce observations.
//! The operator independently compares the registration before binding. Kotlin
//! serializes changes, checks the reviewed state is current, seals the entire
//! replacement and compares its readback before requesting any proof.
use super::{InputError, checksummed, flat_review};
use winterlock_core::{
    flat_offline::{Device, HEADER, Review, USE},
    flat_owner::{Address, Context, Word, tree_material},
    hex,
    keccak::keccak256,
    safe::decode_tx,
    wots::{Prf, Tree},
};

const MAGIC: &[u8; 4] = b"WLD1";
const ENTROPY: usize = 48;
pub(super) const HEIGHT: u32 = 2;
pub(super) const CHAIN: u64 = 31337;
pub(super) const ROW: u128 = (1 << 64) + 1;

pub(super) fn invalid(message: impl ToString) -> InputError {
    InputError::Payload(message.to_string())
}

// WLD1 || 16-byte public seed || 32-byte secret || journal || checksum.
// The journal is absent only before binding. Its header commits to every
// context field, the Safe, fixed start, height and complete tree material.
// The checksum detects truncation, not rollback or malicious replacement.
// Authentication and rollback protection belong to the sealed store.
struct State<'a> {
    entropy: &'a [u8],
    journal: &'a [u8],
}

impl<'a> State<'a> {
    fn open(bytes: &'a [u8]) -> Result<Self, InputError> {
        const MIN: usize = MAGIC.len() + ENTROPY + 32;
        let size = bytes.len().checked_sub(MIN).ok_or_else(bad_state)?;
        if size != 0
            && !(HEADER..=HEADER + (1 << HEIGHT) * USE)
                .step_by(USE)
                .any(|n| n == size)
        {
            return Err(bad_state());
        }
        let (body, tag) = bytes.split_at(bytes.len() - 32);
        if keccak256(body) != tag {
            return Err(bad_state());
        }
        let (entropy, journal) = body
            .strip_prefix(MAGIC)
            .ok_or_else(bad_state)?
            .split_at(ENTROPY);
        Ok(Self { entropy, journal })
    }

    fn encode(&self) -> Vec<u8> {
        let mut bytes = [&MAGIC[..], self.entropy, self.journal].concat();
        bytes.extend_from_slice(&keccak256(&bytes));
        bytes
    }

    fn secret(&self) -> &[u8; 32] {
        self.entropy[16..].try_into().expect("fixed entropy size")
    }

    fn tree(&self) -> Result<Tree, InputError> {
        let seed = self.entropy[..16].try_into().expect("fixed seed size");
        Tree::create(seed, self.secret(), HEIGHT, &Prf::SIGNER).map_err(invalid)
    }
}

fn bad_state() -> InputError {
    invalid("Invalid local lab state. Do not restore or reuse this tree.")
}

#[uniffi::export]
pub fn flat_create(entropy: Vec<u8>) -> Result<Vec<u8>, InputError> {
    if entropy.len() != ENTROPY || entropy[..16] == [0; 16] || entropy[16..] == [0; 32] {
        return Err(invalid("Expected 48 fresh random bytes."));
    }
    Ok(State {
        entropy: &entropy,
        journal: &[],
    }
    .encode())
}

#[uniffi::export]
pub fn flat_identity(state: Vec<u8>) -> Result<Vec<u8>, InputError> {
    Ok(tree_material(&State::open(&state)?.tree()?).to_vec())
}

#[uniffi::export]
pub fn flat_bound(state: Vec<u8>) -> Result<bool, InputError> {
    Ok(!State::open(&state)?.journal.is_empty())
}

#[derive(uniffi::Record)]
pub struct FlatDisplay {
    pub binding: bool,
    pub safe: String,
    pub owner: String,
    pub recipient: String,
    pub amount: String,
    pub nonce: u64,
    pub cancel: bool,
    pub repeat: bool,
    pub fingerprint: String,
    pub material: String,
}

struct Checked<'a> {
    owner: Address,
    safe: Address,
    material: Word,
    registration: Word,
    payment: Option<Review<'a>>,
}

fn bad_request() -> InputError {
    invalid("Expected a complete local WLF1 request.")
}

pub(super) fn field<const N: usize>(text: &str) -> Result<[u8; N], InputError> {
    let malformed = || invalid("Invalid fixed-width hexadecimal field in the local request.");
    if text.len() != N * 2 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(malformed());
    }
    hex::decode_array(text).ok_or_else(malformed)
}

// Re-parse and check the same immutable QR at each boundary. No digest,
// leaf index, private key or display text is accepted from the browser.
fn checked<'a>(tree: &'a Tree, history: &[u8], text: &str) -> Result<Checked<'a>, InputError> {
    if !matches!(text.len(), 433 | 878) {
        return Err(bad_request());
    }
    let parts: Vec<_> = text.split(':').collect();
    let ["WLF1", kind, public, context, address, rest @ ..] = parts.as_slice() else {
        return Err(bad_request());
    };
    let material = tree_material(tree);
    if field::<32>(public)? != material {
        return Err(invalid("This request is for another phone."));
    }
    let ctx = Context::decode(&field::<160>(context)?).map_err(invalid)?;
    if ctx.chain != CHAIN || ctx.row != ROW || ctx.plan == [0; 32] {
        return Err(invalid(
            "Expected the local chain, plan and lab signer row.",
        ));
    }
    let safe = field::<20>(address)?;
    let device = Device::new(ctx, safe, 0, tree).map_err(invalid)?;
    let registration = device.registration();
    if !history.is_empty() && !history.starts_with(&registration) {
        return Err(invalid(
            "The request does not match this phone’s registration.",
        ));
    }
    let payment = match (*kind, rest) {
        ("B", []) => None,
        ("T", [nonce @ ("0" | "1"), transaction]) => {
            if history.is_empty() {
                return Err(invalid("Bind this phone before signing."));
            }
            let tx = decode_tx(&field::<221>(transaction)?).map_err(invalid)?;
            Some(
                device
                    .review(registration, u64::from(*nonce == "1"), tx, history)
                    .map_err(invalid)?,
            )
        }
        _ => return Err(bad_request()),
    };
    Ok(Checked {
        owner: ctx.owner,
        safe,
        material,
        registration,
        payment,
    })
}

#[uniffi::export]
pub fn flat_review_request(state: Vec<u8>, request: String) -> Result<FlatDisplay, InputError> {
    let state = State::open(&state)?;
    let tree = state.tree()?;
    let checked = checked(&tree, state.journal, &request)?;
    let mut display = FlatDisplay {
        binding: checked.payment.is_none(),
        safe: checksummed(&checked.safe),
        owner: checksummed(&checked.owner),
        recipient: String::new(),
        amount: String::new(),
        nonce: 0,
        cancel: false,
        repeat: !state.journal.is_empty(),
        fingerprint: hex::encode0x(&checked.registration),
        material: hex::encode0x(&checked.material),
    };
    if let Some(review) = checked.payment {
        let shown = flat_review(&review).map_err(invalid)?;
        display.recipient = shown.recipient;
        display.amount = shown.value_wei;
        display.nonce = shown.nonce;
        display.cancel = shown.cancel;
        display.repeat = review.repeat();
    }
    Ok(display)
}

#[uniffi::export]
pub fn flat_reserve(state: Vec<u8>, request: String) -> Result<Vec<u8>, InputError> {
    let before = State::open(&state)?;
    let tree = before.tree()?;
    let checked = checked(&tree, before.journal, &request)?;
    let updated = match checked.payment {
        Some(review) => review.reserve(before.journal).map_err(invalid)?,
        None if before.journal.is_empty() => checked.registration.to_vec(),
        None => return Ok(state), // An exact binding retry must preserve every reservation.
    };
    Ok(State {
        entropy: before.entropy,
        journal: &updated,
    }
    .encode())
}

#[uniffi::export]
pub fn flat_release(state: Vec<u8>, request: String) -> Result<Vec<u8>, InputError> {
    let back = State::open(&state)?;
    let tree = back.tree()?;
    let checked = checked(&tree, back.journal, &request)?;
    match checked.payment {
        None if !back.journal.is_empty() => Ok(checked.registration.to_vec()),
        Some(review) if review.repeat() => {
            review.sign(back.journal, back.secret()).map_err(invalid)
        }
        _ => Err(invalid("The exact reservation was not read back.")),
    }
}

#[cfg(test)]
#[path = "flat_prototype_tests.rs"]
mod tests;
