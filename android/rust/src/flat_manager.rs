//! Single-use manager enrollment for a fresh local member. Both operation
//! digests are computed here. The caller must exclusively seal the pair under
//! this manager's public key and compare readback before requesting signatures.
//! The phone, not the request, sets the deadline both statements sign.
use super::{InputError, checksummed};
use crate::flat_prototype::{CHAIN, HEIGHT, ROW, field, invalid};
use winterlock_core::{
    U256,
    abi::{create2, word_address, word_u64},
    derive::erc8499::Derivation,
    flat_owner::{Address, Context, Word},
    hex::{self, h20, h32},
    keccak::{keccak256, keccak256_parts},
    leansphincs_f::{Key, SIG_BYTES},
};

const ZERO: Word = [0; 32];
// Fixed by contracts/flat-owner.json. Never accept profile or deployment
// metadata from the QR. Host fixtures compare these pins with the manifest.
const MANAGER: Word = h32("42db16e8a5ead64e15f7b2101cef65931abc4c8a63e39b9cfd393a7e00c792c1");
const D6: Word = h32("c777b4d3beb8e9a52b221b8b71e5926afbd69156442f9b5b25afdaae282d03e5");
const DEPLOYER: Address = h20("4e59b44847b379578588920cA78FbF26c0B4956C");
const SALT: Word = h32("810ebd654e6438d559a8c4ea2546fdc404b6982523aede8db34466b18120ee2e");
const PREFIX_HASH: Word = h32("1c4a093f4a1d562b1814a7b015edaa5cd845cfd6b1c38eff6b0085f54de945f8");
const MANIFEST: &str = include_str!("../../../contracts/flat-owner.json");
/// Seconds after the phone's review until the signed statements stop landing.
/// The caller passes the phone's clock. A request cannot extend the deadline.
pub(crate) const DEADLINE_WINDOW: u64 = 3600;

fn member(public: &Word) -> Result<Address, InputError> {
    // The pinned init code is ~17 KiB. Read it directly from the compiled-in
    // file instead of duplicating it or requiring a JSON parser in the APK.
    let prefix = MANIFEST
        .split_once("\"initCodePrefix\": \"0x")
        .and_then(|(_, s)| s.split_once('"'))
        .and_then(|(code, _)| hex::decode(code))
        .filter(|code| keccak256(code) == PREFIX_HASH)
        .ok_or_else(|| invalid("Unsupported local deployment."))?;
    Ok(create2(
        &DEPLOYER,
        &SALT,
        &keccak256_parts(&[&prefix, public]),
    ))
}

fn manager_key(mut seed: Vec<u8>) -> Result<Key, InputError> {
    let key = if let Ok(entropy) = seed.as_slice().try_into() {
        Derivation::Slip28.phrase_key(entropy).map_err(invalid)
    } else if let Ok(entropy) = seed.as_slice().try_into() {
        Derivation::Slip28.phrase_key_12(entropy).map_err(invalid)
    } else {
        Err(invalid("A manager key comes from 24 or 12 words."))
    };
    seed.fill(0);
    std::hint::black_box(&seed);
    key
}

#[uniffi::export]
pub fn manager_public(seed: Vec<u8>) -> Result<Vec<u8>, InputError> {
    Ok(manager_key(seed)?.public_key().to_vec())
}

#[derive(uniffi::Record)]
pub struct ManagerDisplay {
    pub safe: String,
    pub owner: String,
    pub material: String,
    pub cold: bool,
    pub registration: String,
    pub records: Vec<u8>,
    pub binding: String,
    /// The last block timestamp at which either statement may land.
    pub deadline: u64,
}

fn hash(words: &[Word]) -> Word {
    keccak256(words.as_flattened())
}

// Reproduce the first write of two different, initially empty groups. The
// bootstrap manager has role 0. A direct D6 grant has role 1, no acceptance.
fn first_stamp(domain: Word, row: Word, key: &[Word; 6], prior: Word, role: u64) -> Word {
    let head = keccak256_parts(&[
        &keccak256(b"Winterlock.write.v1"),
        &ZERO,
        &ZERO,
        &ZERO,
        &row,
        key.as_flattened(),
    ]);
    let placement = hash(&[domain, row, head, ZERO, word_u64(1)]);
    let fact = hash(&[keccak256(b"Winterlock.fact.v1"), word_u64(role), MANAGER]);
    hash(&[
        keccak256(b"Winterlock.registration.v1"),
        prior,
        placement,
        fact,
        ZERO,
    ])
}

struct Enrollment {
    root: Context,
    safe: Address,
    cold: bool,
    deadline: u64,
    configure: [Word; 3],
    grant: [Word; 11],
}

impl Enrollment {
    fn parse(
        public: &[u8],
        local_tree: &[u8],
        request: &str,
        deadline: u64,
    ) -> Result<Self, InputError> {
        let malformed = || invalid("Expected a complete local WLF2 pairing request.");
        if request.len() != 500 {
            return Err(malformed());
        }
        let parts: Vec<_> = request.split(':').collect();
        let ["WLF2", "P", mode, manager, context, address, tree] = parts.as_slice() else {
            return Err(malformed());
        };
        let manager = field::<32>(manager)?;
        if manager == ZERO || manager != public {
            return Err(invalid("This request is for another manager."));
        }
        let material = field::<32>(tree)?;
        if material == ZERO || material == manager {
            return Err(invalid("Invalid D6 material."));
        }
        let cold = match *mode {
            "C" if local_tree == material => true,
            "H" if local_tree.is_empty() => false,
            _ => return Err(invalid("The tree does not match the selected device.")),
        };
        let root = Context::decode(&field::<160>(context)?).map_err(invalid)?;
        let safe = field::<20>(address)?;
        let plan = hash(&[word_u64(1), ZERO, MANAGER, manager]);
        if root.chain != CHAIN
            || root.row != 0
            || root.plan != plan
            || root.owner != member(&manager)?
            || safe == [0; 20]
            || safe == root.owner
        {
            return Err(invalid(
                "Expected a new local member and distinct Safe on chain 31337.",
            ));
        }
        let bootstrap = [MANAGER, manager, ZERO, ZERO, ZERO, word_u64(3)];
        if root.stamp != first_stamp(root.domain(), ZERO, &bootstrap, ZERO, 0) {
            return Err(invalid(
                "The manager registration does not match the fresh member.",
            ));
        }
        let configure = [D6, word_u64(1), word_u64(deadline)];
        let grant = [
            U256::from_u128(ROW).0,
            ZERO,
            ZERO,
            ZERO,
            D6,
            material,
            word_address(&safe),
            ZERO,
            word_u64(HEIGHT.into()),
            word_u64(8),
            word_u64(deadline),
        ];
        Ok(Self {
            root,
            safe,
            cold,
            deadline,
            configure,
            grant,
        })
    }

    fn records(&self) -> Result<Vec<u8>, InputError> {
        Ok([
            self.root
                .operation_digest(0, self.configure.as_flattened())
                .map_err(invalid)?,
            self.root
                .operation_digest(1, self.grant.as_flattened())
                .map_err(invalid)?,
        ]
        .concat())
    }

    fn display(&self) -> Result<ManagerDisplay, InputError> {
        let domain = self.root.domain();
        let row = self.grant[0];
        // The six key words, without the trailing deadline.
        let key = self.grant[4..10].try_into().expect("six fixed grant words");
        let material = self.grant[5];
        let stamp = first_stamp(domain, row, key, self.root.stamp, 1);
        // Same packing as flat_offline::Device::registration. Only the
        // commitment is available here, including when the browser holds D6.
        let registration = keccak256_parts(&[
            b"Winterlock.flat.offline.d6.v1",
            &domain,
            &ROW.to_be_bytes(),
            &stamp,
            &self.safe,
            &0u64.to_be_bytes(),
            &HEIGHT.to_be_bytes(),
            &material,
        ]);
        let binding = if self.cold {
            let context = [
                word_u64(CHAIN),
                word_address(&self.root.owner),
                self.root.plan,
                row,
                stamp,
            ];
            format!(
                "WLF1:B:{}:{}:{}",
                hex::encode(&material),
                hex::encode(context.as_flattened()),
                hex::encode(&self.safe)
            )
        } else {
            String::new()
        };
        Ok(ManagerDisplay {
            safe: checksummed(&self.safe),
            owner: checksummed(&self.root.owner),
            material: hex::encode0x(&material),
            cold: self.cold,
            registration: hex::encode0x(&registration),
            records: self.records()?,
            binding,
            deadline: self.deadline,
        })
    }
}

/// `now` is the phone's clock in Unix seconds. The returned records sign
/// `deadline = now + DEADLINE_WINDOW`. Keep it with the records for signing.
#[uniffi::export]
pub fn manager_review(
    public: Vec<u8>,
    local_tree: Vec<u8>,
    request: String,
    now: u64,
) -> Result<ManagerDisplay, InputError> {
    let deadline = now
        .checked_add(DEADLINE_WINDOW)
        .ok_or_else(|| invalid("Invalid phone clock."))?;
    Enrollment::parse(&public, &local_tree, &request, deadline)?.display()
}

/// Reply: configure proof || grant proof || deadline as big-endian uint64.
/// The records must have been computed for this same deadline.
#[uniffi::export]
pub fn manager_sign(
    seed: Vec<u8>,
    local_tree: Vec<u8>,
    request: String,
    records: Vec<u8>,
    deadline: u64,
) -> Result<Vec<u8>, InputError> {
    let key = manager_key(seed)?;
    let enrollment = Enrollment::parse(&key.public_key(), &local_tree, &request, deadline)?;
    if records != enrollment.records()? {
        return Err(invalid(
            "The exact manager reservations were not read back.",
        ));
    }
    let mut proof = Vec::with_capacity(2 * SIG_BYTES + 8);
    for (op, body) in [
        (0, enrollment.configure.as_flattened()),
        (1, enrollment.grant.as_flattened()),
    ] {
        let signature = enrollment
            .root
            .sign_operation(&key, op, body)
            .map_err(invalid)?;
        if signature.len() != SIG_BYTES {
            return Err(invalid("Unexpected manager proof length."));
        }
        proof.extend_from_slice(&signature);
    }
    proof.extend_from_slice(&deadline.to_be_bytes());
    Ok(proof)
}

#[cfg(test)]
#[path = "flat_manager_tests.rs"]
mod tests;
