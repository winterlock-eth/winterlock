//! Signing the v1 flat owner statements. See `formal/flat-owner/SOLIDITY.md`.
//!
//! The platform authenticates the owner, live row and authority to act. It
//! records each digest against the key before asking for a signature. No
//! signature helper accepts a digest supplied by an RPC.

use crate::abi::{word_address, word_u64};
use crate::keccak::{keccak256, keccak256_parts};
use crate::keylog::{self, Recorded, onetime};
use crate::leansphincs160;
use crate::leansphincs160_budget::{self, Step};
use crate::safe::{self, SafeTx};
use crate::stateless::budget::Budget;
use crate::stateless::{Signer, stateless_sign};
use crate::wots;
use crate::{Error, U256};
use alloc::vec::Vec;

pub type Word = [u8; 32];
pub type Address = [u8; 20];

const MANAGE: u8 = 1;
const TX: u8 = 8;
const RECOVER: u8 = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context {
    pub chain: u64,
    pub owner: Address,
    pub plan: Word,
    pub row: u128,
    pub stamp: Word,
}

/// Fixed-width ABI values must have zero high padding. No dynamic fields.
fn narrow<const N: usize>(w: &Word) -> Result<[u8; N], Error> {
    if w[..32 - N].iter().any(|&v| v != 0) {
        return Err(Error::Invalid("flat owner: noncanonical ABI word"));
    }
    Ok(w[32 - N..].try_into().unwrap())
}

fn row_word(row: u128) -> Word {
    U256::from_u128(row).0
}

impl Context {
    /// abi.encode(chain, owner, planHash, signerRow, signerStamp). For
    /// possession and acceptance this names the *releasing* authority.
    pub fn decode(bytes: &[u8]) -> Result<Self, Error> {
        let ([chain, owner, plan, row, stamp], []) = bytes.as_chunks::<32>() else {
            return Err(Error::Invalid("flat owner: expected five context words"));
        };
        let c = Self {
            chain: u64::from_be_bytes(narrow(chain)?),
            owner: narrow(owner)?,
            plan: *plan,
            row: u128::from_be_bytes(narrow(row)?),
            stamp: *stamp,
        };
        if c.owner == [0; 20] || *stamp == [0; 32] {
            return Err(Error::Invalid("flat owner: missing owner or live signer stamp"));
        }
        Ok(c)
    }

    pub fn domain(&self) -> Word {
        keccak256_parts(&[
            &keccak256(b"Winterlock.flat.v1"),
            &word_u64(self.chain),
            &word_address(&self.owner),
            &self.plan,
        ])
    }

    fn statement(&self, op: u8, body: &Word) -> Word {
        keccak256_parts(&[&self.domain(), &word_u64(op.into()), &row_word(self.row), &self.stamp, body])
    }

    /// The body is the full static ABI tuple in the v1 specification. Its
    /// last word is the deadline: the last block timestamp at which the
    /// statement may land. The signer checks its shape and hashes it here.
    /// Safe votes have a separate entry point that recomputes the Safe
    /// digest from fields.
    pub fn operation_digest(&self, op: u8, body: &[u8]) -> Result<Word, Error> {
        let (words, tail) = body.as_chunks::<32>();
        let Some((deadline, words)) = words.split_last() else {
            return Err(Error::Invalid("flat owner: invalid operation or body"));
        };
        if !tail.is_empty() {
            return Err(Error::Invalid("flat owner: incomplete operation word"));
        }
        narrow::<8>(deadline)?;
        match (op, words) {
            (0, [_, enable]) if *enable == word_u64(0) || *enable == word_u64(1) => (),
            (1 | 2, [target, _, epoch, writes, profile, material, scope, start, height, rights]) => {
                narrow::<16>(target)?;
                narrow::<8>(epoch)?;
                narrow::<8>(writes)?;
                let scope = narrow::<20>(scope)?;
                let start = u64::from_be_bytes(narrow(start)?);
                let [height] = narrow(height)?;
                let [rights] = narrow(rights)?;
                let valid = if *profile == [0; 32] {
                    op == 1 && words[5..].iter().all(|w| *w == [0; 32])
                } else if *material == [0; 32] {
                    false
                } else if height == 0 {
                    start == 0 && (1..=RECOVER).contains(&rights) && (rights & (MANAGE | RECOVER) == 0 || scope == [0; 20])
                } else {
                    op == 1 && height <= 64 && rights == TX && scope != [0; 20]
                };
                if !valid {
                    return Err(Error::Invalid("flat owner: invalid edit or possession key"));
                }
            }
            (3, [group, epoch]) => {
                narrow::<8>(group)?;
                narrow::<8>(epoch)?;
            }
            (4 | 5, [_, epoch, writes, era, row, profile, key]) => {
                narrow::<8>(epoch)?;
                narrow::<8>(writes)?;
                narrow::<8>(era)?;
                narrow::<16>(row)?;
                if *key == [0; 32] || *profile == [0; 32] {
                    return Err(Error::Invalid("flat owner: no successor"));
                }
            }
            _ => return Err(Error::Invalid("flat owner: invalid operation or body")),
        }
        Ok(self.statement(op, &keccak256(body)))
    }

    /// The operation's digest for the key with this material. Possession and
    /// acceptance require the key's own material in the destination.
    fn own_operation_digest(&self, material: &Word, op: u8, body: &[u8]) -> Result<Word, Error> {
        let digest = self.operation_digest(op, body)?;
        let destination = match op {
            2 => Some(&body[5 * 32..6 * 32]),
            5 => Some(&body[6 * 32..7 * 32]),
            _ => None,
        };
        if destination.is_some_and(|dest| dest != material) {
            return Err(Error::Invalid("flat owner: acceptance is for a different key"));
        }
        Ok(digest)
    }

    /// Return the raw reusable proof for the operation. Possession and
    /// acceptance require this key's own material in the destination.
    pub fn sign_operation(&self, key: &impl Signer, op: u8, body: &[u8]) -> Result<Vec<u8>, Error> {
        stateless_sign(key, &self.own_operation_digest(&key.public_key(), op, body)?)
    }

    /// [`Context::sign_operation`] for a leanSPHINCS:160-v1 key (experimental:
    /// tested, not proved). Return the 6,812-byte member proof. The key's
    /// material is keccak256 of its public key. The key signs only through its
    /// budget: an error unless the digest is the one recorded last.
    pub fn sign_operation_160(&self, key: &leansphincs160::Key, budget: &Budget, op: u8, body: &[u8]) -> Result<Vec<u8>, Error> {
        let material = leansphincs160::key_material(&key.public_key());
        sign_160(key, budget, &self.own_operation_digest(&material, op, body)?)
    }

    /// `which` is zero for a reusable key and selects a WOTS leaf for a tree.
    pub fn vote_digest(&self, account: &Address, vote: &Vote<'_>, which: u8) -> Result<Word, Error> {
        if *account == [0; 20] || which > 1 {
            return Err(Error::Invalid("flat owner: invalid account or leaf selector"));
        }
        let (digest, message, nonce) = match vote {
            Vote::Transaction(t) => (t.hash(self.chain, account), false, t.nonce.0),
            Vote::Message(m) if which == 0 => (safe::safe_message_hash(self.chain, account, m), true, [0; 32]),
            Vote::Message(_) => return Err(Error::Invalid("flat owner: no tree votes for messages")),
        };
        let body = keccak256_parts(&[
            &row_word(self.row),
            &word_address(account),
            &digest,
            &word_u64(message as u64),
            &nonce,
            &word_u64(which.into()),
        ]);
        Ok(self.statement(6, &body))
    }

    /// Return the Safe's inner contract signature, without outer offsets.
    pub fn sign_vote(&self, key: &impl Signer, account: &Address, vote: &Vote<'_>) -> Result<Vec<u8>, Error> {
        let proof = stateless_sign(key, &self.vote_digest(account, vote, 0)?)?;
        Ok(self.envelope(account, vote, 0, &proof))
    }

    /// [`Context::sign_vote`] for a leanSPHINCS:160-v1 key (experimental:
    /// tested, not proved): the same envelope around the 6,812-byte member
    /// proof. The key signs only through its budget, as in
    /// [`Context::sign_operation_160`].
    pub fn sign_vote_160(&self, key: &leansphincs160::Key, budget: &Budget, account: &Address, vote: &Vote<'_>) -> Result<Vec<u8>, Error> {
        let proof = sign_160(key, budget, &self.vote_digest(account, vote, 0)?)?;
        Ok(self.envelope(account, vote, 0, &proof))
    }

    /// SafeEnvelope in FlatSafeOwner.sol: the row, the kind, the Safe, the vote's
    /// words, the proof's length and the proof. The Safe's address lets others
    /// than the Safe itself check the vote, such as Safe's own service.
    fn envelope(&self, account: &Address, vote: &Vote<'_>, which: u8, proof: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(448 + proof.len());
        out.extend_from_slice(&row_word(self.row));
        match vote {
            Vote::Transaction(tx) => {
                out.extend_from_slice(&word_u64(which.into()));
                out.extend_from_slice(&word_address(account));
                out.extend_from_slice(&tx.encode());
            }
            Vote::Message(m) => {
                out.extend_from_slice(&word_u64(2));
                out.extend_from_slice(&word_address(account));
                out.extend_from_slice(&safe::message_hash(m));
            }
        }
        out.extend_from_slice(&word_u64(proof.len() as u64));
        out.extend_from_slice(proof);
        out
    }
}

/// A leanSPHINCS:160-v1 key's member proof of a flat owner digest, made only
/// by [`leansphincs160_budget::sign`]: the budget machine decides. The caller
/// records the digest durably and reads it into the budget before this call.
fn sign_160(key: &leansphincs160::Key, budget: &Budget, digest: &Word) -> Result<Vec<u8>, Error> {
    match leansphincs160_budget::sign(key, budget, digest)? {
        Step::Signed(signed) => Ok(signed.into_member_proof()),
        Step::Write(_) => Err(Error::Invalid("flat owner: the digest is not in the key's records yet: record it first")),
        Step::Spent => Err(Error::Invalid("flat owner: the key has given all its signatures")),
    }
}

pub enum Vote<'a> {
    Transaction(&'a SafeTx),
    /// Message bytes before SafeMessage hashing, e.g. the app hash for ERC-1271.
    Message(&'a [u8]),
}

/// The issuer context exists before registration. A tree cannot depend on
/// its own stamp, which in turn commits to the tree. Retain the original
/// issuer context with the public cache, even after the issuer rotates.
#[cfg(feature = "hbkd")]
pub fn tree_seeds(
    device: &crate::derive::erc8499::Root,
    issuer: &Context,
    row: u128,
    account: &Address,
    start: u64,
    height: u32,
    salt: &Word,
) -> Result<(wots::Seed, Word), Error> {
    if *account == [0; 20] || *salt == [0; 32] || height == 0 || height > wots::MAX_REAL_HEIGHT || start >= onetime::START_LIMIT {
        return Err(Error::Invalid("flat owner: invalid tree placement, height or salt"));
    }
    let place = keccak256_parts(&[
        &keccak256(b"Winterlock.D6.place.v1"),
        &issuer.domain(),
        &row_word(issuer.row),
        &issuer.stamp,
        &row_word(row),
        &word_address(account),
        &word_u64(start),
        &word_u64(height.into()),
    ]);
    // Keep the salt secret. Every enrollment needs fresh randomness from
    // the device, even when replacing a tree at the same place.
    let public = keccak256_parts(&[&keccak256(b"Winterlock.D6.public.v1"), &place, salt]);
    let secret = crate::derive::erc8499::tree_secret_seed_in(device, &place, height, salt)?;
    Ok((public[..16].try_into().unwrap(), secret))
}

fn tree_opening(tree: &wots::Tree) -> [u8; 64] {
    let mut out = [0; 64];
    out[..wots::N].copy_from_slice(&tree.root);
    out[48..].copy_from_slice(&tree.seed);
    out
}

/// D6Profile.keyOf(bytes32(bytes24(root)), uint128(publicSeed)).
pub fn tree_material(tree: &wots::Tree) -> Word {
    keccak256_parts(&[&keccak256(b"Winterlock.D6.key.v1"), &tree_opening(tree)])
}

impl Context {
    /// Select a leaf and the exact digest to reserve. Unlike a bare Safe
    /// hash, the approval digest includes the leaf selector. A retry of
    /// either transaction must find the digest under its original index.
    pub fn tree_use(&self, account: &Address, tx: &SafeTx, state: &onetime::Tree) -> Result<(onetime::Use, bool), Error> {
        let nonce = tx.nonce.to_u64().ok_or(Error::Invalid("flat owner: nonce too large for a tree"))?;
        let n = nonce
            .checked_sub(state.start)
            .filter(|n| *n < state.nonces && *n < onetime::MAX_NONCES)
            .ok_or(Error::Invalid("flat owner: nonce outside this tree"))?;
        let first = n * 2;
        let vote = Vote::Transaction(tx);
        let digest0 = self.vote_digest(account, &vote, 0)?;
        let prior = onetime::used(&state.uses, first);
        if prior.is_none() && onetime::used(&state.uses, first + 1).is_some() {
            return Err(Error::Invalid("flat owner: missing first leaf record"));
        }
        let second = prior.is_some_and(|d| d != digest0);
        let index = first + second as u64;
        let digest = if second { self.vote_digest(account, &vote, 1)? } else { digest0 };
        let request = onetime::Use { index, digest };
        match onetime::decide(state, nonce, &digest) {
            onetime::Decision::Sign(i) if i == index => Ok((request, true)),
            onetime::Decision::Write(u) if u == request => Ok((request, false)),
            onetime::Decision::Refuse(onetime::Refusal::ThirdVersion) => Err(Error::Invalid("flat owner: both leaves already used")),
            _ => Err(Error::Invalid("flat owner: unexpected tree log state")),
        }
    }

    /// The caller obtained this record by committing the *typed approval*
    /// to the linked tree's durable log. Recompute it before signing.
    pub fn sign_tree(&self, account: &Address, tx: &SafeTx, tree: &wots::Tree, secret: &Word, record: &Recorded) -> Result<Vec<u8>, Error> {
        let u = record.key_use();
        let vote = Vote::Transaction(tx);
        if u.chain != self.chain
            || u.safe != *account
            || tx.nonce.to_u64() != Some(u.nonce)
            || u.key_index != keylog::key_index(u.nonce, u.start, u.slot, tree.height)?
            || u.hash != self.vote_digest(account, &vote, u.slot)?
        {
            return Err(Error::Invalid("flat owner: recorded use differs from approval"));
        }
        let (sig, path) = wots::sign_recorded(record, tree, secret, &wots::Prf::SIGNER)?;
        let mut proof = Vec::with_capacity(64 + sig.len() + path.len());
        proof.extend_from_slice(&tree_opening(tree));
        proof.extend_from_slice(&sig);
        proof.extend_from_slice(&path);
        Ok(self.envelope(account, &vote, u.slot, &proof))
    }
}
