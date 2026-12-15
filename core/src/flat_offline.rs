//! Offline D6 approval for a direct ETH payment or cancellation without a refund.
//!
//! The platform authenticates the registration and nonce. It must keep **one**
//! continuous, exclusive writer from loading the journal through durable commit,
//! exact readback and signing. These checks cannot detect a restored journal or
//! a copied key. Abandon both on uncertain history. Never recreate the header
//! for an existing key. This module owns no device storage or response transport.

use alloc::vec::Vec;

use crate::flat_owner::{Address, Context, Vote, Word, tree_material};
use crate::keccak::{keccak256, keccak256_parts};
use crate::keylog::{self, KeyLogStore, KeyUse, TreeRef, onetime};
use crate::safe::{Account, Operation, SafeTx};
use crate::{Error, U256, wots};

/// Journal header followed by big-endian leaf index and typed digest pairs.
pub const HEADER: usize = 32;
pub const USE: usize = 8 + 32;

/// A device's own registered tree. The signer does not accept a leaf index,
/// precomputed statement digest or signing secret from the requesting host.
#[derive(Clone, Copy)]
pub struct Device<'a> {
    ctx: Context,
    tree: &'a wots::Tree,
    at: TreeRef,
}

impl<'a> Device<'a> {
    pub fn new(ctx: Context, safe: Address, start: u64, tree: &'a wots::Tree) -> Result<Self, Error> {
        if ctx.chain == 0
            || ctx.owner == [0; 20]
            || safe == [0; 20]
            || safe == ctx.owner
            || ctx.stamp == [0; 32]
            || tree.height == 0
            || tree.height > wots::MAX_REAL_HEIGHT
            || tree.k != tree.height
            || start >= onetime::START_LIMIT
        {
            return Err(Error::Invalid("invalid offline D6 registration"));
        }
        let at = TreeRef {
            chain: ctx.chain,
            safe,
            root: tree.root,
            start,
            height: tree.height,
        };
        Ok(Self { ctx, tree, at })
    }

    /// The local journal identity, including placement and the registered
    /// opening. Compare with an independently authenticated live registration.
    pub fn registration(&self) -> Word {
        keccak256_parts(&[
            b"Winterlock.flat.offline.d6.v1",
            &self.ctx.domain(),
            &self.ctx.row.to_be_bytes(),
            &self.ctx.stamp,
            &self.at.safe,
            &self.at.start.to_be_bytes(),
            &self.at.height.to_be_bytes(),
            &tree_material(self.tree),
        ])
    }

    /// The same immutable transaction drives display, reservation and release.
    pub fn review(self, live: Word, nonce: u64, tx: SafeTx, journal: &[u8]) -> Result<Review<'a>, Error> {
        if live != self.registration() {
            return Err(Error::Invalid("wrong live registration or local device"));
        }
        if tx.nonce.to_u64() != Some(nonce) {
            return Err(Error::Invalid("wrong Safe nonce"));
        }
        keylog::key_index(nonce, self.at.start, 0, self.at.height)?;
        let account = Account {
            chain: self.ctx.chain,
            owner: self.ctx.owner,
            safe: self.at.safe,
        };
        let cancel = account.is_cancellation(&tx);
        if tx.operation != Operation::Call
            || !tx.data.is_empty()
            || tx.to == [0; 20]
            || tx.to == account.owner
            || (!cancel && (tx.to == account.safe || tx.value.is_zero()))
            || !tx.safe_tx_gas.is_zero()
            || !tx.base_gas.is_zero()
            || !tx.gas_price.is_zero()
            || tx.gas_token != [0; 20]
            || tx.refund_receiver != [0; 20]
        {
            return Err(Error::Invalid(
                "expected a direct ETH payment or cancellation without a refund",
            ));
        }
        let (_, selected, repeat) = self.select(&tx, cancel, journal)?;
        let before = keccak256(journal);
        let committed = if repeat {
            before
        } else {
            keccak256_parts(&[journal, &selected.index.to_be_bytes(), &selected.digest])
        };
        Ok(Review {
            selected,
            repeat,
            before,
            committed,
            device: self,
            account,
            tx,
            nonce,
            cancel,
        })
    }

    fn select(&self, tx: &SafeTx, cancel: bool, journal: &[u8]) -> Result<(onetime::Tree, onetime::Use, bool), Error> {
        let bytes = journal
            .strip_prefix(&self.registration())
            .ok_or(Error::Invalid("wrong D6 journal"))?;
        let (records, tail) = bytes.as_chunks::<USE>();
        let damaged = Error::Invalid("damaged D6 history");
        if !tail.is_empty() || records.len() > 1 << self.at.height {
            return Err(damaged);
        }
        let mut state = onetime::Tree::new(self.at.start, keylog::capacity(self.at.height)?).ok_or(damaged.clone())?;
        for r in records {
            let index = u64::from_be_bytes(r[..8].try_into().unwrap());
            let digest = r[8..].try_into().unwrap();
            onetime::read(&mut state, &onetime::Use { index, digest }).map_err(|_| damaged.clone())?;
            if index % 2 == 1 {
                // Check the whole log, even when signing at a different nonce.
                let cancel = SafeTx {
                    nonce: U256::from_u64(self.at.start + index / 2),
                    to: self.at.safe,
                    ..SafeTx::default()
                };
                if onetime::used(&state.uses, index - 1).is_none()
                    || digest != self.ctx.vote_digest(&self.at.safe, &Vote::Transaction(&cancel), 1)?
                {
                    return Err(damaged);
                }
            }
        }
        let (u, already) = self.ctx.tree_use(&self.at.safe, tx, &state)?;
        if u.index % 2 == 1 && !cancel {
            return Err(Error::Invalid("second leaf reserved for cancellation"));
        }
        Ok((state, u, already))
    }
}

/// Show the account and all transaction fields before allowing a reservation.
pub struct Review<'a> {
    device: Device<'a>,
    account: Account,
    tx: SafeTx,
    nonce: u64,
    cancel: bool,
    selected: onetime::Use,
    repeat: bool,
    before: Word,
    committed: Word,
}

impl Review<'_> {
    pub fn account(&self) -> Account {
        self.account
    }

    pub fn transaction(&self) -> &SafeTx {
        &self.tx
    }

    pub fn is_cancellation(&self) -> bool {
        self.cancel
    }

    /// The second leaf is only available to cancel the payment at this nonce.
    pub fn second(&self) -> bool {
        self.selected.index % 2 == 1
    }

    pub fn repeat(&self) -> bool {
        self.repeat
    }

    /// Check the journal again under the exclusive lock. A new reservation
    /// elsewhere in the tree also requires fresh review. Commit the returned
    /// bytes before signing. An exact retry is unchanged.
    pub fn reserve(&self, journal: &[u8]) -> Result<Vec<u8>, Error> {
        if keccak256(journal) != self.before {
            return Err(Error::Invalid("history changed after review"));
        }
        let u = self.selected;
        let mut updated = journal.to_vec();
        if !self.repeat {
            updated.extend_from_slice(&u.index.to_be_bytes());
            updated.extend_from_slice(&u.digest);
        }
        Ok(updated)
    }

    /// Supply only the storage readback under the original lock, after
    /// checking that it matches the complete journal returned by reserve.
    pub fn sign(&self, back: &[u8], secret: &Word) -> Result<Vec<u8>, Error> {
        if keccak256(back) != self.committed {
            return Err(Error::Invalid("readback differs from reviewed reservation"));
        }
        let (state, u, already) = self.device.select(&self.tx, self.cancel, back)?;
        if !already || u != self.selected {
            return Err(Error::Invalid("reservation missing from readback"));
        }
        let d = &self.device;
        let mut readback = ReadBack {
            tree: &d.at,
            state: &state,
        };
        let record = keylog::record_sign(&mut readback, &d.at, self.nonce, (u.index % 2) as u8, &u.digest)
            .map_err(|_| Error::Invalid("readback refused"))?;
        d.ctx.sign_tree(&d.at.safe, &self.tx, d.tree, secret, &record)
    }
}

// Readback is never a substitute for a durable append.
struct ReadBack<'a> {
    tree: &'a TreeRef,
    state: &'a onetime::Tree,
}

impl KeyLogStore for ReadBack<'_> {
    type Error = ();

    fn find_use(&self, chain: u64, safe: &Address, root: &wots::Value, index: u64) -> Result<Option<Word>, ()> {
        if chain != self.tree.chain || safe != &self.tree.safe || root != &self.tree.root {
            return Err(());
        }
        Ok(onetime::used(&self.state.uses, index))
    }

    fn append_use(&mut self, _: &KeyUse) -> Result<(), ()> {
        Err(())
    }
}
