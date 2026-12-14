//! Test-only D6 signer for the phone and board storage exercises. All secrets,
//! registrations and Safe transfers are fixed public fixtures. The two devices
//! have independent trees. No host-provided digest or secret is accepted here.

use winterlock_core::derive::erc8499;
use winterlock_core::flat_owner::{self, Context, Word};
use winterlock_core::keccak::keccak256_parts;
use winterlock_core::keylog::{self, KeyLogStore, KeyUse, TreeRef, onetime};
use winterlock_core::safe::SafeTx;
use winterlock_core::{U256, wots};

const SAFE: [u8; 20] = [0x55; 20];
const START: u64 = 7;
const HEIGHT: u32 = 2;
pub const HEADER: usize = 32;
pub const USE: usize = 8 + 32;

#[derive(Clone, Copy)]
pub enum Request {
    Pay(u64),
    Cancel,
}

pub struct Device {
    ctx: Context,
    tree: wots::Tree,
    secret: Word,
}

type Result<T> = std::result::Result<T, &'static str>;

// Sign only from a prior committed reservation. A readback cannot itself write.
struct ReadBack<'a> {
    tree: &'a TreeRef,
    state: &'a onetime::Tree,
}

impl KeyLogStore for ReadBack<'_> {
    type Error = ();
    fn find_use(
        &self,
        chain: u64,
        safe: &[u8; 20],
        root: &wots::Value,
        index: u64,
    ) -> std::result::Result<Option<Word>, ()> {
        if chain != self.tree.chain || safe != &self.tree.safe || root != &self.tree.root {
            return Err(());
        }
        Ok(onetime::used(&self.state.uses, index))
    }

    fn append_use(&mut self, _: &KeyUse) -> std::result::Result<(), ()> {
        Err(())
    }
}

impl Device {
    pub fn fixture(device: u8, instance: u8) -> Self {
        let issuer = Context {
            chain: 31337,
            owner: [0x11; 20],
            plan: [0x22; 32],
            row: 0,
            stamp: [0x33; 32],
        };
        let row = (1u128 << 64) + 1;
        let root = erc8499::device_root(&[device; 32]);
        let (seed, secret) =
            flat_owner::tree_seeds(&root, &issuer, row, &SAFE, START, HEIGHT, &[instance; 32])
                .unwrap();
        let tree = wots::Tree::create(&seed, &secret, HEIGHT, &wots::Prf::SIGNER).unwrap();
        let ctx = Context {
            stamp: [instance; 32],
            row,
            ..issuer
        };
        Self { ctx, tree, secret }
    }

    // The test supplies the expected live registration. No offline device can
    // learn revocation or authenticate the current Safe nonce from storage alone.
    pub fn registration(&self) -> Word {
        keccak256_parts(&[
            &self.ctx.domain(),
            &self.ctx.row.to_be_bytes(),
            &self.ctx.stamp,
            &SAFE,
            &flat_owner::tree_material(&self.tree),
        ])
    }

    fn select(
        &self,
        bytes: &[u8],
        live: Word,
        request: Request,
    ) -> Result<(onetime::Tree, SafeTx, onetime::Use, bool)> {
        if live != self.registration() || !bytes.starts_with(&live) {
            return Err("wrong live registration or local device");
        }
        let mut state = onetime::Tree::new(START, keylog::capacity(HEIGHT).unwrap()).unwrap();
        let (records, tail) = bytes[HEADER..].as_chunks::<USE>();
        if !tail.is_empty() {
            return Err("incomplete record");
        }
        for r in records {
            let index = u64::from_be_bytes(r[..8].try_into().unwrap());
            let digest = r[8..].try_into().unwrap();
            onetime::read(&mut state, &onetime::Use { index, digest })
                .map_err(|_| "damaged history")?;
        }
        let (to, amount) = match request {
            Request::Pay(amount) => ([0x77; 20], amount),
            Request::Cancel => (SAFE, 0),
        };
        let tx = SafeTx {
            nonce: U256::from_u64(START),
            to,
            value: U256::from_u64(amount),
            ..Default::default()
        };
        let (u, already) = self
            .ctx
            .tree_use(&SAFE, &tx, &state)
            .map_err(|_| "invalid tree use")?;
        if u.index % 2 == 1 && !matches!(request, Request::Cancel) {
            return Err("second leaf reserved for cancellation");
        }
        Ok((state, tx, u, already))
    }

    pub fn reserve(&self, bytes: &[u8], live: Word, request: Request) -> Result<Vec<u8>> {
        let (_, _, u, already) = self.select(bytes, live, request)?;
        let mut updated = bytes.to_vec();
        if !already {
            updated.extend_from_slice(&u.index.to_be_bytes());
            updated.extend_from_slice(&u.digest);
        }
        Ok(updated)
    }

    pub fn sign(&self, back: &[u8], live: Word, request: Request) -> Result<Vec<u8>> {
        let (state, tx, u, already) = self.select(back, live, request)?;
        if !already {
            return Err("reservation missing from readback");
        }
        let tree = TreeRef {
            chain: self.ctx.chain,
            safe: SAFE,
            root: self.tree.root,
            start: START,
            height: HEIGHT,
        };
        let mut readback = ReadBack {
            tree: &tree,
            state: &state,
        };
        let record =
            keylog::record_sign(&mut readback, &tree, START, (u.index % 2) as u8, &u.digest)
                .map_err(|_| "readback refused")?;
        let envelope = self
            .ctx
            .sign_tree(&SAFE, &tx, &self.tree, &self.secret, &record)
            .map_err(|_| "signing refused")?;
        // Check the actual WOTS proof and path following the Safe header and D6 opening.
        let (sig, path) = envelope[480..].split_at(wots::SIG_BYTES);
        assert_eq!(
            wots::verify_root(&self.tree.seed, u.index, &u.digest, sig, path),
            Some(self.tree.root)
        );
        Ok(envelope)
    }
}
