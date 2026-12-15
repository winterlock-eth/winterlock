//! Test-only D6 signer for the phone and board storage exercises. All secrets,
//! registrations and Safe transfers are fixed public fixtures. The two devices
//! have independent trees. No host-provided digest or secret is accepted here.

use winterlock_core::derive::erc8499;
use winterlock_core::flat_offline;
use winterlock_core::flat_owner::{self, Context, Word};
use winterlock_core::safe::SafeTx;
use winterlock_core::{Error, U256, wots};

const SAFE: [u8; 20] = [0x55; 20];
const START: u64 = 7;
const HEIGHT: u32 = 2;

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

fn refusal(e: Error) -> &'static str {
    match e {
        Error::Invalid(why) | Error::SelfCheck(why) => why,
        Error::NonceOutsideTree { .. } => "wrong nonce",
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

    fn device(&self) -> flat_offline::Device<'_> {
        flat_offline::Device::new(self.ctx, SAFE, START, &self.tree).unwrap()
    }

    pub fn registration(&self) -> Word {
        self.device().registration()
    }

    fn review(
        &self,
        live: Word,
        request: Request,
        journal: &[u8],
    ) -> Result<flat_offline::Review<'_>> {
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
        self.device()
            .review(live, START, tx, journal)
            .map_err(refusal)
    }

    pub fn reserve(&self, bytes: &[u8], live: Word, request: Request) -> Result<Vec<u8>> {
        self.review(live, request, bytes)?
            .reserve(bytes)
            .map_err(refusal)
    }

    pub fn sign(&self, back: &[u8], live: Word, request: Request) -> Result<Vec<u8>> {
        let reviewed = self.review(live, request, back)?;
        let envelope = reviewed.sign(back, &self.secret).map_err(refusal)?;
        // Independently verify the actual proof and path following the Safe header.
        let which = envelope[63];
        let vote = flat_owner::Vote::Transaction(reviewed.transaction());
        let digest = self.ctx.vote_digest(&SAFE, &vote, which).unwrap();
        let (sig, path) = envelope[480..].split_at(wots::SIG_BYTES);
        assert_eq!(
            wots::verify_root(&self.tree.seed, u64::from(which), &digest, sig, path),
            Some(self.tree.root)
        );
        Ok(envelope)
    }
}
