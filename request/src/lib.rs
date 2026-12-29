//! One signing request from the extension (docs/signer-protocol.md). Every digest is rebuilt here
//! from the request's contents. A request carries no digest, contract operation or ABI body.
//!
//! Every device that signs these requests uses this crate: the phone's app (android/rust) and the
//! board (hardware/board-signer). What a device stores, shows and signs with is its own.
#![no_std]
#![forbid(unsafe_code)]
#![allow(clippy::large_enum_variant)]

extern crate alloc;

pub mod tokens;
#[cfg(feature = "typed-data")]
pub mod typed_data;

use alloc::{borrow::ToOwned, string::String, vec, vec::Vec};
use winterlock_core::{
    U256,
    abi::{create2, word_address, word_u64},
    flat_owner::{Address, Context, Vote, Word},
    hex::{self, h20, h32},
    keccak::{keccak256, keccak256_parts},
    safe::{Operation, SafeTx, decode_tx, personal_hash},
};

pub const MAX_BYTES: usize = 24_576;
/// The extension names the latest block's time plus 3,600 seconds. The rest allows for clocks.
pub const DEADLINE_AHEAD: u64 = 4_200;
pub const MAX_PERSONAL: usize = 2_000;
/// The keys that one request can remove: as many proofs as fit the largest reply there was before.
/// No request asks one key for more signatures than this.
pub const MAX_REMOVED: u8 = 4;
const MAX_SITE: usize = 200;

/// The first device's payment key for the wallet's own Safe, at the first row of group 1.
pub const DEVICE: u128 = 1 << 64;
/// The first device's first payment key for a shared Safe.
pub const TEAM: u128 = DEVICE + 2;
pub const GUARDIAN: u128 = 2 << 64;
/// The payment key that the recovery words themselves make (ERC-8499's default key), for the
/// wallet's own Safe. No device's: any wallet that takes the words can derive it.
pub const WORDS: u128 = 3 << 64;

/// A wallet has at most this many paying devices. Each has a block of rows of its own, so that the
/// chain shows which keys are one device's.
pub const DEVICES: u128 = 16;
/// The distance between the first rows of two blocks.
const BLOCK: u128 = 1 << 32;
/// The rows in use in a block: one for the wallet's own Safe, one for a one-time tree, and the
/// rest for shared Safes. Few enough to read them all.
pub const BLOCK_ROWS: u128 = 32;

/// The number of the device that `row` belongs to, and the row's number in that device's block.
/// The rows' one rule. The number says nothing about what kind of device it is.
pub const fn device_row(row: u128) -> Option<(u8, u8)> {
    let Some(n) = row.checked_sub(DEVICE) else { return None };
    let (device, at) = (n / BLOCK, n % BLOCK);
    if device < DEVICES && at < BLOCK_ROWS { Some((device as u8, at as u8)) } else { None }
}

/// Whether `row` is for a payment key of the wallet's own Safe, which signs payments and messages.
pub const fn pays_own_safe(row: u128) -> bool {
    matches!(device_row(row), Some((_, 0)))
}

const ZERO: Word = [0; 32];
const NONE: Address = [0; 20];

// Fixed by contracts/flat-owner.json. The tests compare these pins with it.
const DEPLOYER: Address = h20("4e59b44847b379578588920cA78FbF26c0B4956C");
const SALT: Word = h32("810ebd654e6438d559a8c4ea2546fdc404b6982523aede8db34466b18120ee2e");
const PREFIX_HASH: Word = h32("69b57c648b4b0f72193aa54d53180d86dc8921c6694505ead14339993a91ab39");
const MANIFEST: &str = include_str!("../../contracts/flat-owner.json");

pub type Refusal = &'static str;
type Result<T> = core::result::Result<T, Refusal>;

const DAMAGED: Refusal = "This isn't a complete signer request.";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    LeanSphincsF,
    LeanSphincs,
    D6,
    /// leanSPHINCS:160-v1, standard profile. A payment key's type only. Its material is the
    /// Keccak-256 hash of the 40-byte public key, and its proof is that key and the signature.
    LeanSphincs160,
}

impl Profile {
    fn of(byte: u8) -> Result<Self> {
        match byte {
            1 => Ok(Self::LeanSphincsF),
            2 => Ok(Self::LeanSphincs),
            3 => Ok(Self::D6),
            4 => Ok(Self::LeanSphincs160),
            _ => Err("Unknown key type."),
        }
    }

    /// The number that stands for the key type in a request.
    pub const fn code(self) -> u8 {
        match self {
            Self::LeanSphincsF => 1,
            Self::LeanSphincs => 2,
            Self::D6 => 3,
            Self::LeanSphincs160 => 4,
        }
    }

    /// The key type of a manager, a successor or a guardian.
    fn reusable(byte: u8) -> Result<Self> {
        match Self::of(byte)? {
            Self::D6 => Err("A one-time key can't hold this role."),
            Self::LeanSphincs160 => Err("That key type is only for payment keys."),
            p => Ok(p),
        }
    }

    /// Whether a payment key can have this type, on the phone or on the computer.
    pub const fn pays(self) -> bool {
        matches!(self, Self::LeanSphincsF | Self::LeanSphincs160)
    }

    pub const fn id(self) -> Word {
        match self {
            Self::LeanSphincsF => {
                h32("42db16e8a5ead64e15f7b2101cef65931abc4c8a63e39b9cfd393a7e00c792c1")
            }
            Self::LeanSphincs => {
                h32("b2b1d08210a49d310e066a30f2bd10a0cd2dda24a4a2664bf8b0b0bc6eb6106f")
            }
            Self::D6 => h32("c777b4d3beb8e9a52b221b8b71e5926afbd69156442f9b5b25afdaae282d03e5"),
            // Fixed by contracts/flat-leansphincs-160.json, the same on every chain.
            Self::LeanSphincs160 => {
                h32("74243644039c4ae8ac0830a06dc0536f66f8ea3da79889af76133e445ec30eba")
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holder {
    /// The device that reads the request.
    Phone,
    Computer,
    Guardian,
    /// Another signing device, which made its key for an Enrol request. Only the person can tell
    /// that the key is that device's, by comparing it on both screens.
    OtherDevice,
    /// Nobody: the key is the recovery words' own, at the row WORDS.
    Words,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Head {
    pub digest: Word,
    pub epoch: u64,
    pub writes: u64,
}

/// What a row stores, as the contract encodes it. All zero removes the row's key.
type Key = [Word; 6];
const NO_KEY: Key = [ZERO; 6];

fn reusable_key(profile: Profile, material: Word, scope: &Address, rights: u8) -> Key {
    [profile.id(), material, word_address(scope), ZERO, ZERO, word_u64(rights.into())]
}

impl Head {
    /// The head after `key` is written at `row` (FlatOwner._advance).
    fn after(&self, row: u128, key: &Key) -> Result<Self> {
        let place = [
            keccak256(b"Winterlock.write.v1"),
            self.digest,
            word_u64(self.epoch),
            word_u64(self.writes),
            U256::from_u128(row).0,
        ];
        let digest = keccak256_parts(&[place.as_flattened(), key.as_flattened()]);
        Ok(Self { digest, epoch: self.epoch, writes: self.writes.checked_add(1).ok_or(DAMAGED)? })
    }
}

/// The signing context, as the computer claims it, and the key that must sign.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Authority {
    pub plan: Word,
    pub stamp: Word,
    pub profile: Profile,
    pub key: Word,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Grant {
    pub holder: Holder,
    pub profile: Profile,
    pub row: u128,
    pub head: Head,
    pub retire: bool,
    /// The manager also allows the key's type on this network, in the same reply: the member
    /// takes no key of a type it doesn't allow, and a new member allows only its manager's.
    pub allow: bool,
    /// The words' own payment key is registered in the same reply, on this head of its group.
    pub words: Option<Head>,
    /// What the member stores for the key: the public key, or its hash for the 160 type. Zero
    /// until the phone has made its key.
    pub material: Word,
    pub scope: Address,
    pub rights: u8,
}

impl Grant {
    /// The head the grant writes on: empty in the next epoch after a retirement.
    pub fn effective(&self) -> Result<Head> {
        if !self.retire {
            return Ok(self.head);
        }
        let epoch = self.head.epoch.checked_add(1).ok_or(DAMAGED)?;
        Ok(Head { digest: ZERO, epoch, writes: 0 })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Successor {
    pub head: Head,
    pub era: u64,
    pub profile: Profile,
    pub material: Word,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Management {
    Grant(Grant),
    /// A payment key made here, on a device without the wallet's words, with its possession proof.
    /// The manager grants the key elsewhere, with a Grant that names it.
    Enrol(Grant),
    /// Remove the payment keys at these rows, all of one device. The statements bind the rows and
    /// the head and not the keys: which key is at a row is what the computer says.
    Remove { head: Head, keys: Vec<(u128, Word)> },
    Configure { profile: Profile, enable: bool },
    /// New words. Their own payment key replaces the old words' one, on the head `words` of its
    /// group: that key is in another group than the manager's, so the change alone would leave it.
    Rotate { head: Head, profile: Profile, words: Head, safe: Address },
    Retire { group: u64, epoch: u64 },
    Possess { head: Head, profile: Profile, material: Word },
    Release(Successor),
    Accept(Successor),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Content {
    Transaction(SafeTx),
    Personal(Vec<u8>),
    #[cfg(feature = "typed-data")]
    Typed(typed_data::Reviewed),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    Management { by: Authority, action: Management, deadline: u64 },
    Vote { plan: Word, row: u128, stamp: Word, safe: Address, site: String, content: Content },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub kind: u8,
    pub chain: u64,
    pub genesis: Word,
    pub owner: Address,
    /// The wallet's own Safe. None on a local chain, whose proxy code is compiled there.
    pub own_safe: Option<Address>,
    pub hash: Word,
    pub body: Body,
}

/// The key that signs a statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum By {
    /// The key that the request names as its signer.
    Signer,
    /// The key made for the request: a payment key, or the next manager.
    Made,
    /// The payment key of the wallet's words, or of its new words in a change of them.
    Words,
}

/// One statement to record and sign. `op` is the contract's operation number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub by: By,
    pub context: Context,
    pub op: u8,
    pub body: Vec<u8>,
    pub digest: Word,
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(n).ok_or(DAMAGED)?;
        self.0 = tail;
        Ok(head)
    }
    fn fixed<const N: usize>(&mut self) -> Result<[u8; N]> {
        Ok(self.take(N)?.try_into().unwrap())
    }
    fn byte(&mut self) -> Result<u8> {
        Ok(self.fixed::<1>()?[0])
    }
    fn flag(&mut self) -> Result<bool> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(DAMAGED),
        }
    }
    fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_be_bytes(self.fixed()?))
    }
    fn nonzero(&mut self) -> Result<Word> {
        self.fixed().and_then(|w| if w == ZERO { Err(DAMAGED) } else { Ok(w) })
    }
    fn head(&mut self) -> Result<Head> {
        let h = Head { digest: self.fixed()?, epoch: self.u64()?, writes: self.u64()? };
        // Nothing was written in this epoch exactly when there is no digest.
        if (h.digest == ZERO) != (h.writes == 0) {
            return Err(DAMAGED);
        }
        Ok(h)
    }
    fn bytes(&mut self) -> Result<&'a [u8]> {
        let n = u32::from_be_bytes(self.fixed()?);
        self.take(n as usize)
    }
    fn text(&mut self) -> Result<&'a str> {
        let n = u16::from_be_bytes(self.fixed()?);
        core::str::from_utf8(self.take(n.into())?).map_err(|_| DAMAGED)
    }
}

/// The networks of every wallet: Sepolia, Arbitrum Sepolia and Base Sepolia.
pub const NETWORKS: [u64; 3] = [11_155_111, 421_614, 84_532];

fn supported(chain: u64) -> bool {
    NETWORKS.contains(&chain) || local(chain)
}

const fn local(chain: u64) -> bool {
    cfg!(feature = "local-chains") && matches!(chain, 31_337 | 31_338)
}

/// The member that the genesis key creates, at the same address on every chain.
pub fn member(genesis: &Word) -> Result<Address> {
    // The pinned init code is about 17 KiB. Read it from the compiled-in manifest.
    let prefix = MANIFEST
        .split_once("\"initCodePrefix\": \"0x")
        .and_then(|(_, s)| s.split_once('"'))
        .and_then(|(code, _)| hex::decode(code))
        .filter(|code| keccak256(code) == PREFIX_HASH)
        .ok_or("This app was built with an unexpected deployment.")?;
    Ok(create2(&DEPLOYER, &SALT, &keccak256_parts(&[&prefix, genesis])))
}

/// The same SafeL2 1.4.1 factory, singleton, fallback and salt as app/src/lib/solo.ts.
/// Derived offline, so a request cannot silently name another Safe.
pub fn solo_safe(owner: &Address) -> Address {
    const FACTORY: Address = h20("4e1DCf7AD4e460CfD30791CCC4F9c8a4f820ec67");
    const HANDLER: Address = h20("fd0732Dc9E303f09fCEf3a7388Ad10A83459Ec99");
    // keccak256(proxyCreationCode() || word_address(SAFE_141.singletonL2))
    const INIT: Word = h32("e298282cefe913ab5d282047161268a8222e4bd4ed106300c547894bbefd31ee");
    // Safe.setup([owner], 1, address(0), "", HANDLER, address(0), 0, address(0))
    let setup = keccak256_parts(&[
        &[0xb6, 0x3e, 0x80, 0x0d],
        &word_u64(8 * 32),
        &word_u64(1),
        &[0; 32],
        &word_u64(10 * 32),
        &word_address(&HANDLER),
        &[0; 32 * 3],
        &word_u64(1),
        &word_address(owner),
        &[0; 32],
    ]);
    let salt = keccak256_parts(&[&setup, &keccak256(b"winterlock.solo-safe.v1")]);
    create2(&FACTORY, &salt, &INIT)
}

impl Request {
    /// Read a request and refuse what no signing device signs. `now` is the device's clock in Unix
    /// seconds and bounds a management deadline. A device without a clock passes None. It then
    /// reads votes, which have no deadline, and Enrol, whose deadline it has to show: the manager
    /// signs the same one, and checks it.
    pub fn parse(bytes: &[u8], now: Option<u64>) -> Result<Self> {
        if bytes.len() > MAX_BYTES {
            return Err("This request is too large for this device.");
        }
        let mut r = Reader(bytes);
        if r.take(4)? != b"WLQ1" {
            return Err("This isn't a signer request, or it needs a newer app.");
        }
        let kind = r.byte()?;
        let chain = r.u64()?;
        if !supported(chain) {
            return Err("This app doesn't sign for that network.");
        }
        let genesis = r.nonzero()?;
        let owner = member(&genesis)?;
        let own_safe = (!local(chain)).then(|| solo_safe(&owner));
        let place = Place {
            #[cfg(feature = "typed-data")]
            chain,
            owner,
            own_safe,
        };
        let body = match kind {
            0x01..=0x07 | 0x09 | 0x0a => management(kind, &mut r, &place, now)?,
            0x10..=0x12 => vote(kind, &mut r, &place)?,
            _ => return Err("This request needs a newer app."),
        };
        if !r.0.is_empty() {
            return Err(DAMAGED);
        }
        Ok(Self { kind, chain, genesis, owner, own_safe, hash: keccak256(bytes), body })
    }

    fn context(&self, plan: Word, row: u128, stamp: Word) -> Context {
        Context { chain: self.chain, owner: self.owner, plan, row, stamp }
    }

    /// Whether the request registers the payment key of the wallet's words, or of its new words.
    pub fn registers_words(&self) -> bool {
        matches!(
            &self.body,
            Body::Management {
                action: Management::Rotate { .. }
                    | Management::Grant(Grant { holder: Holder::Words, .. } | Grant { words: Some(_), .. }),
                ..
            }
        )
    }

    /// The statements in the order of the reply's proofs. `made` is the public key this phone made
    /// for the request: a payment key, or the next manager. `words` is the material of the words'
    /// own payment key, given exactly when the request registers it.
    pub fn statements(&self, made: Option<Word>, words: Option<Word>) -> Result<Vec<Statement>> {
        let (by, action, deadline) = match &self.body {
            Body::Vote { .. } => return Err("A vote has its own digest."),
            Body::Management { by, action, deadline } => (by, action, *deadline),
        };
        let needs = matches!(
            action,
            Management::Rotate { .. } | Management::Enrol(_) | Management::Grant(Grant { holder: Holder::Phone, .. })
        );
        let used = |key: Option<Word>| key.is_some_and(|k| k == ZERO || k == by.key || k == self.genesis);
        if needs != made.is_some()
            || self.registers_words() != words.is_some()
            || used(made)
            || used(words)
            || (made.is_some() && made == words)
        {
            return Err("The key for this request is missing or already in use.");
        }
        let end = word_u64(deadline);
        let edit = |row, head: &Head, key: &Key| {
            let place = [U256::from_u128(row).0, head.digest, word_u64(head.epoch), word_u64(head.writes)];
            [place.as_flattened(), key.as_flattened(), &end].concat()
        };
        let reset = |s: &Successor| {
            [
                s.head.digest,
                word_u64(s.head.epoch),
                word_u64(s.head.writes),
                word_u64(s.era),
                ZERO,
                s.profile.id(),
                s.material,
                end,
            ]
            .concat()
        };
        let row = if matches!(action, Management::Release(_) | Management::Accept(_)) { GUARDIAN } else { 0 };
        let context = self.context(by.plan, row, by.stamp);
        // The words' own payment key: the manager's grant, then the key's possession.
        let words_key = |head: &Head, safe: &Address, manager: By, context: Context| {
            // Payments of the wallet's own Safe, and no messages.
            let body = edit(WORDS, head, &reusable_key(Profile::LeanSphincs160, words.unwrap(), safe, 8));
            [(manager, context, 1, body.clone()), (By::Words, context, 2, body)]
        };
        let one = |op: u8, body: Vec<u8>| vec![(By::Signer, context, op, body)];
        let parts: Vec<(By, Context, u8, Vec<u8>)> = match action {
            Management::Grant(g) => {
                let mut out = if g.holder == Holder::Words {
                    words_key(&g.head, &g.scope, By::Signer, context).to_vec()
                } else {
                    let material = made.unwrap_or(g.material);
                    let body = edit(g.row, &g.effective()?, &reusable_key(g.profile, material, &g.scope, g.rights));
                    let mut out = one(1, body.clone());
                    if g.holder == Holder::Phone {
                        out.push((By::Made, context, 2, body));
                    }
                    out
                };
                if g.retire {
                    let group = (g.row >> 64) as u64;
                    out.push((By::Signer, context, 3, [word_u64(group), word_u64(g.head.epoch), end].concat()));
                }
                if g.allow {
                    // What kind 02 signs to allow a type, under the grant's deadline.
                    out.push((By::Signer, context, 0, [g.profile.id(), word_u64(1), end].concat()));
                }
                if let Some(head) = &g.words {
                    out.extend(words_key(head, &g.scope, By::Signer, context));
                }
                out
            }
            Management::Enrol(g) => {
                vec![(By::Made, context, 2, edit(g.row, &g.head, &reusable_key(g.profile, made.unwrap(), &g.scope, g.rights)))]
            }
            Management::Remove { head, keys } => {
                let mut head = *head;
                let mut out = Vec::new();
                for (row, _) in keys {
                    out.push((By::Signer, context, 1, edit(*row, &head, &NO_KEY)));
                    head = head.after(*row, &NO_KEY)?;
                }
                out
            }
            Management::Configure { profile, enable } => {
                one(0, [profile.id(), word_u64(*enable as u64), end].concat())
            }
            Management::Rotate { head, profile, words, safe } => {
                let key = reusable_key(*profile, made.unwrap(), &NONE, 3);
                let body = edit(0, head, &key);
                let mut out = one(1, body.clone());
                out.push((By::Made, context, 2, body));
                // The new manager signs for its words' key, under the stamp that the change writes.
                // Anyone can send the change alone, and that ends every proof by the old manager.
                let stamp = self.written(by, 0, &head.after(0, &key)?, *profile)?;
                out.extend(words_key(words, safe, By::Made, self.context(by.plan, 0, stamp)));
                out
            }
            Management::Retire { group, epoch } => one(3, [word_u64(*group), word_u64(*epoch), end].concat()),
            Management::Possess { head, profile, material } => {
                one(2, edit(GUARDIAN, head, &reusable_key(*profile, *material, &NONE, 32)))
            }
            Management::Release(s) => one(4, reset(s)),
            Management::Accept(s) => one(5, reset(s)),
        };
        parts
            .into_iter()
            .map(|(by, context, op, body)| {
                let digest = context.operation_digest(op, &body).map_err(|_| DAMAGED)?;
                Ok(Statement { by, context, op, body, digest })
            })
            .collect()
    }

    /// The key that a Grant or an Enrol request is about, and the manager it names.
    fn key(&self) -> Result<(&Authority, &Grant)> {
        match &self.body {
            Body::Management { by, action: Management::Grant(g) | Management::Enrol(g), .. } => Ok((by, g)),
            _ => Err("Only a grant registers a payment key."),
        }
    }

    /// What identifies a key that a device made for a request, so that it finds the key again:
    /// everything about the grant except its deadline, whether the retirement is still due and
    /// whether the key's type is still to be allowed.
    pub fn place(&self) -> Result<Word> {
        let (by, g) = self.key()?;
        let head = g.effective()?;
        // The first key type isn't named, so that the keys an earlier version made keep their place.
        let code = [g.profile.code()];
        let named: &[u8] = if g.profile == Profile::LeanSphincsF { &[] } else { &code };
        Ok(keccak256_parts(&[
            b"Winterlock.phone.key.v1",
            &self.chain.to_be_bytes(),
            &self.owner,
            &by.plan,
            &by.stamp,
            &g.row.to_be_bytes(),
            &g.scope,
            &[g.rights],
            &head.digest,
            &head.epoch.to_be_bytes(),
            &head.writes.to_be_bytes(),
            named,
        ]))
    }

    /// The registration that a grant to `material` writes. A vote must name exactly this stamp.
    pub fn registration(&self, material: Word) -> Result<Word> {
        let (by, g) = self.key()?;
        let head = g.effective()?.after(g.row, &reusable_key(g.profile, material, &g.scope, g.rights))?;
        self.written(by, g.row, &head, g.profile)
    }

    /// The stamp of a key of type `profile` that `by` writes at `row`, which leaves `head`.
    fn written(&self, by: &Authority, row: u128, head: &Head, profile: Profile) -> Result<Word> {
        let hash = |words: &[Word]| keccak256(words.as_flattened());
        let fact = |role, profile: Profile| {
            hash(&[keccak256(b"Winterlock.fact.v1"), word_u64(role), profile.id()])
        };
        let domain = self.context(by.plan, 0, by.stamp).domain();
        let placement =
            hash(&[domain, U256::from_u128(row).0, head.digest, word_u64(head.epoch), word_u64(head.writes)]);
        Ok(hash(&[
            keccak256(b"Winterlock.registration.v1"),
            by.stamp,
            placement,
            fact(1, by.profile),
            fact(2, profile),
        ]))
    }

    /// The digest a payment key signs for a vote, and the context it signs in.
    pub fn vote_digest(&self) -> Result<(Context, Word)> {
        let Body::Vote { plan, row, stamp, safe, content, .. } = &self.body else {
            return Err("This request isn't a vote.");
        };
        let context = self.context(*plan, *row, *stamp);
        let message;
        let vote = match content {
            Content::Transaction(tx) => Vote::Transaction(tx),
            Content::Personal(text) => {
                message = personal_hash(text);
                Vote::Message(&message)
            }
            #[cfg(feature = "typed-data")]
            Content::Typed(t) => Vote::Message(&t.hash),
        };
        let digest = context.vote_digest(safe, &vote, 0).map_err(|_| DAMAGED)?;
        Ok((context, digest))
    }

    /// The reply around proofs of this request's statements.
    pub fn reply(&self, body: &[&[u8]]) -> Vec<u8> {
        let mut out = [b"WLA1".as_slice(), &[self.kind], &self.hash].concat();
        for part in body {
            out.extend_from_slice(part);
        }
        out
    }
}

struct Place {
    #[cfg(feature = "typed-data")]
    chain: u64,
    owner: Address,
    own_safe: Option<Address>,
}

impl Place {
    fn is_own(&self, safe: &Address) -> bool {
        // A lab build learns its own Safe from the request, on local chains only.
        self.own_safe.is_none_or(|own| own == *safe)
    }

    fn check_own(&self, safe: &Address) -> Result<()> {
        if *safe == NONE || *safe == self.owner {
            return Err("Invalid Safe address.");
        }
        if !self.is_own(safe) {
            return Err("That address isn't this wallet's own Safe.");
        }
        Ok(())
    }

    fn check_scope(&self, row: u128, safe: &Address) -> Result<()> {
        if *safe == NONE || *safe == self.owner {
            return Err("Invalid Safe address.");
        }
        match device_row(row) {
            Some((_, 0)) => self.check_own(safe),
            // Row 1 belongs to the device's one-time tree.
            None | Some((_, 1)) => Err("That place in the signer isn't for a payment key."),
            Some(_) if self.own_safe.is_some_and(|own| own == *safe) => {
                Err("This wallet's own Safe has a different payment key.")
            }
            Some(_) => Ok(()),
        }
    }

    /// The rules for a payment key, whoever holds it and whoever reads the request.
    fn check_payment_key(&self, g: &Grant) -> Result<()> {
        self.check_scope(g.row, &g.scope)?;
        if !g.profile.pays() {
            return Err("A payment key can't have that key type.");
        }
        if g.rights != if pays_own_safe(g.row) { 24 } else { 8 } {
            return Err("These rights don't fit a payment key.");
        }
        Ok(())
    }
}

fn management(kind: u8, r: &mut Reader<'_>, place: &Place, now: Option<u64>) -> Result<Body> {
    let by = Authority {
        plan: r.nonzero()?,
        stamp: r.nonzero()?,
        profile: Profile::reusable(r.byte()?)?,
        key: r.nonzero()?,
    };
    let successor = |r: &mut Reader<'_>| -> Result<Successor> {
        let s = Successor {
            head: r.head()?,
            era: r.u64()?,
            profile: Profile::reusable(r.byte()?)?,
            material: r.nonzero()?,
        };
        if s.era < 2 {
            return Err(DAMAGED);
        }
        Ok(s)
    };
    let action = match kind {
        0x01 => {
            let holder = match r.byte()? {
                0 => Holder::Phone,
                1 => Holder::Computer,
                2 => Holder::Guardian,
                3 => Holder::OtherDevice,
                4 => Holder::Words,
                _ => return Err(DAMAGED),
            };
            let (profile, row, head) = (Profile::of(r.byte()?)?, u128::from_be_bytes(r.fixed()?), r.head()?);
            // One byte: 1 retires the group first, 2 allows the key's type first, and 4 registers
            // the words' own payment key too. 4 is alone, so that every reply fits a message's
            // MAX_BYTES.
            let flags = r.byte()?;
            if flags > 4 {
                return Err(DAMAGED);
            }
            let mut g = Grant {
                holder,
                profile,
                row,
                head,
                retire: flags & 1 != 0,
                allow: flags & 2 != 0,
                words: None,
                material: r.fixed()?,
                scope: r.fixed()?,
                rights: r.byte()?,
            };
            if flags & 4 != 0 {
                g.words = Some(r.head()?);
            }
            if matches!(holder, Holder::Phone | Holder::Words) != (g.material == ZERO) || g.material == by.key {
                return Err("The key in this request doesn't match who should hold it.");
            }
            if holder == Holder::Guardian {
                Profile::reusable(g.profile.code())?;
                if g.row != GUARDIAN || g.rights != 32 || g.scope != NONE || flags != 0 {
                    return Err("A guardian can only get the right to recover.");
                }
            } else if holder == Holder::Words {
                if g.row != WORDS || g.profile != Profile::LeanSphincs160 || g.rights != 8 || flags & !2 != 0 {
                    return Err("The recovery words' payment key can only pay from this wallet's own Safe.");
                }
                place.check_own(&g.scope)?;
            } else {
                place.check_payment_key(&g)?;
                if g.allow && g.profile == by.profile {
                    return Err("The wallet's own key type is always allowed.");
                }
                // The retirement ends every device's keys, so nothing that adds one may ask for it.
                if g.retire && g.row != DEVICE {
                    return Err("Only a new first key for this wallet's own Safe can replace the old ones.");
                }
                if g.words.is_some() && !pays_own_safe(g.row) {
                    return Err("The recovery words' payment key comes only with a key for this wallet's own Safe.");
                }
            }
            Management::Grant(g)
        }
        0x02 => {
            let (profile, enable) = (Profile::of(r.byte()?)?, r.flag()?);
            if !enable && profile == by.profile {
                return Err("Turning off the manager's own key type would lock the wallet.");
            }
            Management::Configure { profile, enable }
        }
        0x03 => {
            let (head, profile) = (r.head()?, Profile::reusable(r.byte()?)?);
            let (words, safe) = (r.head()?, r.fixed()?);
            place.check_own(&safe)?;
            Management::Rotate { head, profile, words, safe }
        }
        0x04 => {
            let (group, epoch) = (r.u64()?, r.u64()?);
            if !matches!(group, 1 | 2) {
                return Err("Only payment keys or a guardian can be retired.");
            }
            Management::Retire { group, epoch }
        }
        0x05 => {
            let (head, profile) = (r.head()?, Profile::reusable(r.byte()?)?);
            let material = r.nonzero()?;
            if material == by.key {
                return Err("The guardian needs a key of its own.");
            }
            Management::Possess { head, profile, material }
        }
        0x06 => {
            let s = successor(r)?;
            if s.material == by.key {
                return Err("The successor needs a key of its own.");
            }
            Management::Release(s)
        }
        0x09 => {
            let g = Grant {
                holder: Holder::Phone,
                profile: Profile::of(r.byte()?)?,
                row: u128::from_be_bytes(r.fixed()?),
                head: r.head()?,
                retire: false,
                allow: false,
                words: None,
                material: ZERO,
                scope: r.fixed()?,
                rights: r.byte()?,
            };
            place.check_payment_key(&g)?;
            Management::Enrol(g)
        }
        0x0a => {
            let (head, count) = (r.head()?, r.byte()?);
            // Each key was written once, so a head with fewer writes can't be the chain's.
            if count == 0 || count > MAX_REMOVED || head.writes < count.into() {
                return Err(DAMAGED);
            }
            let mut keys: Vec<(u128, Word)> = Vec::new();
            for _ in 0..count {
                let (row, material) = (u128::from_be_bytes(r.fixed()?), r.nonzero()?);
                let (device, _) = device_row(row).ok_or("Only payment keys can be removed.")?;
                // The key for the wallet's own Safe comes first in a block, and so in a request.
                if keys.last().is_some_and(|(before, _)| {
                    row <= *before || device_row(*before).is_none_or(|(other, _)| other != device)
                }) {
                    return Err("One request removes the keys of one device, in the order of their places.");
                }
                if material == by.key {
                    return Err("The key in this request isn't a payment key.");
                }
                keys.push((row, material));
            }
            Management::Remove { head, keys }
        }
        _ => {
            let s = successor(r)?;
            if s.material != by.key || s.profile != by.profile {
                return Err("Only the successor can accept.");
            }
            Management::Accept(s)
        }
    };
    let deadline = r.u64()?;
    let Some(now) = now else {
        // The possession proof counts only with the manager's grant for the same deadline.
        return if matches!(action, Management::Enrol(_)) {
            Ok(Body::Management { by, action, deadline })
        } else {
            Err("This device has no clock, so it can't approve that.")
        };
    };
    if deadline <= now {
        return Err("This request has expired. Make a new one, or check this device's clock.");
    }
    if deadline > now.saturating_add(DEADLINE_AHEAD) {
        return Err("This request's deadline is too far ahead. Check this device's clock.");
    }
    Ok(Body::Management { by, action, deadline })
}

fn vote(kind: u8, r: &mut Reader<'_>, place: &Place) -> Result<Body> {
    let plan = r.nonzero()?;
    let row = u128::from_be_bytes(r.fixed()?);
    let stamp = r.nonzero()?;
    let safe = r.fixed()?;
    let site = r.text()?.to_owned();
    if site.len() > MAX_SITE {
        return Err("The site's name is too long.");
    }
    place.check_scope(row, &safe)?;
    if kind != 0x10 && !pays_own_safe(row) {
        return Err("A shared Safe's payment key doesn't sign messages.");
    }
    let bytes = r.bytes()?;
    let content = match kind {
        0x10 => {
            let tx = decode_tx(bytes).map_err(|_| DAMAGED)?;
            check_transaction(&tx, &place.owner, &safe)?;
            Content::Transaction(tx)
        }
        0x11 => {
            if bytes.is_empty() || bytes.len() > MAX_PERSONAL || bytes.len() == 32 {
                return Err("This message is empty, too long, or looks like a hash.");
            }
            Content::Personal(bytes.to_vec())
        }
        #[cfg(feature = "typed-data")]
        _ => Content::Typed(typed_data::review(bytes, place.chain, &[safe, place.owner])?),
        #[cfg(not(feature = "typed-data"))]
        _ => return Err("This device can't show typed data, so it doesn't sign it."),
    };
    Ok(Body::Vote { plan, row, stamp, safe, site, content })
}

/// A zero-value call from the Safe to itself uses up a nonce and does nothing else.
pub fn is_cancel(tx: &SafeTx, safe: &Address) -> bool {
    tx.to == *safe && tx.value.is_zero() && tx.data.is_empty() && tx.operation == Operation::Call
}

/// The recipient and amount of exactly transfer(address,uint256).
pub fn token_transfer(tx: &SafeTx) -> Option<(Address, U256)> {
    let words = tx.data.strip_prefix(&[0xa9, 0x05, 0x9c, 0xbb])?;
    if words.len() != 64 || words[..12] != [0; 12] {
        return None;
    }
    let amount = U256::from_be_bytes(words[32..].try_into().unwrap());
    Some((words[12..32].try_into().unwrap(), amount))
}

pub fn check_transaction(tx: &SafeTx, owner: &Address, safe: &Address) -> Result<()> {
    if tx.operation != Operation::Call {
        return Err("This would run another contract's code as the Safe. This device never signs that.");
    }
    let cancel = is_cancel(tx, safe);
    if tx.to == *safe && !cancel {
        return Err("A call to the Safe itself could change who controls it.");
    }
    if tx.to == NONE || tx.to == *owner {
        return Err("This address can't be paid or called.");
    }
    if !cancel && tx.value.is_zero() && tx.data.is_empty() {
        return Err("This payment has no amount.");
    }
    if tx.data.starts_with(&[0xa9, 0x05, 0x9c, 0xbb]) {
        let (to, amount) = token_transfer(tx).ok_or("This token transfer is malformed.")?;
        if !tx.value.is_zero() || amount.is_zero() {
            return Err("This token transfer has no amount, or has ETH attached.");
        }
        if [NONE, *safe, *owner, tx.to].contains(&to) {
            return Err("This address can't receive the tokens.");
        }
    }
    if tx.nonce.to_u64().is_none() {
        return Err(DAMAGED);
    }
    if tx.gas_price.is_zero() {
        let unused = tx.safe_tx_gas.is_zero() && tx.base_gas.is_zero();
        if !unused || tx.gas_token != NONE || tx.refund_receiver != NONE {
            return Err("This payment names a fee that isn't paid.");
        }
    } else if tx.gas_price != U256::from_u128(1)
        || tx.gas_token != NONE
        || [NONE, *safe, *owner].contains(&tx.refund_receiver)
        || refund(tx).is_none()
    {
        return Err("This device signs only an ETH network fee with a named receiver.");
    }
    Ok(())
}

/// The refund at the gas limit, in wei. The Safe counts its overhead around the call as well.
pub fn refund(tx: &SafeTx) -> Option<U256> {
    let gas = tx.safe_tx_gas.to_u64()?.checked_add(tx.base_gas.to_u64()?)?;
    Some(U256::from_u128(u128::from(gas) * u128::from(tx.gas_price.to_u64()?)))
}
