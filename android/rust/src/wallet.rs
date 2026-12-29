//! The phone's wallet as one sealed state: for each set of recovery words the wallet has had, the
//! manager's public key and the signing logs of the words' two keys, and every payment key with its
//! registration and log. A guardian's phone holds
//! one guardian key instead, and no wallet. Kotlin seals each new state and reads it back before
//! it asks for a signature. The recovery words never enter the state.
//!
//! The words make two keys by ERC-8499 (slip28.rs in the core): the manager, a leanSPHINCS-f key,
//! and the ERC's default key, a leanSPHINCS:160-v1 key that the member registers for payments. The
//! phone signs with the second only to prove its possession.
//!
//! A payment key that the phone makes has the type its grant names, one of these two. A guardian's
//! key is leanSPHINCS-f.
//!
//! review() shows a request. reserve() records its digests and makes a payment key if the request
//! needs one. sign() signs only digests that the state it is given already records.
use crate::{
    InputError, checksummed,
    companion_transfer::{TransferReview, transfer},
    request::{Authority, Body, By, Content, Grant, Holder, MAX_REMOVED, Management, NETWORKS, Profile, Request, device_row, member, pays_own_safe, solo_safe},
};
use std::sync::{Arc, OnceLock};
use winterlock_core::{
    derive::{STATELESS_F_B, erc8499::{self, Derivation}},
    flat_owner::{Address, Word},
    hex,
    leansphincs_f::{DEFAULT_KEPT_LEVEL, Key},
    leansphincs160::{self, check_code, key_material},
    leansphincs160_budget::{self, Step},
    safe::Account,
    slip28,
    stateless::{
        DEVICE_KEY_BUDGET,
        budget::{Budget, Decision, decide, read},
        stateless_sign,
    },
};

const MAGIC: &[u8; 4] = b"WLP4";
/// The formats of the test versions before. Their wallets are members of an earlier contract, and
/// their words made another manager key, so nothing in them is of use here.
const EARLIER: [&[u8; 4]; 3] = [b"WLP1", b"WLP2", b"WLP3"];
const ZERO: Word = [0; 32];
// 200 full keys take about 5 MB, within the sealed store's 8 MB.
const MAX_KEYS: usize = 200;
/// Votes kept for each key, newest last, to warn about a second one at the same nonce.
const MAX_VOTES: usize = 200;
/// The sets of words one wallet can have had on this phone.
const MAX_MANAGERS: usize = 16;
/// Releases kept on a guardian's phone, to warn about a second one for another key.
const MAX_RELEASES: usize = 16;
const KEPT: usize = 1 << (STATELESS_F_B - DEFAULT_KEPT_LEVEL);
const KEPT_160: usize = 1 << (leansphincs160::Profile::Standard.b() - leansphincs160::DEFAULT_KEPT_LEVEL);
/// The core's limit for a key that one device counts: half of what the type allows, so that one
/// complete loss of the count stays inside it.
const LIMIT_160: u64 = leansphincs160_budget::DEVICE_LIMIT;

type Result<T> = core::result::Result<T, InputError>;

fn refuse(message: &str) -> InputError {
    InputError::Payload(message.into())
}

fn damaged() -> InputError {
    refuse("The phone's wallet data is damaged. Nothing was signed.")
}

/// A key's signature count, and the digests of the last request it signed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Log {
    count: u64,
    last: Vec<Word>,
}

impl Log {
    /// Record a request's digests, up to the `limit` of the key's type. The same request again
    /// costs nothing: signing is deterministic.
    fn record(&mut self, digests: &[Word], limit: u64) -> Result<()> {
        if self.last == digests {
            return Ok(());
        }
        let mut b = Budget { limit, count: self.count, last: self.last.last().copied() };
        for digest in digests {
            if let Decision::Spent = decide(&b, digest) {
                return Err(refuse("This key has reached its signing limit. Replace it first."));
            }
            if let Decision::Write(d) = decide(&b, digest) {
                read(&mut b, &d).map_err(|_| damaged())?;
            }
        }
        *self = Self { count: b.count, last: digests.to_vec() };
        Ok(())
    }
}

/// The nodes a key stores, so that signing doesn't make it again from its seed. They tell its type.
enum Kept {
    F(Vec<[u8; 16]>),
    L160(Vec<[u8; 20]>),
}

/// A random key that the phone keeps: a payment key, or a guardian's.
struct Stored {
    /// What the member stores for the key and what requests name: a leanSPHINCS-f public key, or
    /// the hash of a 160 key's 40 bytes.
    public: Word,
    seed: [u8; 32],
    kept: Kept,
    log: Log,
}

/// A stored key, opened to sign.
enum Opened {
    F(Key),
    L160(leansphincs160::Key),
}

/// The key that signs a statement: one from words, or a stored one.
#[derive(Clone, Copy)]
enum Signer<'a> {
    F(&'a Key),
    L160(&'a leansphincs160::Key),
}

impl Opened {
    fn signer(&self) -> Signer<'_> {
        match self {
            Self::F(key) => Signer::F(key),
            Self::L160(key) => Signer::L160(key),
        }
    }
}

struct PaymentKey {
    /// What it was made for, so a repeated request finds the same key.
    place: Word,
    chain: u64,
    row: u128,
    plan: Word,
    stamp: Word,
    safe: Address,
    key: Stored,
    votes: Vec<(u64, Word)>,
}

/// One set of the wallet's recovery words. The words themselves are never here.
struct Words {
    /// The manager's public key.
    manager: Word,
    log: Log,
    /// What the words' own payment key signed on this phone.
    pays: Log,
}

impl Words {
    fn new(manager: Word) -> Self {
        Self { manager, log: Log::default(), pays: Log::default() }
    }
}

struct Guardian {
    key: Stored,
    /// The chain, era and successor of each release it signed, newest last.
    released: Vec<(u64, u64, Word)>,
}

struct Wallet {
    /// The wallet's first manager key, which fixes its address on every chain. On a guardian's
    /// phone: the wallet it guards, zero until it enrols.
    genesis: Word,
    /// Every set of words the wallet has had on this phone, oldest first. A request names the
    /// manager key that signs it. Empty on a guardian's phone.
    managers: Vec<Words>,
    keys: Vec<PaymentKey>,
    guardian: Option<Guardian>,
}

fn wipe(bytes: &mut [u8]) {
    bytes.fill(0);
    std::hint::black_box(bytes);
}

impl Drop for Stored {
    fn drop(&mut self) {
        wipe(&mut self.seed);
    }
}

/// Bytes from Kotlin that hold seeds.
struct Secret(Vec<u8>);

impl Drop for Secret {
    fn drop(&mut self) {
        wipe(&mut self.0);
    }
}

struct Input<'a>(&'a [u8]);

impl Input<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (head, tail) = self.0.split_first_chunk::<N>().ok_or_else(damaged)?;
        self.0 = tail;
        Ok(*head)
    }
    fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_be_bytes(self.take()?))
    }
    fn count(&mut self, max: usize) -> Result<usize> {
        let n = u32::from_be_bytes(self.take()?) as usize;
        if n > max { Err(damaged()) } else { Ok(n) }
    }
    /// A log of at most `most` digests in its last request, within the `limit` of its key's type.
    fn log(&mut self, limit: u64, most: usize) -> Result<Log> {
        let count = self.u64()?;
        let n = self.count(most)?;
        let last = (0..n).map(|_| self.take()).collect::<Result<Vec<_>>>()?;
        if count > limit || (n as u64) > count {
            return Err(damaged());
        }
        Ok(Log { count, last })
    }
    fn words(&mut self) -> Result<Words> {
        Ok(Words {
            manager: self.take()?,
            // The most that one request asks of the manager: a removal of that many keys.
            log: self.log(DEVICE_KEY_BUDGET, MAX_REMOVED.into())?,
            pays: self.log(LIMIT_160, 1)?,
        })
    }
    fn stored(&mut self) -> Result<Stored> {
        let code = self.take::<1>()?[0];
        let (public, seed) = (self.take()?, self.take()?);
        // Whole from here on, so that its seed is wiped if the rest can't be read.
        let mut key = Stored { public, seed, kept: Kept::F(Vec::new()), log: Log::default() };
        if code == Profile::LeanSphincsF.code() {
            key.kept = Kept::F((0..KEPT).map(|_| self.take()).collect::<Result<_>>()?);
            key.log = self.log(DEVICE_KEY_BUDGET, 3)?;
        } else if code == Profile::LeanSphincs160.code() {
            key.kept = Kept::L160((0..KEPT_160).map(|_| self.take()).collect::<Result<_>>()?);
            // A request has one digest for such a key.
            key.log = self.log(LIMIT_160, 1)?;
        } else {
            return Err(damaged());
        }
        Ok(key)
    }
}

fn put_log(out: &mut Vec<u8>, log: &Log) {
    out.extend(log.count.to_be_bytes());
    out.extend((log.last.len() as u32).to_be_bytes());
    out.extend(log.last.as_flattened());
}

fn put_stored(out: &mut Vec<u8>, key: &Stored) {
    out.push(key.profile().code());
    out.extend(key.public);
    out.extend(key.seed);
    match &key.kept {
        Kept::F(nodes) => out.extend(nodes.as_flattened()),
        Kept::L160(nodes) => out.extend(nodes.as_flattened()),
    }
    put_log(out, &key.log);
}

impl Wallet {
    fn decode(bytes: &[u8]) -> Result<Self> {
        let mut r = Input(bytes);
        let magic = r.take::<4>()?;
        if EARLIER.contains(&&magic) {
            return Err(refuse("This phone's wallet was made by an earlier test version of the app. This version uses new contracts and can't open it. To set up a new wallet here, clear the app's storage in Android's settings. That deletes the earlier wallet's keys from this phone."));
        }
        if magic != *MAGIC {
            return Err(damaged());
        }
        let genesis: Word = r.take()?;
        let managers = (0..r.count(MAX_MANAGERS)?).map(|_| r.words()).collect::<Result<Vec<_>>>()?;
        let n = r.count(MAX_KEYS)?;
        let mut keys = Vec::with_capacity(n);
        for _ in 0..n {
            let mut k = PaymentKey {
                place: r.take()?,
                chain: r.u64()?,
                row: u128::from_be_bytes(r.take()?),
                plan: r.take()?,
                stamp: r.take()?,
                safe: r.take()?,
                key: r.stored()?,
                votes: Vec::new(),
            };
            for _ in 0..r.count(MAX_VOTES)? {
                k.votes.push((r.u64()?, r.take()?));
            }
            keys.push(k);
        }
        let guardian = match r.take::<1>()?[0] {
            0 => None,
            1 => {
                let mut g = Guardian { key: r.stored()?, released: Vec::new() };
                if g.key.profile() != Profile::LeanSphincsF {
                    return Err(damaged());
                }
                for _ in 0..r.count(MAX_RELEASES)? {
                    g.released.push((r.u64()?, r.u64()?, r.take()?));
                }
                Some(g)
            }
            _ => return Err(damaged()),
        };
        let distinct = |i: usize| managers[i].manager != ZERO && managers[..i].iter().all(|w| w.manager != managers[i].manager);
        // A phone holds a wallet or a guardian's key, never both.
        let whole = match &guardian {
            Some(_) => managers.is_empty() && keys.is_empty(),
            None => genesis != ZERO && !managers.is_empty() && (0..managers.len()).all(distinct),
        };
        if !whole || !r.0.is_empty() {
            return Err(damaged());
        }
        Ok(Self { genesis, managers, keys, guardian })
    }

    fn encode(&self) -> Vec<u8> {
        // Reserved whole, so that growing never leaves a copy of a seed behind.
        let mut out = Vec::with_capacity(4_096 + (self.keys.len() + 1) * (1_024 + 16 * KEPT + 40 * MAX_VOTES));
        out.extend(MAGIC);
        out.extend(self.genesis);
        out.extend((self.managers.len() as u32).to_be_bytes());
        for words in &self.managers {
            out.extend(words.manager);
            put_log(&mut out, &words.log);
            put_log(&mut out, &words.pays);
        }
        out.extend((self.keys.len() as u32).to_be_bytes());
        for k in &self.keys {
            out.extend(k.place);
            out.extend(k.chain.to_be_bytes());
            out.extend(k.row.to_be_bytes());
            for part in [&k.plan[..], &k.stamp, &k.safe] {
                out.extend(part);
            }
            put_stored(&mut out, &k.key);
            out.extend((k.votes.len() as u32).to_be_bytes());
            for (nonce, digest) in &k.votes {
                out.extend(nonce.to_be_bytes());
                out.extend(digest);
            }
        }
        match &self.guardian {
            None => out.push(0),
            Some(g) => {
                out.push(1);
                put_stored(&mut out, &g.key);
                out.extend((g.released.len() as u32).to_be_bytes());
                for (chain, era, successor) in &g.released {
                    out.extend(chain.to_be_bytes());
                    out.extend(era.to_be_bytes());
                    out.extend(successor);
                }
            }
        }
        out
    }

    /// The newest manager key: the one the current words make.
    fn newest(&self) -> Result<Word> {
        self.managers.last().map(|words| words.manager).ok_or_else(damaged)
    }

    /// The set of words that makes this manager key.
    fn words(&self, manager: &Word) -> Option<&Words> {
        self.managers.iter().find(|words| words.manager == *manager)
    }

    fn words_mut(&mut self, manager: &Word) -> Result<&mut Words> {
        self.managers.iter_mut().find(|words| words.manager == *manager).ok_or_else(damaged)
    }

    /// Made from words and never used. Such a phone takes over the wallet that the first request
    /// it approves names: after a guardian's release, or after the wallet's words changed.
    fn unused(&self) -> bool {
        matches!(&self.managers[..], [words] if words.manager == self.genesis && words.log.count == 0) && self.keys.is_empty()
    }

    /// The typed words, as the manager key that the request names.
    fn unlocked<'a>(&self, manager: &'a Option<Arc<Manager>>, key: &Word) -> Result<&'a Manager> {
        let manager = manager.as_ref().ok_or_else(|| refuse("This approval needs your recovery words."))?;
        let typed = manager.public_key();
        if typed == *key {
            return Ok(manager);
        }
        Err(refuse(if self.words(&typed).is_some() {
            "This network uses this wallet's other recovery words. Scan the request again and use those."
        } else {
            "These words belong to a different wallet. Check your paper and scan the request again."
        }))
    }

    /// The payment key that a vote names. All of its binding must match.
    fn voter(&self, r: &Request) -> Result<usize> {
        let Body::Vote { plan, row, stamp, safe, .. } = &r.body else {
            return Err(damaged());
        };
        self.keys
            .iter()
            .position(|k| {
                (k.chain, k.row, k.plan, k.stamp, k.safe) == (r.chain, *row, *plan, *stamp, *safe)
            })
            .ok_or_else(|| refuse("This phone doesn't hold the payment key for that Safe."))
    }
}

/// The keys of one set of recovery words while their owner approves a request: the manager's, and
/// the words' own payment key. Made once from the typed words, which can then be forgotten. The
/// phone never stores them.
#[derive(uniffi::Object)]
pub struct Manager {
    key: Key,
    /// The seed of the words' own payment key. Few requests need that key, so it is made on demand.
    seed: [u8; 32],
    pays: OnceLock<leansphincs160::Key>,
    /// The app just made these words and checked the written copy. Nobody typed them as words that
    /// the wallet has.
    made: bool,
}

impl Drop for Manager {
    fn drop(&mut self) {
        wipe(&mut self.seed);
    }
}

#[uniffi::export]
impl Manager {
    /// From the entropy of 24 or 12 words that someone typed or scanned.
    #[uniffi::constructor]
    pub fn new(words: Vec<u8>) -> Result<Arc<Self>> {
        Self::derive(Secret(words), false)
    }

    /// From words that the app just made, once their written copy is checked.
    #[uniffi::constructor]
    pub fn made(words: Vec<u8>) -> Result<Arc<Self>> {
        Self::derive(Secret(words), true)
    }

    /// Whether a request names the key of these words as its signer.
    pub fn signs(&self, request: Vec<u8>, now: u64) -> bool {
        matches!(Request::parse(&request, Some(now)), Ok(Request { body: Body::Management { by, .. }, .. }) if by.key == self.public_key())
    }
}

impl Manager {
    fn derive(words: Secret, made: bool) -> Result<Arc<Self>> {
        let failed = |e: winterlock_core::Error| refuse(&e.to_string());
        let master = if let Ok(seed) = words.0.as_slice().try_into() {
            slip28::phrase_master(seed)
        } else if let Ok(seed) = words.0.as_slice().try_into() {
            slip28::phrase_master_12(seed)
        } else {
            return Err(refuse("A recovery phrase has 24 or 12 words."));
        }
        .map_err(failed)?;
        let key = slip28::manager_key(&master, 0, 0).map_err(failed)?;
        Ok(Arc::new(Self { key, seed: slip28::leansphincs160_seed(&master, 0, 0), pays: OnceLock::new(), made }))
    }

    fn public_key(&self) -> Word {
        self.key.public_key()
    }

    /// The words' own payment key.
    fn pays(&self) -> Result<&leansphincs160::Key> {
        if self.pays.get().is_none() {
            let key = leansphincs160::Key::new(&self.seed, leansphincs160::Profile::Standard, leansphincs160::DEFAULT_KEPT_LEVEL);
            let _ = self.pays.set(key.map_err(|e| refuse(&e.to_string()))?);
        }
        self.pays.get().ok_or_else(damaged)
    }
}

/// The words whose own payment key a request registers: the ones that approve it, or the new ones.
fn registered<'a>(r: &Request, manager: &'a Manager, next: &'a Option<Arc<Manager>>) -> Result<Option<&'a Manager>> {
    if !r.registers_words() {
        return Ok(None);
    }
    match &r.body {
        Body::Management { action: Management::Rotate { .. }, .. } => {
            next.as_deref().map(Some).ok_or_else(|| refuse(NEEDS_NEXT))
        }
        _ => Ok(Some(manager)),
    }
}

fn payment_seed(random: &[u8; 32]) -> Result<[u8; 32]> {
    Derivation::Evm
        .device_root(random)
        .and_then(|root| erc8499::stateless_f_key_seed(&root))
        .map_err(|e| refuse(&e.to_string()))
}

/// The seed of a 160 key that isn't from the wallet's words, by the core's rule for a device's own
/// key (slip28.rs): the 32 random bytes are the entropy of 24 words of the key's own, and the key
/// is those words' default key by ERC-8499. Another derivation than payment_seed's, so the same
/// bytes never give keys of both types.
fn seed_160(random: &[u8; 32]) -> Result<[u8; 32]> {
    slip28::leansphincs160_device_seed(random).map_err(|e| refuse(&e.to_string()))
}

impl Stored {
    /// A new key of a payment key's type from 32 random bytes.
    fn make(seed: [u8; 32], profile: Profile) -> Result<Self> {
        let failed = |e: winterlock_core::Error| refuse(&e.to_string());
        let (public, kept) = match profile {
            Profile::LeanSphincsF => {
                let key = Key::new(&payment_seed(&seed)?, STATELESS_F_B, DEFAULT_KEPT_LEVEL).map_err(failed)?;
                (key.public_key(), Kept::F(key.kept_nodes().to_vec()))
            }
            Profile::LeanSphincs160 => {
                let key = slip28::leansphincs160_device_key(&seed).map_err(failed)?;
                (key_material(&key.public_key()), Kept::L160(key.kept_nodes().to_vec()))
            }
            _ => return Err(refuse("This phone can't make a key of that type.")),
        };
        Ok(Self { public, seed, kept, log: Log::default() })
    }

    fn profile(&self) -> Profile {
        match self.kept {
            Kept::F(_) => Profile::LeanSphincsF,
            Kept::L160(_) => Profile::LeanSphincs160,
        }
    }

    /// Reopen the key from its stored nodes, which must still give what the member stores for it.
    fn open(&self) -> Result<Opened> {
        match &self.kept {
            Kept::F(kept) => Key::from_nodes(&payment_seed(&self.seed)?, STATELESS_F_B, DEFAULT_KEPT_LEVEL, kept.clone())
                .ok()
                .filter(|key| key.public_key() == self.public)
                .map(Opened::F),
            Kept::L160(kept) => {
                let mut derived = seed_160(&self.seed)?;
                let key = leansphincs160::Key::from_nodes(
                    &derived,
                    leansphincs160::Profile::Standard,
                    leansphincs160::DEFAULT_KEPT_LEVEL,
                    kept.clone(),
                );
                wipe(&mut derived);
                key.ok().filter(|key| key_material(&key.public_key()) == self.public).map(Opened::L160)
            }
        }
        .ok_or_else(damaged)
    }

    /// Record a request's digests in the key's log.
    fn record(&mut self, digests: &[Word]) -> Result<()> {
        match self.kept {
            Kept::F(_) => self.log.record(digests, DEVICE_KEY_BUDGET),
            // The 160 type signs through a machine that holds one digest, the newest. No request
            // asks such a key for more.
            Kept::L160(_) if digests.len() == 1 => self.log.record(digests, LIMIT_160),
            Kept::L160(_) => Err(damaged()),
        }
    }
}

/// Sign a digest that the key's log records for its last request, and nothing else.
fn sign(key: Signer<'_>, log: &Log, digest: &Word) -> Result<Vec<u8>> {
    let unrecorded = || refuse("The phone has no record of this approval. Scan the request again.");
    if !log.last.contains(digest) {
        return Err(unrecorded());
    }
    match key {
        Signer::F(key) => stateless_sign(key, digest).map_err(|e| refuse(&e.to_string())),
        Signer::L160(key) => {
            let budget = Budget { limit: LIMIT_160, count: log.count, last: log.last.last().copied() };
            match leansphincs160_budget::sign(key, &budget, digest).map_err(|e| refuse(&e.to_string()))? {
                Step::Signed(signed) => Ok(signed.into_member_proof()),
                Step::Spent | Step::Write(_) => Err(unrecorded()),
            }
        }
    }
}

const OTHER_WALLET: &str = "This request is for a different wallet.";
const NEEDS_NEXT: &str = "Changing the recovery words needs the new words too.";

/// Read a request, and refuse what this phone's role never signs.
fn open(state: Secret, request: &[u8], now: u64) -> Result<(Wallet, Request)> {
    let w = Wallet::decode(&state.0)?;
    let r = Request::parse(request, Some(now)).map_err(refuse)?;
    let guards = matches!(&r.body, Body::Management { action: Management::Possess { .. } | Management::Release(_), .. });
    match (&w.guardian, &r.body) {
        (Some(g), Body::Management { by, action, .. }) if guards => {
            // The guardian's own key signs: the one being enrolled, or the one that releases.
            let (enrols, key, profile) = match action {
                Management::Possess { profile, material, .. } => (true, material, profile),
                _ => (false, &by.key, &by.profile),
            };
            if *key != g.key.public || *profile != Profile::LeanSphincsF {
                return Err(refuse("This request is for a different guardian."));
            }
            if w.genesis != r.genesis && !(enrols && w.genesis == ZERO) {
                return Err(refuse(if enrols {
                    "This phone already guards a different wallet."
                } else {
                    "This phone doesn't guard that wallet."
                }));
            }
        }
        (Some(_), _) => return Err(refuse("This phone is a guardian. It can't approve that.")),
        (None, _) if guards => return Err(refuse("Only a guardian's phone can approve that.")),
        (None, Body::Vote { .. }) => {
            if r.genesis != w.genesis {
                return Err(refuse(OTHER_WALLET));
            }
        }
        (None, Body::Management { action: Management::Enrol(_), .. }) => {
            return Err(refuse("This request is for a device without this wallet's recovery words."));
        }
        (None, Body::Management { by, action, .. }) => {
            if by.profile != Profile::LeanSphincsF {
                return Err(refuse("This request is for a different manager key."));
            }
            if r.genesis != w.genesis && !w.unused() {
                return Err(refuse(OTHER_WALLET));
            }
            if w.words(&by.key).is_none() {
                // A phone set up again during a change of words knows one set only. The words that
                // it doesn't know are older, unless it was set up with the wallet's first ones.
                if w.newest()? == r.genesis {
                    return Err(refuse("This network uses newer recovery words than this phone. Set the phone up with the wallet's newest words."));
                }
                if !matches!(action, Management::Rotate { .. }) {
                    return Err(refuse("This network uses recovery words that this phone doesn't know. Finish the change of words there first."));
                }
            }
            if matches!(action, Management::Rotate { profile, .. } if *profile != Profile::LeanSphincsF) {
                return Err(refuse("This phone can't make a key of that type."));
            }
            // The computer names the keys at the rows. Of its own keys the phone knows the place.
            if let Management::Remove { keys, .. } = action
                && w.keys.iter().any(|k| {
                    k.chain == r.chain && keys.iter().any(|(row, key)| *key == k.key.public && *row != k.row)
                })
            {
                return Err(refuse("This request names this phone's key at a different place."));
            }
        }
    }
    Ok((w, r))
}

// --- the state's life ---

/// A new wallet. Keeps only the manager's public key.
#[uniffi::export]
pub fn wallet_create(manager: Arc<Manager>) -> Result<Vec<u8>> {
    let genesis = manager.public_key();
    Ok(Wallet { genesis, managers: vec![Words::new(genesis)], keys: Vec::new(), guardian: None }.encode())
}

/// A guardian's phone: one key from 32 new random bytes, and no wallet of its own.
#[uniffi::export]
pub fn guardian_create(fresh: Vec<u8>) -> Result<Vec<u8>> {
    let fresh = Secret(fresh);
    let seed: [u8; 32] = fresh.0.as_slice().try_into().map_err(|_| damaged())?;
    if seed == [0; 32] {
        return Err(refuse("The phone couldn't make a guardian key."));
    }
    let guardian = Guardian { key: Stored::make(seed, Profile::LeanSphincsF)?, released: Vec::new() };
    Ok(Wallet { genesis: ZERO, managers: Vec::new(), keys: Vec::new(), guardian: Some(guardian) }.encode())
}

/// Check that a stored state can be read.
#[uniffi::export]
pub fn wallet_check(state: Vec<u8>) -> Result<()> {
    Wallet::decode(&Secret(state).0).map(|_| ())
}

/// The public code that starts a pairing. It grants nothing. A wallet's names its first manager
/// key, which fixes its address. A guardian's names the guardian key.
#[uniffi::export]
pub fn wallet_setup_code(state: Vec<u8>) -> Result<Vec<u8>> {
    let w = Wallet::decode(&Secret(state).0)?;
    Ok(match &w.guardian {
        Some(g) => [b"WLG1".as_slice(), &g.key.public].concat(),
        None => [b"WLS1".as_slice(), &w.genesis].concat(),
    })
}

#[derive(Clone, Debug, PartialEq, Eq, uniffi::Record)]
pub struct WalletAbout {
    /// This phone is a guardian and holds no wallet.
    pub guardian: bool,
    /// The key that people compare between phones: the guardian's, or the one the current words make.
    pub key: String,
    /// The Safe of the wallet that this phone manages or guards. None before a guardian enrols.
    pub safe: Option<String>,
}

/// What the home screen says about this phone.
#[uniffi::export]
pub fn wallet_about(state: Vec<u8>) -> Result<WalletAbout> {
    let w = Wallet::decode(&Secret(state).0)?;
    let key = match &w.guardian {
        Some(g) => g.key.public,
        None => w.newest()?,
    };
    let safe = if w.genesis == ZERO { None } else { Some(checksummed(&solo_safe(&member(&w.genesis).map_err(refuse)?))) };
    Ok(WalletAbout { guardian: w.guardian.is_some(), key: hex::encode0x(&key), safe })
}

/// Record everything the request asks to sign. A vote needs no manager, and neither does a
/// guardian's phone. `fresh` is 32 new random bytes, used only if this request needs a payment key
/// that the phone hasn't made. `next` is the key of the new words, when the request changes them.
#[uniffi::export]
pub fn wallet_reserve(
    state: Vec<u8>,
    request: Vec<u8>,
    now: u64,
    manager: Option<Arc<Manager>>,
    fresh: Vec<u8>,
    next: Option<Arc<Manager>>,
) -> Result<Vec<u8>> {
    let fresh = Secret(fresh);
    let (mut w, r) = open(Secret(state), &request, now)?;
    let Body::Management { by, action, .. } = &r.body else {
        let digest = r.vote_digest().map_err(refuse)?.1;
        let at = w.voter(&r)?;
        let k = &mut w.keys[at];
        k.key.record(&[digest])?;
        if let Some(nonce) = vote_nonce(&r)
            && !k.votes.contains(&(nonce, digest))
        {
            if k.votes.len() == MAX_VOTES {
                k.votes.remove(0);
            }
            k.votes.push((nonce, digest));
        }
        return Ok(w.encode());
    };
    if let Some(g) = &mut w.guardian {
        let digests: Vec<Word> = r.statements(None, None).map_err(refuse)?.iter().map(|s| s.digest).collect();
        g.key.record(&digests)?;
        if let Management::Release(s) = action {
            let released = (r.chain, s.era, s.material);
            if !g.released.contains(&released) {
                if g.released.len() == MAX_RELEASES {
                    g.released.remove(0);
                }
                g.released.push(released);
            }
        }
        // From its first enrolment on, the phone guards this wallet only.
        w.genesis = r.genesis;
        return Ok(w.encode());
    }
    let manager = w.unlocked(&manager, &by.key)?;
    // An unused phone takes over the wallet that the request names. open() refused any other.
    w.genesis = r.genesis;
    // The key that this request makes, which signs its own possession: a payment key by its
    // position, or the next manager.
    let mut payment = None;
    let mut made = None;
    match action {
        Management::Grant(g @ Grant { holder: Holder::Phone, .. }) => {
            let place = r.place().map_err(refuse)?;
            let at = match w.keys.iter().position(|k| k.place == place) {
                Some(at) => at,
                None => {
                    let seed: [u8; 32] = fresh.0.as_slice().try_into().map_err(|_| damaged())?;
                    if seed == [0; 32] || w.keys.iter().any(|k| k.key.seed == seed) || w.keys.len() == MAX_KEYS {
                        return Err(refuse("The phone couldn't make a new payment key."));
                    }
                    let key = Stored::make(seed, g.profile)?;
                    w.keys.push(PaymentKey {
                        place,
                        chain: r.chain,
                        row: g.row,
                        plan: by.plan,
                        stamp: r.registration(key.public).map_err(refuse)?,
                        safe: g.scope,
                        key,
                        votes: Vec::new(),
                    });
                    w.keys.len() - 1
                }
            };
            payment = Some(at);
            made = Some(w.keys[at].key.public);
        }
        Management::Rotate { .. } => {
            let next = next.as_ref().ok_or_else(|| refuse(NEEDS_NEXT))?;
            let (next, next_words_made) = (next.public_key(), next.made);
            let newest = w.newest()?;
            // Another network, or a retry, moves to the same newest words. Otherwise these are new
            // ones, and their key is stored before anything is signed. Newer words than the ones
            // that were made before take their place on every network, but only if the app just
            // made them: typed ones may be another wallet's.
            let new = by.key == newest || next != newest;
            if new && by.key != newest && !next_words_made {
                return Err(refuse("These aren't the new words you already made for this wallet."));
            }
            if new && (next == w.genesis || w.words(&next).is_some()) {
                return Err(refuse("The new words must differ from every set this wallet has had."));
            }
            // The words that this network used until now, on a phone that was set up without them.
            let missed = w.words(&by.key).is_none();
            if w.managers.len() + usize::from(new) + usize::from(missed) > MAX_MANAGERS {
                return Err(refuse("This phone can't keep more sets of words for one wallet. Set it up again with the current words."));
            }
            if missed {
                w.managers.insert(w.managers.len() - 1, Words::new(by.key));
            }
            if new {
                w.managers.push(Words::new(next));
            }
            made = Some(next);
        }
        _ => {}
    }
    let words = registered(&r, manager, &next)?;
    let material = words.map(|m| m.pays().map(|key| key_material(&key.public_key()))).transpose()?;
    let statements = r.statements(made, material).map_err(refuse)?;
    let of = |by: By| -> Vec<Word> { statements.iter().filter(|s| s.by == by).map(|s| s.digest).collect() };
    match (payment, made) {
        (Some(at), _) => w.keys[at].key.record(&of(By::Made))?,
        (None, Some(next)) => w.words_mut(&next)?.log.record(&of(By::Made), DEVICE_KEY_BUDGET)?,
        (None, None) => {}
    }
    if let Some(words) = words {
        w.words_mut(&words.public_key())?.pays.record(&of(By::Words), LIMIT_160)?;
    }
    w.words_mut(&by.key)?.log.record(&of(By::Signer), DEVICE_KEY_BUDGET)?;
    Ok(w.encode())
}

/// Sign what `state` records for this request, and return the reply. Refuses anything unrecorded.
#[uniffi::export]
pub fn wallet_sign(
    state: Vec<u8>,
    request: Vec<u8>,
    now: u64,
    manager: Option<Arc<Manager>>,
    next: Option<Arc<Manager>>,
) -> Result<Vec<u8>> {
    let (w, r) = open(Secret(state), &request, now)?;
    let unrecorded = || refuse("The phone has no record of this approval. Scan the request again.");
    let reply = |parts: &[Vec<u8>]| r.reply(&parts.iter().map(Vec::as_slice).collect::<Vec<_>>());
    let Body::Management { by, action, .. } = &r.body else {
        let k = &w.keys[w.voter(&r)?];
        let key = k.key.open()?;
        let digest = r.vote_digest().map_err(refuse)?.1;
        return Ok(reply(&[sign(key.signer(), &k.key.log, &digest)?]));
    };
    if let Some(g) = &w.guardian {
        let key = g.key.open()?;
        let statements = r.statements(None, None).map_err(refuse)?;
        let proofs = statements.iter().map(|s| sign(key.signer(), &g.key.log, &s.digest)).collect::<Result<Vec<_>>>()?;
        return Ok(reply(&proofs));
    }
    // reserve() records the wallet that an unused phone takes over, before anything is signed.
    if r.genesis != w.genesis {
        return Err(unrecorded());
    }
    let manager = w.unlocked(&manager, &by.key)?;
    let opened;
    let made: Option<(Word, Signer<'_>, &Log)> = match action {
        Management::Grant(Grant { holder: Holder::Phone, .. }) => {
            let place = r.place().map_err(refuse)?;
            let k = w.keys.iter().find(|k| k.place == place).ok_or_else(unrecorded)?;
            opened = k.key.open()?;
            Some((k.key.public, opened.signer(), &k.key.log))
        }
        Management::Rotate { .. } => {
            let next = next.as_ref().ok_or_else(|| refuse(NEEDS_NEXT))?;
            let words = w.words(&next.public_key()).filter(|words| words.manager != by.key).ok_or_else(unrecorded)?;
            Some((words.manager, Signer::F(&next.key), &words.log))
        }
        _ => None,
    };
    let words = match registered(&r, manager, &next)? {
        Some(m) => {
            let key = m.pays()?;
            let log = &w.words(&m.public_key()).ok_or_else(unrecorded)?.pays;
            Some((key_material(&key.public_key()), Signer::L160(key), log))
        }
        None => None,
    };
    let signer = (Signer::F(&manager.key), &w.words(&by.key).ok_or_else(unrecorded)?.log);
    let mut parts = Vec::new();
    match (action, &made) {
        (_, Some((public, ..))) => parts.push(public.to_vec()),
        (Management::Grant(g), None) if g.holder != Holder::Words => parts.push(g.material.to_vec()),
        _ => {}
    }
    let statements = r.statements(made.map(|(key, ..)| key), words.map(|(key, ..)| key)).map_err(refuse)?;
    for (i, s) in statements.iter().enumerate() {
        // What the member stores for the words' key goes before its two proofs.
        if let (Some((material, ..)), Some(By::Words)) = (&words, statements.get(i + 1).map(|s| s.by)) {
            parts.push(material.to_vec());
        }
        let (key, log) = match s.by {
            By::Signer => Some(signer),
            By::Made => made.map(|(_, key, log)| (key, log)),
            By::Words => words.map(|(_, key, log)| (key, log)),
        }
        .ok_or_else(damaged)?;
        parts.push(sign(key, log, &s.digest)?);
    }
    Ok(reply(&parts))
}

// --- what the person sees ---

#[derive(Clone, Debug, PartialEq, Eq, uniffi::Record)]
pub struct ReviewLine {
    pub label: String,
    pub value: String,
}

#[derive(Clone, uniffi::Record)]
pub struct WalletReview {
    pub title: String,
    pub chain: u64,
    /// A payment or call, shown by its own screen.
    pub transaction: Option<TransferReview>,
    pub lines: Vec<ReviewLine>,
    pub warnings: Vec<String>,
    /// The approval needs the recovery words.
    pub needs_words: bool,
    /// The person confirms a second time, because the phone can't say what the action does.
    pub confirm_twice: bool,
    /// Which words to ask for, once the wallet has had more than one set. Empty otherwise.
    pub words_note: String,
    /// A change of the recovery words: whether the app makes the new ones now or asks for them.
    pub next_words: NextWords,
    /// A payment key on this phone for the wallet's own Safe. Straight after setup, the app may
    /// approve this one request with the key of the words it was just given.
    pub own_payment_key: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, uniffi::Enum)]
pub enum NextWords {
    None,
    /// Make new words, show them and check the written copy before approving.
    Make,
    /// The wallet already has newer words. Ask for them as well.
    Type,
}

/// The networks that a change of the recovery words has to reach.
#[uniffi::export]
pub fn wallet_networks() -> Vec<u64> {
    NETWORKS.to_vec()
}

/// The start and the end of a manager's key, for a person to compare with another screen. Only to
/// tell this wallet's own keys apart: another key with the same short form can be searched for.
fn short(key: &Word) -> String {
    format!("{}...{}", hex::encode0x(&key[..4]), &hex::encode0x(&key[28..])[2..])
}

fn network(chain: u64) -> String {
    match chain {
        11_155_111 => "Sepolia".into(),
        421_614 => "Arbitrum Sepolia".into(),
        84_532 => "Base Sepolia".into(),
        n => format!("Local test chain {n}"),
    }
}

fn vote_nonce(r: &Request) -> Option<u64> {
    match &r.body {
        Body::Vote { content: Content::Transaction(tx), .. } => tx.nonce.to_u64(),
        _ => None,
    }
}

/// Escape what could break the layout or hide, one line at a time.
fn visible(text: &str) -> String {
    text.split('\n')
        .map(|line| line.escape_debug().to_string().replace("\\'", "'").replace("\\\"", "\""))
        .collect::<Vec<_>>()
        .join("\n")
}

const fn type_name(profile: Profile) -> &'static str {
    match profile {
        Profile::LeanSphincsF => "leanSPHINCS-f",
        Profile::LeanSphincs => "leanSPHINCS",
        Profile::D6 => "One-time keys (D6)",
        Profile::LeanSphincs160 => "leanSPHINCS:160-v1",
    }
}

struct Show(WalletReview);

impl Show {
    fn line(&mut self, label: &str, value: impl Into<String>) {
        self.0.lines.push(ReviewLine { label: label.into(), value: value.into() });
    }
    fn warn(&mut self, text: &str) {
        self.0.warnings.push(text.into());
    }
}

fn show_management(out: &mut Show, w: &Wallet, r: &Request, by: &Authority, action: &Management) {
    let wallet = |out: &mut Show| match r.own_safe {
        Some(safe) => out.line("Wallet's Safe", checksummed(&safe)),
        None => out.line("Wallet's signer contract", checksummed(&r.owner)),
    };
    match action {
        Management::Grant(g) => {
            let own = pays_own_safe(g.row);
            match g.holder {
                Holder::Phone if own => {
                    out.0.title = "Pay from this phone".into();
                    out.line("What this does", "Makes a key on this phone that approves payments and site messages for your Safe.");
                }
                Holder::Phone => {
                    out.0.title = "Sign for a shared Safe".into();
                    out.line("What this does", "Makes a key on this phone that approves payments of this shared Safe. It counts as one of its approvals.");
                }
                Holder::Computer => {
                    out.0.title = "Let the computer pay".into();
                    out.0.confirm_twice = true;
                    out.warn(if own {
                        "After this, whoever uses that computer can spend everything in your Safe without asking this phone."
                    } else {
                        "After this, whoever uses that computer can approve payments of this shared Safe in your name without asking this phone."
                    });
                    // Matching words show which computer has the key, not whose computer it is.
                    out.warn("Approve this only for your own computer, with its screen in front of you. If someone asks you to do this, for example to help you, don't approve, even if the check code matches.");
                    out.warn("Compare the check code with the one on the computer that will pay. If a word differs, don't approve.");
                }
                // The computer says which it is, so this warns as much as the computer's own key.
                Holder::OtherDevice => {
                    out.0.title = "Let another device pay".into();
                    out.0.confirm_twice = true;
                    out.warn(if own {
                        "After this, whoever has that device can spend everything in your Safe without asking this phone."
                    } else {
                        "After this, whoever has that device can approve payments of this shared Safe in your name without asking this phone."
                    });
                    out.warn("Approve this only for your own device, with its screen in front of you. If someone asks you to do this, for example to help you, don't approve, even if the check code matches.");
                    out.warn("Compare the check code with the one on the other device's screen. If a word differs, don't approve.");
                }
                Holder::Words => {
                    out.0.title = "Add your recovery words' payment key".into();
                    out.line("What this does", "Another wallet that takes your recovery words can then find your Safe and pay from it.");
                }
                Holder::Guardian => {
                    out.0.title = "Add a guardian".into();
                    out.0.confirm_twice = true;
                    out.warn("A guardian can hand control of your wallet to a new key. Add only one you trust fully.");
                }
            }
            if g.holder != Holder::Guardian {
                out.line("Safe", checksummed(&g.scope));
                if g.profile != Profile::LeanSphincsF {
                    out.line("Key type", type_name(g.profile));
                }
            }
            if own && !g.retire && device_row(g.row).is_some_and(|(device, _)| device > 0) {
                out.line("Other devices", "This adds a device. The ones that can already pay still can.");
            }
            if matches!(g.holder, Holder::Computer | Holder::OtherDevice) {
                // The words its holder shows for the key. Unlike a recovery phrase, they are public.
                out.line("Check code", check_code(&g.material).join(" "));
            }
            if !matches!(g.holder, Holder::Phone | Holder::Words) {
                out.line("Key", hex::encode0x(&g.material));
            }
            if g.words.is_some() {
                out.line("Your recovery words", "They get a payment key too. Another wallet that takes your words can then find your Safe and pay from it.");
            }
            if g.allow {
                out.line("Also allows", format!("Keys of the type {} for this wallet on this network.", type_name(g.profile)));
            }
            if g.retire {
                out.warn("This ends all earlier payment keys on this network, including the ones for shared Safes.");
            }
        }
        // open() refuses it: this phone's own payment keys come with the words' grant.
        Management::Enrol(_) => {}
        Management::Remove { keys, .. } => {
            out.0.title = "Remove a paying device".into();
            out.0.confirm_twice = true;
            let own = keys.iter().any(|(row, _)| pays_own_safe(*row));
            out.line("What this does", if own {
                "Ends these keys of one device on this network. Your other devices can still pay."
            } else {
                "Ends these keys of one device for shared Safes on this network. It doesn't end the device's key for your own Safe."
            });
            wallet(out);
            for (row, key) in keys {
                out.line(match device_row(*row) {
                    Some((_, 0)) => "Key for your own Safe",
                    Some((_, 1)) => "One-time keys",
                    _ => "Key for a shared Safe",
                }, check_code(key).join(" "));
            }
            if w.keys.iter().any(|k| k.chain == r.chain && keys.iter().any(|(_, key)| *key == k.key.public)) {
                out.warn("This phone's own payment key is one of them. It stops working on this network.");
            }
            out.warn("The computer says which keys these are, and the phone can't check it. If you don't trust this computer, end all payment keys instead.");
            out.warn("The device keeps its keys on your other networks until you remove it there too.");
        }
        Management::Configure { profile, enable } => {
            out.line("Key type", type_name(*profile));
            if *enable {
                out.0.title = "Allow a key type".into();
            } else {
                out.0.title = "Turn off a key type".into();
                out.0.confirm_twice = true;
                out.warn("This is permanent. Every key of this type stops working on this network.");
            }
        }
        Management::Retire { group, .. } => {
            out.0.confirm_twice = true;
            if *group == 1 {
                out.0.title = "End all payment keys".into();
                out.warn("This ends every payment key on this network, including the ones for shared Safes. Repeat it on each network you use.");
                if w.keys.iter().any(|k| k.chain == r.chain) {
                    out.warn("This phone's own payment keys on this network stop working too.");
                }
            } else {
                out.0.title = "Remove the guardian".into();
            }
        }
        Management::Rotate { .. } => {
            out.0.title = "Change the recovery words".into();
            out.0.confirm_twice = true;
            if out.0.next_words == NextWords::Make {
                out.line("What this does", "Makes new recovery words for this wallet. The old words keep working on this network until the computer says that the change is complete.");
                out.warn("Repeat this on each network. The computer says when every network has changed.");
            } else {
                out.line("What this does", "Moves this network to the new recovery words you already made. The older words keep working here until the computer says that the change is complete.");
                if w.words(&by.key).is_none() && by.key != r.genesis
                    && let Ok(newest) = w.newest()
                {
                    out.warn(&format!(
                        "This phone can't tell which words are newer. {} uses the words with the key {}. This phone was set up with the words with the key {}. Compare both with the extension, and go on only if this phone's words are the newer ones.",
                        network(r.chain), short(&by.key), short(&newest)
                    ));
                }
            }
            out.warn("Keep the papers with the older words. A network that hasn't changed still needs them, and one added later needs the wallet's first words.");
        }
        Management::Possess { .. } => {
            out.0.title = "Guard a wallet".into();
            out.0.confirm_twice = true;
            out.line("What this does", "Lets this phone hand that wallet to a new key if its owner loses the recovery words.");
            wallet(out);
            out.warn("Agree only if the wallet's owner asked you to.");
        }
        Management::Release(s) => {
            out.0.title = "Hand the wallet to a new key".into();
            out.0.confirm_twice = true;
            wallet(out);
            out.line("New key", hex::encode0x(&s.material));
            out.warn("Whoever holds the new key will control this wallet and everything in it. Do this only when the owner asks you, and compare the new key with the one their new phone shows.");
            let other = |(chain, era, key): &(u64, u64, Word)| (*chain, *era) == (r.chain, s.era) && *key != s.material;
            if w.guardian.as_ref().is_some_and(|g| g.released.iter().any(other)) {
                out.warn("You already handed this wallet to a different key on this network. Only one of the two can take effect.");
            }
        }
        Management::Accept(_) => {
            out.0.title = "Take over a wallet".into();
            out.0.confirm_twice = true;
            out.line("What this does", "Makes this phone's recovery words the wallet's new words on this network. The earlier words and every earlier payment key stop working here.");
            wallet(out);
        }
    }
    // An unused phone is about to take over a wallet that other words made.
    if w.guardian.is_none() && r.genesis != w.genesis && !matches!(action, Management::Accept(_)) {
        out.0.confirm_twice = true;
        wallet(out);
        out.warn("Other words first made this wallet. Continue only if you changed its recovery words to the ones you use on this phone.");
    }
}

/// What a request asks for, in words for the screen. Everything comes from the bytes that are
/// signed, except the site's name, which is labelled as the computer's claim.
#[uniffi::export]
pub fn wallet_review(state: Vec<u8>, request: Vec<u8>, now: u64) -> Result<WalletReview> {
    let (w, r) = open(Secret(state), &request, now)?;
    let mut out = Show(WalletReview {
        title: String::new(),
        chain: r.chain,
        transaction: None,
        lines: Vec::new(),
        warnings: Vec::new(),
        // A guardian's key is on the phone. A manager's comes from the words each time.
        needs_words: matches!(r.body, Body::Management { .. }) && w.guardian.is_none(),
        confirm_twice: false,
        words_note: String::new(),
        next_words: NextWords::None,
        own_payment_key: matches!(
            &r.body,
            Body::Management { action: Management::Grant(Grant { holder: Holder::Phone, row, .. }), .. }
                if pays_own_safe(*row)
        ),
    });
    match &r.body {
        Body::Management { by, action, .. } => {
            let current = w.guardian.is_some() || by.key == w.newest()?;
            if matches!(action, Management::Rotate { .. }) {
                out.0.next_words = if current { NextWords::Make } else { NextWords::Type };
            }
            if !current || w.managers.len() > 1 {
                out.0.words_note = if current {
                    "Use this wallet's current recovery words."
                } else {
                    "This network still uses the words you had before you changed them. Use those older words."
                }
                .into();
            }
            show_management(&mut out, &w, &r, by, action);
        }
        Body::Vote { row, safe, site, content, .. } => {
            let k = &w.keys[w.voter(&r)?];
            let digest = r.vote_digest().map_err(refuse)?.1;
            match content {
                Content::Transaction(tx) => {
                    let at = Account { chain: r.chain, owner: r.owner, safe: *safe };
                    let shown = transfer(tx, &at).map_err(refuse)?;
                    out.0.confirm_twice = shown.raw_call;
                    out.0.transaction = Some(shown);
                }
                Content::Personal(bytes) => {
                    out.0.title = "Sign a message".into();
                    match std::str::from_utf8(bytes) {
                        Ok(text) => out.line("Message", visible(text)),
                        Err(_) => {
                            out.line("Message, not readable text", hex::encode0x(bytes));
                            out.0.confirm_twice = true;
                        }
                    }
                }
                Content::Typed(t) => {
                    out.0.title = "Sign a typed message".into();
                    out.0.confirm_twice = true;
                    out.warn("A typed message can allow someone to take tokens later, without another payment. Check each field.");
                    out.line("Type", t.primary.clone());
                    for l in t.domain.iter().chain(&t.message) {
                        out.line(&l.path, l.value.clone());
                    }
                }
            }
            if !site.is_empty() {
                out.line("Site, as the computer says", visible(site));
            }
            if !pays_own_safe(*row) {
                out.line("Approval", "One of this shared Safe's approvals. The phone can't see the other signers or how many are needed.");
            }
            let other = |(nonce, d): &(u64, Word)| Some(*nonce) == vote_nonce(&r) && *d != digest;
            if k.votes.iter().any(other) {
                out.warn("You already approved something else with this payment number. Only one of them can go through.");
            }
            out.line("Safe", checksummed(safe));
        }
    }
    out.line("Network", network(r.chain));
    Ok(out.0)
}
