//! The phone's wallet as one sealed state: the manager's public key and signing log, and every
//! payment key with its registration and log. Kotlin seals each new state and reads it back before
//! it asks for a signature. The recovery words never enter the state.
//!
//! review() shows a request. reserve() records its digests and makes a payment key if the request
//! needs one. sign() signs only digests that the state it is given already records.
use crate::{
    InputError, checksummed,
    companion_transfer::{TransferReview, transfer},
    request::{Body, Content, DEVICE, Grant, Holder, Management, Profile, Request},
};
use std::sync::Arc;
use winterlock_core::{
    derive::{STATELESS_F_B, erc8499::{self, Derivation}},
    flat_owner::{Address, Word},
    hex,
    keccak::keccak256_parts,
    leansphincs_f::{DEFAULT_KEPT_LEVEL, Key},
    safe::Account,
    stateless::{
        DEVICE_KEY_BUDGET,
        budget::{Budget, Decision, decide, read},
        stateless_sign,
    },
};

const MAGIC: &[u8; 4] = b"WLP1";
// 200 full keys take about 5 MB, within the sealed store's 8 MB.
const MAX_KEYS: usize = 200;
/// Votes kept for each key, newest last, to warn about a second one at the same nonce.
const MAX_VOTES: usize = 200;
const KEPT: usize = 1 << (STATELESS_F_B - DEFAULT_KEPT_LEVEL);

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
    /// Record a request's digests. The same request again costs nothing: signing is deterministic.
    fn record(&mut self, digests: &[Word]) -> Result<()> {
        if self.last == digests {
            return Ok(());
        }
        let mut b = Budget { limit: DEVICE_KEY_BUDGET, count: self.count, last: self.last.last().copied() };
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

struct PaymentKey {
    /// What it was made for, so a repeated request finds the same key.
    place: Word,
    chain: u64,
    row: u128,
    plan: Word,
    stamp: Word,
    safe: Address,
    public: Word,
    seed: [u8; 32],
    /// The nodes a key stores, so that signing doesn't make it again from its seed.
    kept: Vec<[u8; 16]>,
    log: Log,
    votes: Vec<(u64, Word)>,
}

struct Wallet {
    manager: Word,
    log: Log,
    keys: Vec<PaymentKey>,
}

fn wipe(bytes: &mut [u8]) {
    bytes.fill(0);
    std::hint::black_box(bytes);
}

impl Drop for PaymentKey {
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
    fn log(&mut self) -> Result<Log> {
        let count = self.u64()?;
        let n = self.count(3)?;
        let last = (0..n).map(|_| self.take()).collect::<Result<Vec<_>>>()?;
        if count > DEVICE_KEY_BUDGET || (n as u64) > count {
            return Err(damaged());
        }
        Ok(Log { count, last })
    }
}

fn put_log(out: &mut Vec<u8>, log: &Log) {
    out.extend(log.count.to_be_bytes());
    out.extend((log.last.len() as u32).to_be_bytes());
    out.extend(log.last.as_flattened());
}

impl Wallet {
    fn decode(bytes: &[u8]) -> Result<Self> {
        let mut r = Input(bytes);
        if r.take::<4>()? != *MAGIC {
            return Err(damaged());
        }
        let manager = r.take()?;
        let log = r.log()?;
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
                public: r.take()?,
                seed: r.take()?,
                kept: (0..KEPT).map(|_| r.take()).collect::<Result<_>>()?,
                log: r.log()?,
                votes: Vec::new(),
            };
            for _ in 0..r.count(MAX_VOTES)? {
                k.votes.push((r.u64()?, r.take()?));
            }
            keys.push(k);
        }
        if !r.0.is_empty() {
            return Err(damaged());
        }
        Ok(Self { manager, log, keys })
    }

    fn encode(&self) -> Vec<u8> {
        // Reserved whole, so that growing never leaves a copy of a seed behind.
        let mut out = Vec::with_capacity(1_024 + self.keys.len() * (1_024 + 16 * KEPT + 40 * MAX_VOTES));
        out.extend(MAGIC);
        out.extend(self.manager);
        put_log(&mut out, &self.log);
        out.extend((self.keys.len() as u32).to_be_bytes());
        for k in &self.keys {
            out.extend(k.place);
            out.extend(k.chain.to_be_bytes());
            out.extend(k.row.to_be_bytes());
            for part in [&k.plan[..], &k.stamp, &k.safe, &k.public, &k.seed] {
                out.extend(part);
            }
            out.extend(k.kept.as_flattened());
            put_log(&mut out, &k.log);
            out.extend((k.votes.len() as u32).to_be_bytes());
            for (nonce, digest) in &k.votes {
                out.extend(nonce.to_be_bytes());
                out.extend(digest);
            }
        }
        out
    }

    fn unlocked<'a>(&self, manager: &'a Option<Arc<Manager>>) -> Result<&'a Key> {
        let manager = manager.as_ref().ok_or_else(|| refuse("This approval needs your recovery words."))?;
        if manager.0.public_key() != self.manager {
            return Err(refuse("These words belong to a different wallet."));
        }
        Ok(&manager.0)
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

/// Everything that identifies a grant except its deadline and whether the retirement is still due.
fn place(r: &Request, plan: &Word, stamp: &Word, g: &Grant) -> Result<Word> {
    let head = g.effective().map_err(refuse)?;
    Ok(keccak256_parts(&[
        b"Winterlock.phone.key.v1",
        &r.chain.to_be_bytes(),
        &r.owner,
        plan,
        stamp,
        &g.row.to_be_bytes(),
        &g.scope,
        &[g.rights],
        &head.digest,
        &head.epoch.to_be_bytes(),
        &head.writes.to_be_bytes(),
    ]))
}

/// The manager's key while its owner approves a request. Made once from the typed words, which
/// can then be forgotten. The phone never stores it.
#[derive(uniffi::Object)]
pub struct Manager(Key);

#[uniffi::export]
impl Manager {
    /// From the entropy of 24 or 12 words.
    #[uniffi::constructor]
    pub fn new(words: Vec<u8>) -> Result<Arc<Self>> {
        let words = Secret(words);
        let made = if let Ok(seed) = words.0.as_slice().try_into() {
            Derivation::Evm.phrase_key(seed)
        } else if let Ok(seed) = words.0.as_slice().try_into() {
            Derivation::Evm.phrase_key_12(seed)
        } else {
            return Err(refuse("A recovery phrase has 24 or 12 words."));
        };
        Ok(Arc::new(Self(made.map_err(|e| refuse(&e.to_string()))?)))
    }
}

fn payment_seed(random: &[u8; 32]) -> Result<[u8; 32]> {
    Derivation::Evm
        .device_root(random)
        .and_then(|root| erc8499::stateless_f_key_seed(&root))
        .map_err(|e| refuse(&e.to_string()))
}

impl PaymentKey {
    /// Reopen the key from its stored nodes, which must still give its public key.
    fn open(&self) -> Result<Key> {
        let seed = payment_seed(&self.seed)?;
        Key::from_nodes(&seed, STATELESS_F_B, DEFAULT_KEPT_LEVEL, self.kept.clone())
            .ok()
            .filter(|key| key.public_key() == self.public)
            .ok_or_else(damaged)
    }
}

/// Read a request for this wallet, and refuse the kinds this version can't finish.
fn open(state: Secret, request: &[u8], now: u64) -> Result<(Wallet, Request)> {
    let wallet = Wallet::decode(&state.0)?;
    let r = Request::parse(request, now).map_err(refuse)?;
    if r.genesis != wallet.manager {
        return Err(refuse("This request is for a different wallet."));
    }
    if let Body::Management { by, action, .. } = &r.body {
        if matches!(
            action,
            Management::Rotate { .. }
                | Management::Possess { .. }
                | Management::Release(_)
                | Management::Accept(_)
        ) {
            return Err(refuse("This version of the app can't do that yet."));
        }
        if by.key != wallet.manager || by.profile != Profile::LeanSphincsF {
            return Err(refuse("This request is for a different manager key."));
        }
    }
    Ok((wallet, r))
}

// --- the state's life ---

/// A new wallet. Keeps only the manager's public key.
#[uniffi::export]
pub fn wallet_create(manager: Arc<Manager>) -> Result<Vec<u8>> {
    let manager = manager.0.public_key();
    Ok(Wallet { manager, log: Log::default(), keys: Vec::new() }.encode())
}

/// Check that a stored state can be read.
#[uniffi::export]
pub fn wallet_check(state: Vec<u8>) -> Result<()> {
    Wallet::decode(&Secret(state).0).map(|_| ())
}

/// Whether this is the wallet's manager: whether the typed words were the right ones.
#[uniffi::export]
pub fn wallet_unlocks(state: Vec<u8>, manager: Arc<Manager>) -> Result<bool> {
    Ok(manager.0.public_key() == Wallet::decode(&Secret(state).0)?.manager)
}

/// The public code that starts a pairing. It grants nothing.
#[uniffi::export]
pub fn wallet_setup_code(state: Vec<u8>) -> Result<Vec<u8>> {
    Ok([b"WLS1".as_slice(), &Wallet::decode(&Secret(state).0)?.manager].concat())
}

/// Record everything the request asks to sign. A vote needs no manager. `fresh` is 32 new
/// random bytes, used only if this request needs a payment key that the phone hasn't made.
#[uniffi::export]
pub fn wallet_reserve(state: Vec<u8>, request: Vec<u8>, now: u64, manager: Option<Arc<Manager>>, fresh: Vec<u8>) -> Result<Vec<u8>> {
    let fresh = Secret(fresh);
    let (mut w, r) = open(Secret(state), &request, now)?;
    let Body::Management { by, action, .. } = &r.body else {
        let digest = r.vote_digest().map_err(refuse)?.1;
        let at = w.voter(&r)?;
        let k = &mut w.keys[at];
        k.log.record(&[digest])?;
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
    w.unlocked(&manager)?;
    let mut made = None;
    if let Management::Grant(g @ Grant { holder: Holder::Phone, .. }) = action {
        let place = place(&r, &by.plan, &by.stamp, g)?;
        let at = match w.keys.iter().position(|k| k.place == place) {
            Some(at) => at,
            None => {
                let seed: [u8; 32] = fresh.0.as_slice().try_into().map_err(|_| damaged())?;
                if seed == [0; 32] || w.keys.iter().any(|k| k.seed == seed) || w.keys.len() == MAX_KEYS {
                    return Err(refuse("The phone couldn't make a new payment key."));
                }
                let key = Key::new(&payment_seed(&seed)?, STATELESS_F_B, DEFAULT_KEPT_LEVEL)
                    .map_err(|e| refuse(&e.to_string()))?;
                let public = key.public_key();
                w.keys.push(PaymentKey {
                    place,
                    chain: r.chain,
                    row: g.row,
                    plan: by.plan,
                    stamp: r.registration(public).map_err(refuse)?,
                    safe: g.scope,
                    public,
                    seed,
                    kept: key.kept_nodes().to_vec(),
                    log: Log::default(),
                    votes: Vec::new(),
                });
                w.keys.len() - 1
            }
        };
        made = Some(at);
    }
    let statements = r.statements(made.map(|at| w.keys[at].public)).map_err(refuse)?;
    let of = |possession: bool| -> Vec<Word> {
        statements.iter().filter(|s| (s.op == 2) == possession).map(|s| s.digest).collect()
    };
    if let Some(at) = made {
        w.keys[at].log.record(&of(true))?;
    }
    w.log.record(&of(false))?;
    Ok(w.encode())
}

/// Sign what `state` records for this request, and return the reply. Refuses anything unrecorded.
#[uniffi::export]
pub fn wallet_sign(state: Vec<u8>, request: Vec<u8>, now: u64, manager: Option<Arc<Manager>>) -> Result<Vec<u8>> {
    let (w, r) = open(Secret(state), &request, now)?;
    let unrecorded = || refuse("The phone has no record of this approval. Scan the request again.");
    let sign = |key: &Key, log: &Log, digest: &Word| {
        if !log.last.contains(digest) {
            return Err(unrecorded());
        }
        stateless_sign(key, digest).map_err(|e| refuse(&e.to_string()))
    };
    let Body::Management { by, action, .. } = &r.body else {
        let k = &w.keys[w.voter(&r)?];
        let key = k.open()?;
        let digest = r.vote_digest().map_err(refuse)?.1;
        return Ok(r.reply(&[&sign(&key, &k.log, &digest)?]));
    };
    let manager = w.unlocked(&manager)?;
    let mut reply = Vec::new();
    let mut payment = None;
    if let Management::Grant(g) = action {
        reply.push(g.material.to_vec());
        if g.holder == Holder::Phone {
            let place = place(&r, &by.plan, &by.stamp, g)?;
            let k = w.keys.iter().find(|k| k.place == place).ok_or_else(unrecorded)?;
            let key = k.open()?;
            reply[0] = k.public.to_vec();
            payment = Some((key, k));
        }
    }
    for s in r.statements(payment.as_ref().map(|(_, k)| k.public)).map_err(refuse)? {
        reply.push(match (&payment, s.op) {
            (Some((key, k)), 2) => sign(key, &k.log, &s.digest)?,
            _ => sign(manager, &w.log, &s.digest)?,
        });
    }
    Ok(r.reply(&reply.iter().map(Vec::as_slice).collect::<Vec<_>>()))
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
    /// A payment or call, shown by its own screen.
    pub transaction: Option<TransferReview>,
    pub lines: Vec<ReviewLine>,
    pub warnings: Vec<String>,
    /// The approval needs the recovery words.
    pub needs_words: bool,
    /// The person confirms a second time, because the phone can't say what the action does.
    pub confirm_twice: bool,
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

struct Show(WalletReview);

impl Show {
    fn line(&mut self, label: &str, value: impl Into<String>) {
        self.0.lines.push(ReviewLine { label: label.into(), value: value.into() });
    }
    fn warn(&mut self, text: &str) {
        self.0.warnings.push(text.into());
    }
}

fn show_management(out: &mut Show, action: &Management, retires_votes: bool) {
    match action {
        Management::Grant(g) => {
            let own = g.row == DEVICE;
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
                        "After this, the computer can pay from your Safe without asking this phone."
                    } else {
                        "After this, the computer can approve payments of this shared Safe without asking this phone."
                    });
                }
                Holder::Guardian => {
                    out.0.title = "Add a guardian".into();
                    out.0.confirm_twice = true;
                    out.warn("A guardian can hand control of your wallet to a new key. Add only one you trust fully.");
                }
            }
            if g.holder != Holder::Guardian {
                out.line("Safe", checksummed(&g.scope));
            }
            if g.holder != Holder::Phone {
                out.line("Key", hex::encode0x(&g.material));
            }
            if g.retire {
                out.warn("This ends all earlier payment keys on this network, including the ones for shared Safes.");
            }
        }
        Management::Configure { profile, enable } => {
            let name = match profile {
                Profile::LeanSphincsF => "leanSPHINCS-f",
                Profile::LeanSphincs => "leanSPHINCS",
                Profile::D6 => "One-time keys (D6)",
            };
            out.line("Key type", name);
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
                if retires_votes {
                    out.warn("This phone's own payment keys on this network stop working too.");
                }
            } else {
                out.0.title = "Remove the guardian".into();
            }
        }
        _ => out.0.title = "Unsupported".into(),
    }
}

/// What a request asks for, in words for the screen. Everything comes from the bytes that are
/// signed, except the site's name, which is labelled as the computer's claim.
#[uniffi::export]
pub fn wallet_review(state: Vec<u8>, request: Vec<u8>, now: u64) -> Result<WalletReview> {
    let (w, r) = open(Secret(state), &request, now)?;
    let mut out = Show(WalletReview {
        title: String::new(),
        transaction: None,
        lines: Vec::new(),
        warnings: Vec::new(),
        needs_words: matches!(r.body, Body::Management { .. }),
        confirm_twice: false,
    });
    match &r.body {
        Body::Management { action, .. } => {
            show_management(&mut out, action, w.keys.iter().any(|k| k.chain == r.chain));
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
            if *row != DEVICE {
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
