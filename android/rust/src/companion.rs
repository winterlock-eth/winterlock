//! Testnet companion signer. Review is side-effect free. The Android store compares the
//! original state, commits the reservation, rotates its sealing key and reads it back.
//! Only the identical committed bytes can then unlock signing of this immutable request.
use super::{
    AdminError, AdminKey, LogKind, Logged, Signed, TransferReview, checksummed,
    companion_transfer::transfer, companion_wire as wire, replay, single_part,
};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, sync::Arc};
use winterlock_core::{
    admin::{self, AdminKeyInfo, KeyRef, Op},
    admin_owner::{self, TreePlace},
    derive::erc8499::{self, Derivation},
    hex,
    keccak::keccak256,
    keylog::{self, KeyLogStore, KeyUse, TreeRef},
    safe::{Account, decode_tx},
    stateless::DEVICE_KEY_BUDGET,
    wots,
};

type Result<T> = std::result::Result<T, AdminError>;
fn refuse(reason: impl ToString) -> AdminError {
    AdminError::Payload(reason.to_string())
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct State {
    // Authenticated by CompanionStore. v1 is always direct, v2 always uses slip44:60.
    // Older builds refuse v2. Never upgrade v1 in place or reset its usage records.
    version: u8,
    owner: [u8; 20],
    seed: [u8; 32],
    public: [u8; 32],
    salts: BTreeMap<String, [u8; 32]>,
    uses: BTreeMap<String, [u8; 32]>,
    #[serde(default)]
    messages: std::collections::BTreeSet<String>,
}

impl Drop for State {
    fn drop(&mut self) {
        self.seed.fill(0);
        for salt in self.salts.values_mut() {
            salt.fill(0);
        }
    }
}

impl State {
    fn read(bytes: &[u8]) -> Result<Self> {
        let state: Self = serde_json::from_slice(bytes)
            .map_err(|_| refuse("Unreadable companion state. Stop using this transaction key."))?;
        state.derivation()?;
        if (state.salts.len() + state.messages.len()) as u64 > DEVICE_KEY_BUDGET {
            return Err(refuse("Unsupported companion state."));
        }
        Ok(state)
    }

    fn derivation(&self) -> Result<Derivation> {
        match self.version {
            1 => Ok(Derivation::Direct),
            2 => Ok(Derivation::Evm),
            _ => Err(refuse("Unknown companion key derivation.")),
        }
    }

    fn root(&self) -> Result<erc8499::Root> {
        self.derivation()?.device_root(&self.seed).map_err(refuse)
    }

    fn bytes(&self) -> Result<Vec<u8>> {
        serde_json::to_vec(self).map_err(|_| refuse("Could not encode companion state."))
    }

    fn tree(&self, at: &TreePlace) -> Result<(wots::Tree, [u8; 32])> {
        let place = admin_owner::tree_place_digest(at);
        let salt = self
            .salts
            .get(&hex::encode(&place))
            .ok_or_else(|| refuse("This phone did not enroll that tree."))?;
        let root = self.root()?;
        let secret =
            erc8499::tree_secret_seed_in(&root, &place, wire::HEIGHT, salt).map_err(refuse)?;
        let tree = wots::Tree::create(
            &admin_owner::tree_seed(at),
            &secret,
            wire::HEIGHT,
            &wots::Prf::SIGNER,
        )
        .map_err(refuse)?;
        Ok((tree, secret))
    }
}

// Read-only. No in-memory append can produce a Recorded value for a fresh signature.
impl KeyLogStore for State {
    type Error = &'static str;
    fn find_use(
        &self,
        _: u64,
        _: &[u8; 20],
        root: &wots::Value,
        index: u64,
    ) -> std::result::Result<Option<[u8; 32]>, Self::Error> {
        Ok(self
            .uses
            .get(&format!("{}-{index}", hex::encode(root)))
            .copied())
    }
    fn append_use(&mut self, _: &KeyUse) -> std::result::Result<(), Self::Error> {
        Err("Missing durable reservation")
    }
}

fn entropy(mut random: Vec<u8>) -> Result<[u8; 32]> {
    let v = random
        .as_slice()
        .try_into()
        .map_err(|_| refuse("Expected 32 random bytes."));
    random.fill(0);
    v
}

/// Compatibility constructor for reproducing v1 installations and upgrade tests.
#[uniffi::export]
pub fn new_companion(admin: Arc<AdminKey>, random: Vec<u8>) -> Result<Vec<u8>> {
    make_companion(admin, random, Derivation::Direct)
}

/// A fresh device uses the EVM path independently of its admin key's path.
#[uniffi::export]
pub fn new_evm_companion(admin: Arc<AdminKey>, random: Vec<u8>) -> Result<Vec<u8>> {
    make_companion(admin, random, Derivation::Evm)
}

fn make_companion(admin: Arc<AdminKey>, random: Vec<u8>, path: Derivation) -> Result<Vec<u8>> {
    let seed = entropy(random)?;
    let key = erc8499::stateless_f_key(&path.device_root(&seed).map_err(refuse)?).map_err(refuse)?;
    State {
        version: match path {
            Derivation::Direct => 1,
            Derivation::Evm => 2,
        },
        owner: admin.owner,
        seed,
        public: key.public_key(),
        salts: BTreeMap::new(),
        uses: BTreeMap::new(),
        messages: Default::default(),
    }
    .bytes()
}

#[derive(uniffi::Record)]
pub struct CompanionIdentity {
    pub qr: String,
    pub recovery_qr: String,
    pub key: String,
}

#[uniffi::export]
pub fn companion_identity(admin: Arc<AdminKey>, mut state: Vec<u8>) -> Result<CompanionIdentity> {
    let saved = State::read(&state);
    state.fill(0);
    let s = saved?;
    if admin.owner != s.owner {
        return Err(refuse("This transaction key belongs to a different owner."));
    }
    let info = AdminKeyInfo {
        key: KeyRef::f(admin.key.public_key()),
        owner: s.owner,
    };
    let bytes = [s.public.as_slice(), &info.to_cbor()].concat();
    Ok(CompanionIdentity {
        recovery_qr: ur::ur::encode(&bytes, &ur::Type::Custom(wire::RECOVER)).to_uppercase(),
        qr: ur::ur::encode(&bytes, &ur::Type::Custom(wire::SETUP)).to_uppercase(),
        key: hex::encode0x(&s.public),
    })
}

fn check_pairing(k: &AdminKey, log: &[Logged], req: &wire::Request<'_>) -> Result<()> {
    let at = &req.at;
    let active = replay(log)?.ok_or_else(|| refuse("Pair this phone first."))?;
    if active.key != k.key.public_key() || active.owner != at.owner || active.moving.is_some() {
        return Err(refuse("This owner does not have an active admin session."));
    }
    let mut paired = false;
    for line in log
        .iter()
        .filter(|l| l.kind == LogKind::Signed && l.number >= u64::from(at.setting))
    {
        let resp = admin::Response::from_cbor(&line.answer).map_err(refuse)?;
        match resp.op {
            Op::Set { slot, key, .. } if slot == at.slot => {
                if resp.number != u64::from(at.setting)
                    || resp.owner != at.owner
                    || resp.signer != KeyRef::f(active.key)
                    || key != KeyRef::f(req.key)
                    || !admin::check(&resp).map_err(refuse)?.signature
                {
                    return Err(refuse("This slot or pairing has changed."));
                }
                paired = true;
            }
            Op::Update { .. } => return Err(refuse("Admin changes require a new pairing.")),
            _ => {}
        }
    }
    if !paired {
        return Err(refuse(
            "No matching signed pairing for that slot and operation number.",
        ));
    }
    Ok(())
}

#[derive(Clone, uniffi::Record)]
pub struct CompanionDetails {
    pub network: String,
    pub owner: String,
    pub safe: String,
    pub slot: u8,
    pub setting: u32,
    pub start: u64,
    pub root: String,
    pub digest: String,
    pub repeat: bool,
    pub transfer: Option<TransferReview>,
    pub message: Option<crate::MessageReview>,
}

#[derive(uniffi::Object)]
pub struct CompanionReview {
    request: Vec<u8>,
    before: [u8; 32],
    reservation: Vec<u8>,
    details: CompanionDetails,
}

impl Drop for CompanionReview {
    fn drop(&mut self) {
        self.reservation.fill(0);
    }
}

fn tree_ref(at: &TreePlace, root: wots::Value) -> TreeRef {
    TreeRef {
        chain: at.chain,
        safe: at.safe,
        root,
        start: at.start,
        height: wire::HEIGHT,
    }
}

#[uniffi::export]
pub fn review_companion(
    admin: Arc<AdminKey>,
    log: Vec<Logged>,
    mut state: Vec<u8>,
    text: String,
    random: Vec<u8>,
) -> Result<Arc<CompanionReview>> {
    let result = (|| {
        let raw = request_bytes(&text, wire::REQUEST)?;
        let r = wire::parse(&raw).map_err(refuse)?;
        check_pairing(&admin, &log, &r)?;
        preview(&admin, &state, raw, random)
    })();
    state.fill(0);
    result
}

fn request_bytes(text: &str, kind: &str) -> Result<Vec<u8>> {
    if text.len() > 1700 || !text.is_ascii() {
        return Err(refuse("Invalid companion QR size or encoding."));
    }
    single_part(text, kind)
}

// A first pairing can preview the tree before the admin signature exists. That preview stays
// private to CompanionPairReview, which requires the recorded pairing to reserve or sign.
fn preview(
    admin: &AdminKey,
    state: &[u8],
    raw: Vec<u8>,
    random: Vec<u8>,
) -> Result<Arc<CompanionReview>> {
    let before = keccak256(state);
    let mut s = State::read(state)?;
    let r = wire::parse(&raw).map_err(refuse)?;
    let at = &r.at;
    if r.key != s.public
        || at.owner != s.owner
        || admin.owner != s.owner
        || at.safe == [0; 20]
        || at.safe == at.owner
    {
        return Err(refuse("Wrong transaction key, owner or Safe."));
    }
    let network = match at.chain {
        11155111 => "Sepolia (11155111)",
        421614 => "Arbitrum Sepolia (421614)",
        11155420 => "OP Sepolia (11155420)",
        _ => return Err(refuse("Testnets only.")),
    };
    let account = Account { chain: at.chain, owner: at.owner, safe: at.safe };
    let id = hex::encode(&admin_owner::tree_place_digest(at));
    let mut message = None;
    let (root, digest, repeat, payment) = if let Some(m) = &r.message {
        message = Some(crate::companion_message::inspect(&account, m).map_err(refuse)?);
        let digest = admin_owner::message_key_digest(
            at.chain, &at.owner, &at.safe, at.slot, at.setting, &m.hash,
        )
        .map_err(refuse)?;
        let repeat = !s.messages.insert(hex::encode(&digest));
        if (s.salts.len() + s.messages.len()) as u64 > DEVICE_KEY_BUDGET {
            return Err(refuse(
                "This transaction key has exhausted its signature budget.",
            ));
        }
        ([0; wots::N], digest, repeat, None)
    } else if let Some((expected, fields)) = r.transaction {
        let tx = decode_tx(fields).map_err(refuse)?;
        let mut payment = transfer(&tx, &account).map_err(refuse)?;
        let hash = tx.hash(at.chain, &at.safe);
        let nonce = payment.nonce;
        let pick = keylog::pick_slot(&s, &tree_ref(at, expected), nonce, &hash).map_err(refuse)?;
        // The browser may never have received the first QR response. Enforce
        // the reserve on the device before returning a review or writing state.
        if pick.slot == 1 && !pick.already && !payment.cancel {
            return Err(refuse(
                "The last key at this nonce is reserved for cancellation.",
            ));
        }
        let index = keylog::key_index(nonce, at.start, pick.slot, wire::HEIGHT).map_err(refuse)?;
        let (tree, mut secret) = s.tree(at)?;
        secret.fill(0);
        if tree.root != expected {
            return Err(refuse("The QR names a different tree."));
        }
        payment.second = pick.slot == 1;
        s.uses
            .insert(format!("{}-{index}", hex::encode(&expected)), hash);
        (expected, hash, pick.already, Some(payment))
    } else {
        let repeat = s.salts.contains_key(&id);
        if !repeat {
            if (s.salts.len() + s.messages.len()) as u64 >= DEVICE_KEY_BUDGET {
                return Err(refuse(
                    "This transaction key has exhausted its certificate budget.",
                ));
            }
            s.salts.insert(id, entropy(random)?);
        }
        let (tree, mut secret) = s.tree(at)?;
        secret.fill(0);
        let digest = admin_owner::tree_digest(at, &tree.root, wire::HEIGHT).map_err(refuse)?;
        (tree.root, digest, repeat, None)
    };
    let details = CompanionDetails {
        network: network.into(),
        owner: checksummed(&at.owner),
        safe: checksummed(&at.safe),
        slot: at.slot,
        setting: at.setting,
        start: at.start,
        root: if message.is_some() {
            String::new()
        } else {
            hex::encode0x(&root)
        },
        message,
        digest: hex::encode0x(&digest),
        repeat,
        transfer: payment,
    };
    Ok(Arc::new(CompanionReview {
        request: raw,
        before,
        reservation: s.bytes()?,
        details,
    }))
}

/// First personal wallet only. Both authorizations are reviewed together but the two
/// stores still commit in order, even after an interrupted approval.
#[derive(uniffi::Object)]
pub struct CompanionPairReview {
    admin: Arc<AdminKey>,
    request: Arc<super::Request>,
    history: Vec<Logged>,
    enrollment: Arc<CompanionReview>,
}

#[uniffi::export]
pub fn review_companion_pair(
    admin: Arc<AdminKey>,
    log: Vec<Logged>,
    mut state: Vec<u8>,
    text: String,
    random: Vec<u8>,
) -> Result<Arc<CompanionPairReview>> {
    let result = (|| {
        let raw = request_bytes(&text, wire::PAIR_REQUEST)?;
        let (cbor, header) = wire::parse_pair(&raw).map_err(refuse)?;
        let request = Arc::new(super::Request {
            inner: admin::Request::from_cbor(cbor).map_err(refuse)?,
        });
        if !matches!(
            admin.verdict(log.clone(), request.clone())?,
            super::Verdict::Sign
        ) {
            return Err(refuse("This phone cannot authorize that pairing."));
        }
        let review = CompanionPairReview {
            enrollment: preview(&admin, &state, header.to_vec(), random)?,
            admin,
            request,
            history: log,
        };
        if !review.history.is_empty() {
            review.recorded_pairing(&review.history)?;
        }
        Ok(Arc::new(review))
    })();
    state.fill(0);
    result
}

impl CompanionPairReview {
    fn recorded_pairing<'a>(&self, log: &'a [Logged]) -> Result<&'a [u8]> {
        let [line] = log else {
            return Err(refuse("Expected only the first pairing in the admin history."));
        };
        if line.request != self.request.inner.to_cbor()
            || !self.admin.recorded(
                log.to_vec(),
                self.request.clone(),
                super::logged_answer(line.clone())?,
            )?
        {
            return Err(refuse("The stored pairing does not match this review."));
        }
        let header = wire::parse(&self.enrollment.request).map_err(refuse)?;
        check_pairing(&self.admin, log, &header)?;
        Ok(&line.answer)
    }
}

#[uniffi::export]
impl CompanionPairReview {
    pub fn pairing(&self) -> super::RequestView {
        self.request.view()
    }

    pub fn details(&self) -> CompanionDetails {
        self.enrollment.details()
    }

    /// Called only on approval, inside the companion store lock. A retry reuses the saved
    /// admin answer, including when a crash preceded the first tree reservation.
    pub fn pairing_records(&self, log: Vec<Logged>, mut current: Vec<u8>) -> Result<Vec<Logged>> {
        let matches = keccak256(&current) == self.enrollment.before;
        current.fill(0);
        if !matches || self.history != log {
            return Err(refuse("Pairing state changed. Scan and review again."));
        }
        if !log.is_empty() {
            self.recorded_pairing(&log)?;
            return Ok(vec![]);
        }
        let signed = self.admin.sign(self.request.clone(), None)?;
        self.admin.log_records(log, self.request.clone(), signed)
    }

    pub fn reserve(&self, log: Vec<Logged>, current: Vec<u8>) -> Result<Vec<u8>> {
        self.recorded_pairing(&log)?;
        self.enrollment.reserve(current)
    }

    pub fn sign_reserved(&self, log: Vec<Logged>, committed: Vec<u8>) -> Result<Arc<Signed>> {
        let pairing = self.recorded_pairing(&log)?;
        let certificate = self.enrollment.sign_reserved(committed)?;
        let answer = wire::pair_answer(pairing, &certificate.cbor).map_err(refuse)?;
        Signed::with_type(answer, wire::PAIR_ANSWER)
    }
}

#[uniffi::export]
impl CompanionReview {
    pub fn details(&self) -> CompanionDetails {
        self.details.clone()
    }

    /// The caller checks the admin session and writes these bytes only on explicit approval.
    pub fn reserve(&self, mut current: Vec<u8>) -> Result<Vec<u8>> {
        let matches = keccak256(&current) == self.before;
        current.fill(0);
        if !matches {
            return Err(refuse("Companion state changed. Scan and review again."));
        }
        Ok(self.reservation.clone())
    }

    /// Supplied only by the store after a synced write, authenticated readback and key rotation.
    pub fn sign_reserved(&self, mut committed: Vec<u8>) -> Result<Arc<Signed>> {
        let matches = committed == self.reservation;
        committed.fill(0);
        if !matches {
            return Err(refuse("The saved reservation does not match this review."));
        }
        let mut s = State::read(&self.reservation)?;
        let r = wire::parse(&self.request).map_err(refuse)?;
        let at = &r.at;
        let mut reply = keccak256(&self.request).to_vec();
        if let Some(m) = r.message {
            let digest = admin_owner::message_key_digest(
                at.chain, &at.owner, &at.safe, at.slot, at.setting, &m.hash,
            )
            .map_err(refuse)?;
            if !s.messages.contains(&hex::encode(&digest)) {
                return Err(refuse("Message reservation missing."));
            }
            let key = erc8499::stateless_f_key(&s.root()?).map_err(refuse)?;
            if key.public_key() != r.key {
                return Err(refuse("The device public key changed."));
            }
            reply.extend(
                admin_owner::sign_message(
                    &key, at.chain, &at.owner, &at.safe, at.slot, at.setting, &m.hash,
                )
                .map_err(refuse)?,
            );
            return Signed::with_type(reply, wire::ANSWER);
        }
        let (tree, mut secret) = s.tree(at)?;
        if let Some((expected, fields)) = r.transaction {
            if expected != tree.root {
                return Err(refuse("The key tree changed."));
            }
            let tx = decode_tx(fields).map_err(refuse)?;
            let nonce = tx.nonce.to_u64().ok_or_else(|| refuse("Invalid nonce."))?;
            let rec = keylog::record(
                &mut s,
                &tree_ref(at, tree.root),
                nonce,
                &tx.hash(at.chain, &at.safe),
            )
            .map_err(refuse)?;
            reply.extend(
                admin_owner::sign_transaction(&rec, &tree, &secret, at.slot, &tx)
                    .map_err(refuse)?,
            );
        } else {
            let key = erc8499::stateless_f_key(&s.root()?).map_err(refuse)?;
            if key.public_key() != r.key {
                return Err(refuse("The device public key changed."));
            }
            reply.extend(tree.root);
            reply.extend(
                admin_owner::sign_tree(&key, at, &tree.root, wire::HEIGHT).map_err(refuse)?,
            );
        }
        secret.fill(0);
        Signed::with_type(reply, wire::ANSWER)
    }
}
