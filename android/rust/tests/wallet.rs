//! The wallet state from words to signatures. Requests are encoded here from the protocol
//! document, and every proof is checked against the digest that the parser gives.
use winterlock_admin::{
    request::{By, DEVICE, GUARDIAN, Request, TEAM, WORDS, pays_own_safe},
    wallet::{
        Manager, NextWords, guardian_create, wallet_about, wallet_check, wallet_create, wallet_reserve, wallet_review,
        wallet_setup_code, wallet_sign,
    },
};
use std::sync::{Arc, LazyLock};
use winterlock_core::{
    U256, keccak::keccak256, leansphincs_f::verify, leansphincs160::{check_code, verify_proof}, leansphincs160_budget::DEVICE_LIMIT, safe::SafeTx, slip28,
};

const CHAIN: u64 = 11_155_111;
const NOW: u64 = 1_800_000_000;
const PROOF: usize = 4_660;
/// A proof by a key of the 160 type: its 40-byte public key and the signature.
const PROOF_160: usize = 6_812;
/// The 160 type in a request.
const L160: u8 = 4;
static MANAGER: LazyLock<Arc<Manager>> = LazyLock::new(|| Manager::new(vec![7; 32]).unwrap());
static OTHER: LazyLock<Arc<Manager>> = LazyLock::new(|| Manager::new(vec![7; 16]).unwrap());
static THIRD: LazyLock<Arc<Manager>> = LazyLock::new(|| Manager::new(vec![8; 16]).unwrap());
const BASE: u64 = 84_532;
/// A head after one write.
const WRITTEN: [u8; 48] = {
    let mut head = [3; 48];
    (head[32], head[47]) = (0, 1);
    let mut i = 33;
    while i < 47 {
        head[i] = 0;
        i += 1;
    }
    head
};
const SHARED: [u8; 20] = [0x5a; 20];
/// The reply to a change of words: the next manager's key, the grant by the old one, the
/// possession, and then the new words' payment key with the next manager's grant and its possession.
const ROTATED: [usize; 6] = [32, PROOF, PROOF, 32, PROOF, PROOF_160];
/// Where a grant keeps its flags, counted from its end: before the key, the Safe, the rights and
/// the deadline. 1 retires the earlier payment keys first, 2 allows the key's type first.
const FLAGS_FROM_END: usize = 1 + 32 + 20 + 1 + 8;
type Word = [u8; 32];

struct Fixture {
    state: Vec<u8>,
    genesis: Word,
    safe: [u8; 20],
    /// The words that approve, and their key, which requests name as the signer.
    words: Arc<Manager>,
    signer: Word,
}

/// The key in a phone's setup code, after its four letters.
fn code_key(state: &[u8], letters: &[u8; 4]) -> Word {
    let code = wallet_setup_code(state.to_vec()).unwrap();
    assert_eq!(&code[..4], letters);
    code[4..].try_into().unwrap()
}

fn phone(words: &Arc<Manager>) -> Fixture {
    let state = wallet_create(words.clone()).unwrap();
    let genesis = code_key(&state, b"WLS1");
    let owner = winterlock_admin::request::member(&genesis).unwrap();
    Fixture { state, genesis, safe: winterlock_admin::request::solo_safe(&owner), words: words.clone(), signer: genesis }
}

/// What the member stores for the own payment key of the words with this entropy: the ERC's
/// default key, by the core's rule.
fn words_key(entropy: &[u8]) -> Word {
    let master = match entropy.try_into() {
        Ok(long) => slip28::phrase_master(long),
        Err(_) => slip28::phrase_master_12(entropy.try_into().unwrap()),
    };
    keccak256(&slip28::leansphincs160_key(&master.unwrap(), 0, 0).unwrap().public_key())
}

fn fixture() -> Fixture {
    phone(&MANAGER)
}

/// A management request for the wallet of `genesis`, signed by `signer`.
fn manage(kind: u8, chain: u64, genesis: &Word, signer: &Word, parts: &[&[u8]], deadline: u64) -> Vec<u8> {
    let mut out = [b"WLQ1".as_slice(), &[kind], &chain.to_be_bytes(), genesis, &[1; 32], &[2; 32], &[1], signer].concat();
    parts.iter().for_each(|p| out.extend_from_slice(p));
    out.extend(deadline.to_be_bytes());
    out
}

/// A reply's parts: the key, or nothing, and then each proof.
fn parts(request: &[u8], reply: &[u8]) -> Vec<Vec<u8>> {
    let parsed = Request::parse(request, Some(NOW)).unwrap();
    assert_eq!(&reply[..5], &[b"WLA1".as_slice(), &[parsed.kind]].concat());
    assert_eq!(reply[5..37], parsed.hash);
    let body = &reply[37..];
    let (first, rest) = body.split_at(body.len() % PROOF);
    let mut out = vec![first.to_vec()];
    out.extend(rest.chunks(PROOF).map(<[u8]>::to_vec));
    out
}

impl Fixture {
    fn manage(&self, kind: u8, parts: &[&[u8]], deadline: u64) -> Vec<u8> {
        manage(kind, CHAIN, &self.genesis, &self.signer, parts, deadline)
    }

    /// A payment key held by this phone, on a head of `epoch` without writes unless retiring.
    fn grant(&self, row: u128, scope: [u8; 20], epoch: u64, retire: bool, deadline: u64) -> Vec<u8> {
        self.grant_of(1, row, scope, epoch, retire, deadline)
    }

    /// The same for a key of the type that `profile` stands for.
    fn grant_of(&self, profile: u8, row: u128, scope: [u8; 20], epoch: u64, retire: bool, deadline: u64) -> Vec<u8> {
        let head = if retire { [vec![9; 32], epoch.to_be_bytes().to_vec(), 4u64.to_be_bytes().to_vec()].concat() }
            else { [vec![0; 32], epoch.to_be_bytes().to_vec(), vec![0; 8]].concat() };
        let rights = if pays_own_safe(row) { 24 } else { 8 };
        self.manage(1, &[&[0, profile], &row.to_be_bytes(), &head, &[retire as u8], &[0; 32], &scope, &[rights]], deadline)
    }

    fn vote(&self, kind: u8, row: u128, stamp: Word, safe: [u8; 20], content: &[u8]) -> Vec<u8> {
        [b"WLQ1".as_slice(), &[kind], &CHAIN.to_be_bytes(), &self.genesis, &[1; 32], &row.to_be_bytes(), &stamp, &safe,
            &4u16.to_be_bytes(), b"site", &(content.len() as u32).to_be_bytes(), content].concat()
    }

    /// Reserve and sign as the app does, and split the reply into its parts.
    fn approve(&mut self, request: &[u8], words: bool, fresh: u8) -> Vec<Vec<u8>> {
        parts(request, &self.reply(request, words, fresh, None))
    }

    fn reply(&mut self, request: &[u8], words: bool, fresh: u8, next: Option<&Arc<Manager>>) -> Vec<u8> {
        wallet_review(self.state.clone(), request.to_vec(), NOW).unwrap();
        let words = words.then(|| self.words.clone());
        let next = next.cloned();
        self.state = wallet_reserve(self.state.clone(), request.to_vec(), NOW, words.clone(), vec![fresh; 32], next.clone()).unwrap();
        wallet_check(self.state.clone()).unwrap();
        wallet_sign(self.state.clone(), request.to_vec(), NOW, words, next).unwrap()
    }

    /// Approve, and cut the reply's body into parts of exactly these sizes.
    fn approve_cut(&mut self, request: &[u8], words: bool, fresh: u8, sizes: &[usize]) -> Vec<Vec<u8>> {
        self.approve_cut_with(request, words, fresh, sizes, None)
    }

    fn approve_cut_with(&mut self, request: &[u8], words: bool, fresh: u8, sizes: &[usize], next: Option<&Arc<Manager>>) -> Vec<Vec<u8>> {
        let reply = self.reply(request, words, fresh, next);
        assert!(reply.len() <= winterlock_admin::request::MAX_BYTES, "the codes carry the reply");
        let mut body = &reply[37..];
        assert_eq!(body.len(), sizes.iter().sum::<usize>(), "the reply's size");
        sizes.iter().map(|n| { let (part, rest) = body.split_at(*n); body = rest; part.to_vec() }).collect()
    }

    /// Pair a key of the 160 type and check every proof. Returns what the member stores for it,
    /// and its stamp.
    fn pair_160(&mut self, request: &[u8], fresh: u8) -> (Word, Word) {
        let r = Request::parse(request, Some(NOW)).unwrap();
        // The manager's proofs after the key's: the retirement, and the permission for the type.
        let flags = request[request.len() - FLAGS_FROM_END];
        let sizes = [&[32, PROOF, PROOF_160][..], &[PROOF].repeat(flags.count_ones() as usize)].concat();
        let parts = self.approve_cut(request, true, fresh, &sizes);
        let material: Word = parts[0].as_slice().try_into().unwrap();
        let statements = r.statements(Some(material), None).unwrap();
        assert_eq!(statements.len(), parts.len() - 1);
        for (s, proof) in statements.iter().zip(&parts[1..]) {
            let good = if s.op == 2 { verify_proof(&material, &s.digest, proof) } else { verify(&self.signer, &s.digest, proof) };
            assert!(good, "op {}", s.op);
        }
        // What the member stores is the hash of the public key at the front of the key's proof.
        assert_eq!(keccak256(&parts[2][..40]), material);
        (material, r.registration(material).unwrap())
    }

    /// Where the state keeps the count of a stored key's signatures, for a key with `kept` bytes
    /// of nodes. The key's 32 bytes come first, then its seed and its nodes.
    fn count_at(&self, key: &Word, kept: usize) -> usize {
        self.state.windows(32).position(|w| w == key).unwrap() + 64 + kept
    }

    fn count(&self, key: &Word, kept: usize) -> u64 {
        let at = self.count_at(key, kept);
        u64::from_be_bytes(self.state[at..at + 8].try_into().unwrap())
    }

    /// Pair this phone's key at `row` and check every proof. Returns its public key and stamp.
    fn pair(&mut self, request: &[u8], fresh: u8) -> (Word, Word) {
        let parts = self.approve(request, true, fresh);
        let made: Word = parts[0].as_slice().try_into().unwrap();
        let r = Request::parse(request, Some(NOW)).unwrap();
        let statements = r.statements(Some(made), None).unwrap();
        assert_eq!(statements.len(), parts.len() - 1);
        for (s, proof) in statements.iter().zip(&parts[1..]) {
            let key = if s.op == 2 { made } else { self.signer };
            assert!(verify(&key, &s.digest, proof), "op {}", s.op);
        }
        (made, r.registration(made).unwrap())
    }
}

fn pay(value: u64, nonce: u64) -> Vec<u8> {
    encode(&SafeTx { to: [3; 20], value: U256::from_u64(value), nonce: U256::from_u64(nonce), ..SafeTx::default() })
}

fn encode(t: &SafeTx) -> Vec<u8> {
    [&t.to[..], &t.value.0, &[t.operation as u8], &t.safe_tx_gas.0, &t.base_gas.0, &t.gas_price.0, &t.gas_token,
        &t.refund_receiver, &t.nonce.0, &t.data].concat()
}

#[test]
fn pairs_and_pays_and_repeats_the_same_bytes() {
    let mut f = fixture();
    let first = f.grant(DEVICE, f.safe, 0, false, NOW + 3600);
    let (key, stamp) = f.pair(&first, 1);
    let paired = f.state.clone();
    // A lost reply: the same request, or one with a new deadline, gives the same key.
    let once = wallet_sign(paired.clone(), first.clone(), NOW, Some(MANAGER.clone()), None).unwrap();
    assert_eq!(f.pair(&first, 2), (key, stamp));
    assert_eq!(f.state, paired, "a repeat records nothing");
    assert_eq!(wallet_sign(f.state.clone(), first, NOW, Some(MANAGER.clone()), None).unwrap(), once);
    assert_eq!(f.pair(&f.grant(DEVICE, f.safe, 0, false, NOW + 3700), 2), (key, stamp));

    let request = f.vote(0x10, DEVICE, stamp, f.safe, &pay(5, 7));
    let review = wallet_review(f.state.clone(), request.clone(), NOW).unwrap();
    assert!(!review.needs_words && !review.confirm_twice && review.warnings.is_empty());
    assert_eq!(review.transaction.unwrap().value_wei, "5");
    // Nothing is signed before it is recorded.
    assert!(wallet_sign(f.state.clone(), request.clone(), NOW, None, None).is_err());
    let proof = &f.approve(&request, false, 0)[1..];
    let digest = Request::parse(&request, Some(NOW)).unwrap().vote_digest().unwrap().1;
    assert!(proof.len() == 1 && verify(&key, &digest, &proof[0]));
    assert!(wallet_review(f.state.clone(), request, NOW).unwrap().warnings.is_empty());

    // Another payment with the same number warns. The next number doesn't.
    let other = f.vote(0x10, DEVICE, stamp, f.safe, &pay(6, 7));
    assert_eq!(wallet_review(f.state.clone(), other, NOW).unwrap().warnings.len(), 1);
    let next = f.vote(0x10, DEVICE, stamp, f.safe, &pay(6, 8));
    assert!(wallet_review(f.state.clone(), next, NOW).unwrap().warnings.is_empty());

    let message = f.vote(0x11, DEVICE, stamp, f.safe, "Hello\n\u{202e}evil".as_bytes());
    let shown = wallet_review(f.state.clone(), message.clone(), NOW).unwrap();
    assert_eq!(shown.lines[0].value, "Hello\n\\u{202e}evil");
    let digest = Request::parse(&message, Some(NOW)).unwrap().vote_digest().unwrap().1;
    assert!(verify(&key, &digest, &f.approve(&message, false, 0)[1]));
}

#[test]
fn a_shared_safe_and_a_replacement_get_their_own_keys() {
    let mut f = fixture();
    let (own, stamp) = f.pair(&f.grant(DEVICE, f.safe, 0, false, NOW + 3600), 1);
    let (team, team_stamp) = f.pair(&f.grant(TEAM, SHARED, 3, false, NOW + 3600), 2);
    assert_ne!((own, stamp), (team, team_stamp));
    let vote = f.vote(0x10, TEAM, team_stamp, SHARED, &pay(1, 0));
    let shown = wallet_review(f.state.clone(), vote.clone(), NOW).unwrap();
    assert!(shown.lines.iter().any(|l| l.label == "Approval"));
    let digest = Request::parse(&vote, Some(NOW)).unwrap().vote_digest().unwrap().1;
    assert!(verify(&team, &digest, &f.approve(&vote, false, 0)[1]));
    // A key signs only in the exact place it was made for.
    for bad in [
        f.vote(0x10, TEAM, stamp, SHARED, &pay(1, 0)),
        f.vote(0x10, TEAM + 1, team_stamp, SHARED, &pay(1, 0)),
        f.vote(0x10, TEAM, team_stamp, [0x5b; 20], &pay(1, 0)),
        f.vote(0x10, DEVICE, team_stamp, f.safe, &pay(1, 0)),
    ] {
        assert!(wallet_review(f.state.clone(), bad.clone(), NOW).is_err());
        assert!(wallet_reserve(f.state.clone(), bad, NOW, None, vec![], None).is_err());
    }
    // Three proofs: grant, possession, retirement. If only the retirement lands, the extension
    // asks again on the empty head of the next epoch, and the phone returns the same new key.
    let replacing = f.grant(DEVICE, f.safe, 5, true, NOW + 3600);
    let (new, new_stamp) = f.pair(&replacing, 3);
    assert_ne!(new, own);
    let resumed = f.grant(DEVICE, f.safe, 6, false, NOW + 3600);
    assert_eq!(f.pair(&resumed, 4), (new, new_stamp));
    // The wrong epoch is another place, so another key.
    assert_ne!(f.pair(&f.grant(DEVICE, f.safe, 7, false, NOW + 3600), 5).0, new);
}

#[test]
fn refuses_other_words_wallets_and_damage() {
    let f = fixture();
    assert!(Manager::new(vec![7; 24]).is_err());
    let grant = f.grant(DEVICE, f.safe, 0, false, NOW + 3600);
    let reserve = |state: &[u8], request: &[u8], words: &Arc<Manager>, fresh: Vec<u8>| {
        wallet_reserve(state.to_vec(), request.to_vec(), NOW, Some(words.clone()), fresh, None)
    };
    // 12 words made of the same bytes are another wallet.
    assert!(reserve(&f.state, &grant, &OTHER, vec![1; 32]).is_err());
    assert!(reserve(&f.state, &grant, &MANAGER, vec![0; 32]).is_err());
    assert!(reserve(&f.state, &grant, &MANAGER, vec![]).is_err());
    let paired = reserve(&f.state, &grant, &MANAGER, vec![1; 32]).unwrap();
    // Two places never share a seed.
    assert!(reserve(&paired, &f.grant(TEAM, SHARED, 0, false, NOW + 3600), &MANAGER, vec![1; 32]).is_err());
    // Another phone's words didn't sign this request, so that phone refuses it.
    assert!(wallet_review(phone(&OTHER).state, grant.clone(), NOW).is_err());
    // An approval that wasn't recorded, and one that expired after it was.
    assert!(wallet_sign(f.state.clone(), grant.clone(), NOW, Some(MANAGER.clone()), None).is_err());
    assert!(wallet_sign(paired.clone(), grant, NOW + 3600, Some(MANAGER.clone()), None).is_err());
    for cut in [0, 3, 40, paired.len() - 1] {
        assert!(wallet_check(paired[..cut].to_vec()).is_err());
    }
    assert!(wallet_check([paired, vec![0]].concat()).is_err());
    // A state of an earlier test version isn't damage. The phone says what it is.
    for old in [b"WLP1", b"WLP2", b"WLP3"] {
        let e = wallet_setup_code([old.as_slice(), &f.state[4..]].concat()).unwrap_err();
        assert!(format!("{e:?}").contains("earlier test version"), "{e:?}");
    }
}

/// The words make the manager by the path that the core records for new wallets, and it differs
/// from the one of the earlier test versions.
#[test]
fn the_words_make_the_recorded_manager() {
    use winterlock_core::derive::erc8499::Derivation;
    for (words, long) in [(&*MANAGER, true), (&*OTHER, false)] {
        let key = |d: Derivation| if long { d.phrase_key(&[7; 32]) } else { d.phrase_key_12(&[7; 16]) }.unwrap().public_key();
        assert_eq!(phone(words).genesis, key(Derivation::Slip28));
        assert_ne!(phone(words).genesis, key(Derivation::Evm));
    }
}

/// The words' own payment key comes with the first key of this phone, in the same approval.
#[test]
fn the_words_get_a_payment_key() {
    for (words, entropy) in [(&*MANAGER, vec![7; 32]), (&*OTHER, vec![7; 16])] {
        let mut f = phone(words);
        let plain = f.grant_of(L160, DEVICE, f.safe, 0, false, NOW + 3600);
        let (body, deadline) = plain.split_at(plain.len() - 8);
        let request = flagged([body, &[0; 48], deadline].concat(), 48, 4);
        let shown = wallet_review(f.state.clone(), request.clone(), NOW).unwrap();
        assert!(shown.needs_words && shown.own_payment_key && !shown.confirm_twice && shown.warnings.is_empty());
        assert!(shown.lines.iter().any(|l| l.label == "Your recovery words"));

        let once = f.reply(&request, true, 1, None);
        let state = f.state.clone();
        let parts = f.approve_cut(&request, true, 2, &[32, PROOF, PROOF_160, 32, PROOF, PROOF_160]);
        assert_eq!(f.state, state, "a repeat makes no other key and records nothing");
        assert_eq!(once[37..], parts.concat());
        let (made, own): (Word, Word) = (parts[0].as_slice().try_into().unwrap(), parts[3].as_slice().try_into().unwrap());
        assert_eq!(own, words_key(&entropy));
        let r = Request::parse(&request, Some(NOW)).unwrap();
        let statements = r.statements(Some(made), Some(own)).unwrap();
        assert_eq!(statements.iter().map(|s| (s.by, s.op)).collect::<Vec<_>>(), [(By::Signer, 1), (By::Made, 2), (By::Signer, 1), (By::Words, 2)]);
        for (s, proof) in statements.iter().zip([&parts[1], &parts[2], &parts[4], &parts[5]]) {
            assert!(match s.by {
                By::Signer => verify(&f.signer, &s.digest, proof),
                By::Made => verify_proof(&made, &s.digest, proof),
                By::Words => verify_proof(&own, &s.digest, proof),
            });
        }
        // The phone's own key is the one that the request without the flag gives.
        assert_eq!(f.pair_160(&plain, 3).0, made);

        // By itself, for a network where it is missing: the same key, and the permission if asked.
        for flags in [0, 2] {
            let alone = f.manage(1, &[&[4, L160], &WORDS.to_be_bytes(), &[0; 48], &[flags], &[0; 32], &f.safe, &[8]], NOW + 3600);
            let shown = wallet_review(f.state.clone(), alone.clone(), NOW).unwrap();
            assert!(shown.needs_words && !shown.own_payment_key && shown.title.contains("recovery words' payment key"));
            assert!(shown.lines.iter().all(|l| l.label != "Key" && l.label != "Check code"));
            let sizes = [&[32, PROOF, PROOF_160][..], if flags == 2 { &[PROOF] } else { &[] }].concat();
            let got = f.approve_cut(&alone, true, 0, &sizes);
            assert_eq!(got[..3], parts[3..], "the same head and deadline give the same bytes");
            let r = Request::parse(&alone, Some(NOW)).unwrap().statements(None, Some(own)).unwrap();
            assert!(got.get(3).is_none_or(|proof| verify(&f.signer, &r[2].digest, proof)));
            // Only this wallet's words make it.
            assert!(wallet_reserve(f.state.clone(), alone.clone(), NOW, Some(THIRD.clone()), vec![], None).is_err());
            assert!(wallet_sign(phone(words).state, alone, NOW, Some(words.clone()), None).is_err(), "nothing recorded");
        }
        // The phone never pays with it.
        let vote = f.vote(0x10, WORDS, [2; 32], f.safe, &pay(1, 0));
        assert!(wallet_review(f.state.clone(), vote, NOW).is_err());
    }
}

#[test]
fn risky_management_is_confirmed_twice() {
    let f = fixture();
    let review = |request: Vec<u8>| wallet_review(f.state.clone(), request, NOW).unwrap();
    let head = [0; 48];
    let computer = f.manage(1, &[&[1, 1], &DEVICE.to_be_bytes(), &head, &[0], &[6; 32], &f.safe, &[24]], NOW + 60);
    let retire = f.manage(4, &[&1u64.to_be_bytes(), &0u64.to_be_bytes()], NOW + 60);
    let disable = f.manage(2, &[&[3, 0]], NOW + 60);
    for request in [computer, retire, disable] {
        let r = review(request);
        assert!(r.needs_words && r.confirm_twice && !r.warnings.is_empty(), "{}", r.title);
    }
    assert!(!review(f.grant(DEVICE, f.safe, 0, false, NOW + 60)).confirm_twice);
    // Only this phone's key for the wallet's own Safe may skip a second typing after setup.
    assert!(review(f.grant(DEVICE, f.safe, 0, false, NOW + 60)).own_payment_key);
    assert!(review(f.grant(DEVICE, f.safe, 2, true, NOW + 60)).own_payment_key);
    for other in [
        f.grant(TEAM, SHARED, 0, false, NOW + 60),
        f.manage(1, &[&[1, 1], &DEVICE.to_be_bytes(), &head, &[0], &[6; 32], &f.safe, &[24]], NOW + 60),
        f.manage(4, &[&1u64.to_be_bytes(), &0u64.to_be_bytes()], NOW + 60),
        f.manage(2, &[&[3, 0]], NOW + 60),
        f.manage(3, &[&WRITTEN, &[1], &WRITTEN, &f.safe], NOW + 60),
    ] {
        assert!(!review(other).own_payment_key);
    }
}

#[test]
fn changes_the_words_one_network_at_a_time() {
    let mut f = fixture();
    let old = f.genesis;
    let new = phone(&OTHER).genesis;
    let rotate = f.manage(3, &[&WRITTEN, &[1], &WRITTEN, &f.safe], NOW + 3600);
    let shown = wallet_review(f.state.clone(), rotate.clone(), NOW).unwrap();
    assert!(shown.needs_words && shown.confirm_twice && shown.words_note.is_empty());
    assert_eq!((shown.next_words, shown.chain), (NextWords::Make, CHAIN));
    let reserve = |state: &[u8], request: &[u8], words: &Arc<Manager>, next: Option<&Arc<Manager>>| {
        wallet_reserve(state.to_vec(), request.to_vec(), NOW, Some(words.clone()), vec![], next.cloned())
    };
    // New words are needed, and must be new. The phone can't make the original key type from words.
    assert!(reserve(&f.state, &rotate, &MANAGER, None).is_err());
    assert!(reserve(&f.state, &rotate, &MANAGER, Some(&MANAGER)).is_err());
    assert!(wallet_review(f.state.clone(), f.manage(3, &[&WRITTEN, &[2], &WRITTEN, &f.safe], NOW + 3600), NOW).is_err());

    let unchanged = f.state.clone();
    let reply = f.approve_cut_with(&rotate, true, 0, &ROTATED, Some(&OTHER));
    let words = words_key(&[7; 16]);
    assert_eq!((reply[0].as_slice(), reply[3].as_slice()), (&new[..], &words[..]));
    let r = Request::parse(&rotate, Some(NOW)).unwrap();
    let statements = r.statements(Some(new), Some(words)).unwrap();
    assert_eq!(statements.iter().map(|s| (s.by, s.op)).collect::<Vec<_>>(), [(By::Signer, 1), (By::Made, 2), (By::Made, 1), (By::Words, 2)]);
    assert!(verify(&old, &statements[0].digest, &reply[1]), "the old words grant");
    assert!(verify(&new, &statements[1].digest, &reply[2]), "the new words prove possession");
    // The new words' own payment key replaces the old words' one. The new manager grants it.
    assert!(verify(&new, &statements[2].digest, &reply[4]), "the new words grant their payment key");
    assert!(verify_proof(&words, &statements[3].digest, &reply[5]), "it proves possession");
    assert!(r.statements(Some(new), None).is_err() && r.statements(None, Some(words)).is_err());
    // The new key is stored before anything is signed with it.
    assert!(wallet_sign(unchanged, rotate.clone(), NOW, Some(MANAGER.clone()), Some(OTHER.clone())).is_err());
    assert!(wallet_sign(f.state.clone(), rotate.clone(), NOW, Some(MANAGER.clone()), Some(THIRD.clone())).is_err());
    // A lost reply: the same request again gives the same bytes and records nothing.
    let changed = f.state.clone();
    assert_eq!(f.approve_cut_with(&rotate, true, 0, &ROTATED, Some(&OTHER)), reply);
    assert_eq!(f.state, changed);

    // The next network moves to the same new words. Other new words are refused.
    let base = manage(3, BASE, &old, &old, &[&WRITTEN, &[1], &WRITTEN, &f.safe], NOW + 3600);
    let shown = wallet_review(f.state.clone(), base.clone(), NOW).unwrap();
    assert_eq!(shown.next_words, NextWords::Type);
    assert!(shown.words_note.contains("older words"), "{}", shown.words_note);
    assert!(reserve(&f.state, &base, &MANAGER, Some(&THIRD)).is_err());
    assert!(reserve(&f.state, &base, &OTHER, Some(&OTHER)).is_err(), "the request names the old words as signer");
    let on_base = f.approve_cut_with(&base, true, 0, &ROTATED, Some(&OTHER));
    assert_eq!((&on_base[0][..], &on_base[3][..]), (&new[..], &words[..]), "the same keys on each network");

    // Both sets are this wallet's words, and each signs only where a request names its key.
    assert!(MANAGER.signs(base.clone(), NOW) && !OTHER.signs(base.clone(), NOW) && !MANAGER.signs(vec![1; 9], NOW));
    assert_eq!(code_key(&f.state, b"WLS1"), old, "the wallet's address doesn't move");
    let by_old = f.grant(DEVICE, f.safe, 0, false, NOW + 3600);
    assert!(wallet_review(f.state.clone(), by_old.clone(), NOW).unwrap().words_note.contains("older words"));
    assert!(reserve(&f.state, &by_old, &OTHER, None).is_err());
    (f.words, f.signer) = (OTHER.clone(), new);
    let by_new = f.grant(DEVICE, f.safe, 0, false, NOW + 3600);
    assert!(wallet_review(f.state.clone(), by_new.clone(), NOW).unwrap().words_note.contains("current"));
    assert!(reserve(&f.state, &by_new, &MANAGER, None).is_err());
    f.pair(&by_new, 1);
    // The newest words change again, to words the wallet never had.
    let again = f.manage(3, &[&WRITTEN, &[1], &WRITTEN, &f.safe], NOW + 3600);
    assert_eq!(wallet_review(f.state.clone(), again.clone(), NOW).unwrap().next_words, NextWords::Make);
    assert!(reserve(&f.state, &again, &OTHER, Some(&MANAGER)).is_err());
    assert_eq!(f.approve_cut_with(&again, true, 0, &ROTATED, Some(&THIRD))[0], phone(&THIRD).genesis);
}

/// A change of words signed on `chain` by the key of `words`, for the wallet whose first key is `genesis`.
fn change(chain: u64, genesis: &Word, words: &Arc<Manager>) -> Vec<u8> {
    let safe = winterlock_admin::request::solo_safe(&winterlock_admin::request::member(genesis).unwrap());
    manage(3, chain, genesis, &phone(words).genesis, &[&WRITTEN, &[1], &WRITTEN, &safe], NOW + 3600)
}

/// Approve as the app does, and return the state afterwards and the next manager's key in the reply.
fn changed(state: &[u8], request: &[u8], words: &Arc<Manager>, next: &Arc<Manager>) -> Result<(Vec<u8>, Word), String> {
    let of = |e: winterlock_admin::InputError| e.to_string();
    let state = wallet_reserve(state.to_vec(), request.to_vec(), NOW, Some(words.clone()), vec![], Some(next.clone())).map_err(of)?;
    wallet_check(state.clone()).unwrap();
    let reply = wallet_sign(state.clone(), request.to_vec(), NOW, Some(words.clone()), Some(next.clone())).map_err(of)?;
    let signed = wallet_sign(state.clone(), request.to_vec(), NOW, Some(words.clone()), Some(next.clone())).unwrap();
    assert_eq!(reply, signed);
    let key: Word = reply[37..69].try_into().unwrap();
    let r = Request::parse(request, Some(NOW)).unwrap();
    let statements = r.statements(Some(key), Some(reply[37 + 32 + 2 * PROOF..][..32].try_into().unwrap())).unwrap();
    assert!(verify(&phone(words).genesis, &statements[0].digest, &reply[69..69 + PROOF]), "the words that the network uses grant");
    assert!(verify(&key, &statements[1].digest, &reply[69 + PROOF..69 + 2 * PROOF]), "the new words prove possession");
    Ok((state, key))
}

/// The phone is lost after one network changed from MANAGER to OTHER. The others follow on a new
/// phone, whichever of the two sets of words that one is set up with.
#[test]
fn a_new_phone_finishes_a_change_of_words() {
    let (old, new) = (phone(&MANAGER).genesis, phone(&OTHER).genesis);
    let request = change(BASE, &old, &MANAGER);
    let review = |state: &[u8], request: &[u8]| wallet_review(state.to_vec(), request.to_vec(), NOW);

    // With the newer words: the network's words are older, and the phone learns their key.
    let fresh = phone(&OTHER).state;
    let shown = review(&fresh, &request).unwrap();
    assert_eq!(shown.next_words, NextWords::Type);
    assert!(shown.words_note.contains("older words") && shown.confirm_twice && shown.warnings.len() == 2, "{:?}", shown.warnings);
    assert!(wallet_sign(fresh.clone(), request.clone(), NOW, Some(MANAGER.clone()), Some(OTHER.clone())).is_err(), "nothing is signed unrecorded");
    assert!(changed(&fresh, &request, &THIRD, &OTHER).is_err() && changed(&fresh, &request, &MANAGER, &THIRD).is_err());
    let (state, key) = changed(&fresh, &request, &MANAGER, &OTHER).unwrap();
    assert_eq!(key, new);
    assert_eq!(changed(&state, &request, &MANAGER, &OTHER).unwrap(), (state.clone(), new), "a retry records nothing");
    assert_eq!(code_key(&state, b"WLS1"), old, "it holds the wallet of the first words now");
    assert_eq!(wallet_about(state.clone()).unwrap().key, wallet_about(phone(&OTHER).state).unwrap().key, "the newest words' key");
    // The next change replaces the newer words.
    assert_eq!(review(&state, &change(BASE, &old, &OTHER)).unwrap().next_words, NextWords::Make);

    // With the older words: typed new words are taken instead of made ones.
    let fresh = phone(&MANAGER).state;
    assert_eq!(review(&fresh, &request).unwrap().next_words, NextWords::Make);
    assert_eq!(changed(&fresh, &request, &MANAGER, &OTHER).unwrap().1, new);
    // The network that already changed asks for a key by the newer words, which this phone doesn't
    // know. It must not take those for older ones and bring the first words back.
    for wrong in [change(CHAIN, &old, &OTHER), manage(4, CHAIN, &old, &new, &[&1u64.to_be_bytes(), &0u64.to_be_bytes()], NOW + 3600)] {
        let error = review(&fresh, &wrong).err().unwrap().to_string();
        assert!(error.contains("newer recovery words"), "{error}");
        assert!(changed(&fresh, &wrong, &OTHER, &MANAGER).is_err());
    }

    // After two changes the phone can't tell which words are older, so it says what it relies on.
    // Anything but the change has to wait for it.
    let fresh = phone(&THIRD).state;
    let second = change(BASE, &old, &OTHER);
    let shown = review(&fresh, &second).unwrap();
    let short = |state: Vec<u8>| {
        let key = wallet_about(state).unwrap().key;
        format!("{}...{}", &key[..10], &key[58..])
    };
    let (theirs, ours) = (short(phone(&OTHER).state), short(fresh.clone()));
    let warned = |w: &String| w.contains(&format!("Base Sepolia uses the words with the key {theirs}. This phone was set up with the words with the key {ours}."));
    assert!(shown.warnings.iter().any(warned), "{:?}", shown.warnings);
    assert_eq!(changed(&fresh, &second, &OTHER, &THIRD).unwrap().1, phone(&THIRD).genesis);
    let retire = manage(4, BASE, &old, &new, &[&1u64.to_be_bytes(), &0u64.to_be_bytes()], NOW + 3600);
    assert!(review(&fresh, &retire).err().unwrap().to_string().contains("Finish the change"));
}

/// The paper with the new words is gone before every network has changed. Words that the app makes
/// take their place. Typed words that the phone doesn't know are refused, as another wallet's.
#[test]
fn newer_words_take_the_place_of_lost_ones() {
    let f = fixture();
    let (state, _) = changed(&f.state, &change(CHAIN, &f.genesis, &MANAGER), &MANAGER, &OTHER).unwrap();
    let request = change(BASE, &f.genesis, &MANAGER);
    assert!(changed(&state, &request, &MANAGER, &THIRD).unwrap_err().contains("already made"));
    let made = Manager::made(vec![8; 16]).unwrap();
    let (state, key) = changed(&state, &request, &MANAGER, &made).unwrap();
    assert_eq!(key, phone(&THIRD).genesis);
    assert!(changed(&state, &request, &MANAGER, &Manager::made(vec![7; 16]).unwrap()).is_err(), "never back to older words");
    // The network that has the lost words moves on to the newest too, if they are found.
    let first = change(CHAIN, &f.genesis, &OTHER);
    assert_eq!(wallet_review(state.clone(), first.clone(), NOW).unwrap().next_words, NextWords::Type);
    assert_eq!(changed(&state, &first, &OTHER, &THIRD).unwrap().1, key);
}

#[test]
fn a_guardian_enrols_and_releases() {
    let ward = fixture();
    let successor = phone(&OTHER).genesis;
    let mut state = guardian_create(vec![5; 32]).unwrap();
    assert!(guardian_create(vec![0; 32]).is_err() && guardian_create(vec![5; 31]).is_err());
    let key = code_key(&state, b"WLG1");
    let about = wallet_about(state.clone()).unwrap();
    assert!(about.guardian && about.safe.is_none() && about.key.len() == 66);
    let approve = |state: &mut Vec<u8>, request: &[u8], op: u8| {
        let shown = wallet_review(state.clone(), request.to_vec(), NOW).unwrap();
        assert!(!shown.needs_words && shown.confirm_twice && shown.next_words == NextWords::None, "{}", shown.title);
        assert!(wallet_sign(state.clone(), request.to_vec(), NOW, None, None).is_err(), "nothing is signed unrecorded");
        *state = wallet_reserve(state.clone(), request.to_vec(), NOW, None, vec![], None).unwrap();
        wallet_check(state.clone()).unwrap();
        let reply = parts(request, &wallet_sign(state.clone(), request.to_vec(), NOW, None, None).unwrap());
        let statements = Request::parse(request, Some(NOW)).unwrap().statements(None, None).unwrap();
        assert_eq!((reply[0].len(), reply.len(), statements.len(), statements[0].op), (0, 2, 1, op));
        assert!(verify(&key, &statements[0].digest, &reply[1]));
        shown.warnings.len()
    };
    let enrol = |chain, genesis: &Word, material: &Word| manage(5, chain, genesis, genesis, &[&[0; 48], &[1], material], NOW + 3600);
    let release = |chain, genesis: &Word, by: &Word, next: &Word| {
        manage(6, chain, genesis, by, &[&WRITTEN, &2u64.to_be_bytes(), &[1], next], NOW + 3600)
    };
    let refused = |state: &[u8], request: Vec<u8>| {
        wallet_review(state.to_vec(), request.clone(), NOW).is_err()
            && wallet_reserve(state.to_vec(), request, NOW, None, vec![], None).is_err()
    };
    // Before it enrols, it guards nothing. It signs only for its own key.
    assert!(refused(&state, release(CHAIN, &ward.genesis, &key, &successor)));
    assert!(refused(&state, enrol(CHAIN, &ward.genesis, &successor)));
    approve(&mut state, &enrol(CHAIN, &ward.genesis, &key), 2);
    assert_eq!(wallet_about(state.clone()).unwrap().safe, wallet_about(ward.state.clone()).unwrap().safe);
    // One wallet only, on each of its networks.
    assert!(refused(&state, enrol(CHAIN, &successor, &key)));
    approve(&mut state, &enrol(BASE, &ward.genesis, &key), 2);

    assert_eq!(approve(&mut state, &release(CHAIN, &ward.genesis, &key, &successor), 4), 1);
    assert!(refused(&state, release(CHAIN, &successor, &key, &ward.genesis)));
    assert!(refused(&state, release(CHAIN, &ward.genesis, &ward.genesis, &successor)), "only the guardian's key releases");
    // The same release again, or on another network, is the same choice. Another key gets a warning.
    let warnings = |request: Vec<u8>| wallet_review(state.clone(), request, NOW).unwrap().warnings.len();
    assert_eq!(warnings(release(CHAIN, &ward.genesis, &key, &successor)), 1);
    assert_eq!(warnings(release(BASE, &ward.genesis, &key, &successor)), 1);
    assert_eq!(warnings(release(CHAIN, &ward.genesis, &key, &phone(&THIRD).genesis)), 2);

    // A guardian's phone does nothing else, and a wallet's phone never acts as a guardian.
    assert!(refused(&state, ward.grant(DEVICE, ward.safe, 0, false, NOW + 3600)));
    assert!(refused(&state, ward.vote(0x10, DEVICE, [2; 32], ward.safe, &pay(1, 0))));
    assert!(refused(&state, manage(7, CHAIN, &ward.genesis, &key, &[&WRITTEN, &2u64.to_be_bytes(), &[1], &key], NOW + 3600)));
    assert!(wallet_review(ward.state.clone(), enrol(CHAIN, &ward.genesis, &key), NOW).is_err());
    assert!(wallet_review(ward.state.clone(), release(CHAIN, &ward.genesis, &ward.genesis, &successor), NOW).is_err());
}

#[test]
fn an_unused_phone_takes_over_a_wallet() {
    let lost = fixture();
    let mut new = phone(&OTHER);
    let key = new.genesis;
    let accept = |genesis: &Word, by: &Word| manage(7, CHAIN, genesis, by, &[&WRITTEN, &2u64.to_be_bytes(), &[1], by], NOW + 3600);
    let request = accept(&lost.genesis, &key);
    let shown = wallet_review(new.state.clone(), request.clone(), NOW).unwrap();
    assert!(shown.needs_words && shown.confirm_twice && shown.title == "Take over a wallet");
    let safe = wallet_about(lost.state.clone()).unwrap().safe.unwrap();
    assert!(shown.lines.iter().any(|l| l.value == safe));
    // Only the successor's own words accept.
    assert!(wallet_reserve(new.state.clone(), request.clone(), NOW, Some(MANAGER.clone()), vec![], None).is_err());
    assert!(wallet_sign(new.state.clone(), request.clone(), NOW, Some(OTHER.clone()), None).is_err());
    let reply = new.approve(&request, true, 0);
    let statements = Request::parse(&request, Some(NOW)).unwrap().statements(None, None).unwrap();
    assert_eq!((reply[0].len(), reply.len(), statements[0].op), (0, 2, 5));
    assert!(verify(&key, &statements[0].digest, &reply[1]));

    // From then on the phone is that wallet's: its code names the wallet, and its own words manage it.
    assert_eq!(code_key(&new.state, b"WLS1"), lost.genesis);
    let about = wallet_about(new.state.clone()).unwrap();
    assert_eq!((about.safe.unwrap(), about.key.len(), about.guardian), (safe, 66, false));
    new.approve(&manage(7, BASE, &lost.genesis, &key, &[&WRITTEN, &2u64.to_be_bytes(), &[1], &key], NOW + 3600), true, 0);
    (new.genesis, new.safe) = (lost.genesis, lost.safe);
    new.pair(&new.grant(DEVICE, new.safe, 0, false, NOW + 3600), 1);
    // It doesn't move again, and a phone that already signed for its own wallet never moves.
    let third = phone(&THIRD).genesis;
    assert!(wallet_review(new.state.clone(), accept(&third, &key), NOW).is_err());
    let mut used = fixture();
    used.pair(&used.grant(DEVICE, used.safe, 0, false, NOW + 3600), 2);
    assert!(wallet_review(used.state.clone(), accept(&third, &used.genesis), NOW).is_err());

    // After a change of words, a new phone with the new words takes the wallet the same way, with
    // a warning. A request that names another signer than its own key is refused.
    let mut restored = phone(&OTHER);
    (restored.genesis, restored.safe) = (lost.genesis, lost.safe);
    let grant = restored.grant(DEVICE, restored.safe, 0, false, NOW + 3600);
    let shown = wallet_review(restored.state.clone(), grant.clone(), NOW).unwrap();
    assert!(shown.confirm_twice && shown.warnings.iter().any(|w| w.contains("Other words")), "{:?}", shown.warnings);
    assert!(wallet_review(restored.state.clone(), lost.grant(DEVICE, lost.safe, 0, false, NOW + 3600), NOW).is_err());
    restored.pair(&grant, 3);
    assert_eq!(code_key(&restored.state, b"WLS1"), lost.genesis);
}

#[test]
fn a_160_key_pairs_pays_and_counts() {
    const KEPT: usize = 512 * 20;
    let mut f = fixture();
    let grant = f.grant_of(L160, DEVICE, f.safe, 0, false, NOW + 3600);
    let review = wallet_review(f.state.clone(), grant.clone(), NOW).unwrap();
    assert!(review.needs_words && review.own_payment_key && !review.confirm_twice);
    let (key, stamp) = f.pair_160(&grant, 1);
    assert_eq!(&f.state[..4], b"WLP4");
    // The key is the core's own key of a device for these 32 random bytes (slip28.rs): the bytes
    // are the entropy of 24 words of the key's own, and the key is their default key.
    assert_eq!(key, keccak256(&slip28::leansphincs160_device_key(&[1; 32]).unwrap().public_key()));
    assert_eq!(f.count(&key, KEPT), 1, "the possession proof");
    // A lost reply: the same request gives the same key and the same bytes, and records nothing.
    let paired = f.state.clone();
    let once = wallet_sign(paired.clone(), grant.clone(), NOW, Some(MANAGER.clone()), None).unwrap();
    assert_eq!(f.pair_160(&grant, 2), (key, stamp));
    assert_eq!(f.state, paired);
    assert_eq!(wallet_sign(f.state.clone(), grant.clone(), NOW, Some(MANAGER.clone()), None).unwrap(), once);
    // The same place for the first key type is another key, and neither takes the other's place.
    let (first, first_stamp) = f.pair(&f.grant(DEVICE, f.safe, 0, false, NOW + 3600), 3);
    assert_ne!((first, first_stamp), (key, stamp));
    assert_eq!(f.pair_160(&grant, 4), (key, stamp));

    let digest = |request: &[u8]| Request::parse(request, Some(NOW)).unwrap().vote_digest().unwrap().1;
    let payment = f.vote(0x10, DEVICE, stamp, f.safe, &pay(5, 7));
    let shown = wallet_review(f.state.clone(), payment.clone(), NOW).unwrap();
    assert!(!shown.needs_words && shown.warnings.is_empty());
    assert_eq!(shown.transaction.unwrap().value_wei, "5");
    // Nothing is signed before it is recorded.
    assert!(wallet_sign(f.state.clone(), payment.clone(), NOW, None, None).is_err());
    let paid = f.approve_cut(&payment, false, 0, &[PROOF_160]);
    assert!(verify_proof(&key, &digest(&payment), &paid[0]));
    assert_eq!(f.count(&key, KEPT), 2);
    assert_eq!(f.approve_cut(&payment, false, 0, &[PROOF_160]), paid);
    assert_eq!(f.count(&key, KEPT), 2, "the last request again costs nothing");
    // The other key at the same Safe keeps its own type, proof and count.
    let by_first = f.vote(0x10, DEVICE, first_stamp, f.safe, &pay(5, 7));
    assert!(verify(&first, &digest(&by_first), &f.approve(&by_first, false, 0)[1]));
    assert_eq!((f.count(&first, 1024 * 16), f.count(&key, KEPT)), (2, 2));

    let message = f.vote(0x11, DEVICE, stamp, f.safe, b"Hello");
    assert!(verify_proof(&key, &digest(&message), &f.approve_cut(&message, false, 0, &[PROOF_160])[0]));
    // An earlier request after another one is a new record, and the same signature.
    assert_eq!(f.approve_cut(&payment, false, 0, &[PROOF_160]), paid);
    assert_eq!(f.count(&key, KEPT), 4);

    // At its limit, the core's for a key that one device counts, the key signs its last request
    // again and nothing new. A count beyond it is damage.
    assert_eq!(DEVICE_LIMIT, 65_343);
    let at = f.count_at(&key, KEPT);
    let with = |count: u64| [&f.state[..at], &count.to_be_bytes(), &f.state[at + 8..]].concat();
    let spent = with(65_343);
    wallet_check(spent.clone()).unwrap();
    assert_eq!(&wallet_sign(spent.clone(), payment.clone(), NOW, None, None).unwrap()[37..], paid[0]);
    let refusal = wallet_reserve(spent.clone(), message.clone(), NOW, None, vec![], None).unwrap_err();
    assert!(format!("{refusal:?}").contains("signing limit"), "{refusal:?}");
    assert!(wallet_sign(spent, message.clone(), NOW, None, None).is_err());
    assert!(wallet_reserve(with(65_342), message, NOW, None, vec![], None).is_ok());
    assert!(wallet_check(with(65_344)).is_err());

    // A shared Safe and a replacement get keys of the type their grants name.
    let (team, team_stamp) = f.pair_160(&f.grant_of(L160, TEAM, SHARED, 3, false, NOW + 3600), 5);
    let approval = f.vote(0x10, TEAM, team_stamp, SHARED, &pay(1, 0));
    assert!(verify_proof(&team, &digest(&approval), &f.approve_cut(&approval, false, 0, &[PROOF_160])[0]));
    let (new, _) = f.pair_160(&f.grant_of(L160, DEVICE, f.safe, 5, true, NOW + 3600), 6);
    assert!(new != key && new != team);
    // The same random bytes give unrelated keys of the two types.
    let mut one = fixture();
    let mut other = fixture();
    let a = one.pair(&one.grant(DEVICE, one.safe, 0, false, NOW + 3600), 9).0;
    let b = other.pair_160(&other.grant_of(L160, DEVICE, other.safe, 0, false, NOW + 3600), 9).0;
    assert_ne!(a, b);
    assert!(one.state.windows(32).all(|w| w != b) && other.state.windows(32).all(|w| w != a));
}

#[test]
fn only_payment_keys_take_the_160_type() {
    let f = fixture();
    let review = |request: Vec<u8>| wallet_review(f.state.clone(), request, NOW);
    let refused = |request: Vec<u8>, why: &str| {
        let Err(e) = review(request) else { panic!("not refused: {why}") };
        assert!(format!("{e:?}").contains(why), "{e:?}");
    };
    let head = [0; 48];
    // A manager, new words, a guardian and a successor keep the first key type.
    let profile_at = 4 + 1 + 8 + 32 + 32 + 32;
    let mut by = f.grant(DEVICE, f.safe, 0, false, NOW + 60);
    by[profile_at] = L160;
    refused(by, "only for payment keys");
    refused(f.manage(3, &[&WRITTEN, &[L160], &WRITTEN, &f.safe], NOW + 60), "only for payment keys");
    refused(f.manage(1, &[&[2, L160], &GUARDIAN.to_be_bytes(), &head, &[0], &[6; 32], &[0; 20], &[32]], NOW + 60), "only for payment keys");
    assert!(review(f.manage(1, &[&[2, 1], &GUARDIAN.to_be_bytes(), &head, &[0], &[6; 32], &[0; 20], &[32]], NOW + 60)).is_ok());
    for kind in [5, 6, 7] {
        let successor = [&head[..], &2u64.to_be_bytes(), &[L160], &[6; 32]].concat();
        let body = if kind == 5 { [&head[..], &[L160], &[6; 32]].concat() } else { successor };
        assert!(Request::parse(&f.manage(kind, &[&body], NOW + 60), Some(NOW)).unwrap_err().contains("only for payment keys"), "kind {kind}");
    }
    // A one-time key is no payment key of the phone's or the computer's.
    refused(f.grant_of(3, DEVICE, f.safe, 0, false, NOW + 60), "can't have that key type");
    refused(f.grant_of(2, DEVICE, f.safe, 0, false, NOW + 60), "can't have that key type");

    // The manager allows the type on a network, and may give the computer such a key.
    let allow = review(f.manage(2, &[&[L160, 1]], NOW + 60)).unwrap();
    assert_eq!(allow.title, "Allow a key type");
    assert!(allow.lines.iter().any(|l| l.value == "leanSPHINCS:160-v1") && allow.needs_words && !allow.confirm_twice);
    assert!(review(f.manage(2, &[&[L160, 0]], NOW + 60)).unwrap().confirm_twice);
    let computer = review(f.manage(1, &[&[1, L160], &DEVICE.to_be_bytes(), &head, &[0], &[6; 32], &f.safe, &[24]], NOW + 60)).unwrap();
    assert!(computer.confirm_twice && !computer.own_payment_key);
    // The rights are a payment key's, whatever its type.
    refused(f.manage(1, &[&[0, L160], &DEVICE.to_be_bytes(), &head, &[0], &[0; 32], &f.safe, &[8]], NOW + 60), "rights");
}

/// The manager's phone grants a key that another device made, and never makes one for a request
/// that is meant for a device without the words.
#[test]
fn a_payment_key_of_another_device() {
    let mut f = fixture();
    let made = [6; 32];
    let grant = |f: &Fixture, row: u128, safe: [u8; 20], rights: u8| {
        f.manage(1, &[&[3, L160], &row.to_be_bytes(), &[0; 48], &[2], &made, &safe, &[rights]], NOW + 3600)
    };
    let own = grant(&f, DEVICE, f.safe, 24);
    let review = wallet_review(f.state.clone(), own.clone(), NOW).unwrap();
    assert_eq!(review.title, "Let another device pay");
    assert!(review.needs_words && review.confirm_twice && !review.own_payment_key);
    // What the key can do, whose device it must be, and only then the comparison: the words of a
    // stranger's device match as well.
    let warned = |r: &winterlock_admin::wallet::WalletReview, what: [&str; 3]| {
        assert_eq!(r.warnings.len(), 3, "{:?}", r.warnings);
        for (w, part) in r.warnings.iter().zip(what) {
            assert!(w.contains(part), "{w}");
        }
    };
    const SPEND: &str = "can spend everything in your Safe without asking this phone";
    const SHARE: &str = "can approve payments of this shared Safe in your name without asking this phone";
    warned(&review, [SPEND, "only for your own device", "Compare the check code"]);
    let line = |label: &str| review.lines.iter().find(|l| l.label == label).map(|l| l.value.as_str());
    assert_eq!(line("Key"), Some(format!("0x{}", "06".repeat(32)).as_str()));
    assert_eq!(line("Key type"), Some("leanSPHINCS:160-v1"));
    // The same words as on the other device (core/tests/vectors/key_check_code.json has others).
    assert_eq!(line("Check code"), Some(check_code(&made).join(" ").as_str()));
    // The computer that will pay shows them too. This phone's own key isn't made yet.
    let computer = f.manage(1, &[&[1, L160], &DEVICE.to_be_bytes(), &[0; 48], &[2], &made, &f.safe, &[24]], NOW + 3600);
    let phone = f.grant_of(L160, DEVICE, f.safe, 0, false, NOW + 3600);
    for (request, compared) in [(computer, true), (phone, false)] {
        let review = wallet_review(f.state.clone(), request, NOW).unwrap();
        if compared {
            warned(&review, [SPEND, "only for your own computer", "Compare the check code"]);
        }
        assert_eq!(review.lines.iter().any(|l| l.label == "Check code"), compared);
        assert_eq!(review.warnings.iter().any(|w| w.contains("Compare the check code")), compared);
        assert!(review.lines.iter().all(|l| l.label != "Other devices"), "the first device");
    }
    // The key, the grant and the permission for its type. No possession: that is the other device's.
    let parts = f.approve_cut(&own, true, 0, &[32, PROOF, PROOF]);
    assert_eq!(parts[0], made);
    let statements = Request::parse(&own, Some(NOW)).unwrap().statements(None, None).unwrap();
    for (s, proof) in statements.iter().zip(&parts[1..]) {
        assert!(verify(&f.signer, &s.digest, proof), "op {}", s.op);
    }
    let shared = wallet_review(f.state.clone(), grant(&f, TEAM, SHARED, 8), NOW).unwrap();
    warned(&shared, [SHARE, "only for your own device", "Compare the check code"]);
    let computer = f.manage(1, &[&[1, L160], &TEAM.to_be_bytes(), &[0; 48], &[0], &made, &SHARED, &[8]], NOW + 3600);
    warned(&wallet_review(f.state.clone(), computer, NOW).unwrap(), [SHARE, "only for your own computer", "Compare the check code"]);

    // The other device's request names the statement that the grant signs, with the same deadline.
    let enrol = f.manage(9, &[&[L160], &DEVICE.to_be_bytes(), &[0; 48], &f.safe, &[24]], NOW + 3600);
    let r = Request::parse(&enrol, None).unwrap();
    let possession = r.statements(Some(made), None).unwrap();
    assert_eq!((possession.len(), possession[0].op), (1, 2));
    assert_eq!(possession[0].body, statements[0].body);
    assert_eq!(r.registration(made).unwrap(), Request::parse(&own, Some(NOW)).unwrap().registration(made).unwrap());
    assert!(r.statements(None, None).is_err());
    // This phone has the words, and a guardian's has another role. Neither answers it.
    let refused = |state: &[u8], why: &str| {
        let before = wallet_review(state.to_vec(), enrol.clone(), NOW);
        let Err(e) = before else { panic!("not refused: {why}") };
        assert!(format!("{e:?}").contains(why), "{e:?}");
        assert!(wallet_reserve(state.to_vec(), enrol.clone(), NOW, Some(MANAGER.clone()), vec![9; 32], None).is_err());
        assert!(wallet_sign(state.to_vec(), enrol.clone(), NOW, Some(MANAGER.clone()), None).is_err());
    };
    refused(&f.state, "without this wallet's recovery words");
    refused(&guardian_create(vec![5; 32]).unwrap(), "guardian");
}

/// The same grant with other flags. `more`: the bytes that follow the rights.
fn flagged(mut grant: Vec<u8>, more: usize, flags: u8) -> Vec<u8> {
    let at = grant.len() - FLAGS_FROM_END - more;
    grant[at] = flags;
    grant
}

#[test]
fn one_request_allows_the_160_type_and_pairs_a_key() {
    let mut f = fixture();
    let plain = f.grant_of(L160, DEVICE, f.safe, 0, false, NOW + 3600);
    let allowing = flagged(plain.clone(), 0, 2);
    let also = |f: &Fixture, request: &[u8]| {
        let review = wallet_review(f.state.clone(), request.to_vec(), NOW).unwrap();
        let line = review.lines.iter().find(|l| l.label == "Also allows").map(|l| l.value.clone());
        (review, line)
    };
    // The phone says so, and it is still the one request that the words given at setup approve.
    let (review, line) = also(&f, &allowing);
    assert!(review.needs_words && review.own_payment_key && !review.confirm_twice && review.warnings.is_empty());
    assert_eq!(line.unwrap(), "Keys of the type leanSPHINCS:160-v1 for this wallet on this network.");
    assert_eq!(also(&f, &plain).1, None);

    // The reply ends with the manager's proof of what kind 02 signs to allow the type, under the
    // grant's deadline. pair_160 checks each proof against its statement.
    let ops = |request: &[u8], key: Option<Word>| -> Vec<u8> {
        Request::parse(request, Some(NOW)).unwrap().statements(key, None).unwrap().iter().map(|s| s.op).collect()
    };
    let (key, stamp) = f.pair_160(&allowing, 1);
    assert_eq!(ops(&allowing, Some(key)), [1, 2, 0]);
    let last = Request::parse(&allowing, Some(NOW)).unwrap().statements(Some(key), None).unwrap().pop().unwrap();
    let alone = Request::parse(&f.manage(2, &[&[L160, 1]], NOW + 3600), Some(NOW)).unwrap().statements(None, None).unwrap();
    assert_eq!((last.op, last.digest, &last.body), (0, alone[0].digest, &alone[0].body));
    let later = Request::parse(&f.manage(2, &[&[L160, 1]], NOW + 3599), Some(NOW)).unwrap().statements(None, None).unwrap();
    assert_ne!(last.digest, later[0].digest, "the grant's deadline is the permission's");

    // The key's place doesn't depend on the flag. Where the type is allowed already, the plain
    // request gives the same key, and after its record the permission is no longer signed.
    assert_eq!(f.pair_160(&plain, 2), (key, stamp));
    assert!(wallet_sign(f.state.clone(), allowing.clone(), NOW, Some(MANAGER.clone()), None).is_err());
    assert_eq!(f.pair_160(&allowing, 3), (key, stamp));
    assert_eq!(f.count(&key, 512 * 20), 1, "one possession proof, whatever the flags");

    // A replacement that retires the earlier keys and allows the type: grant, possession,
    // retirement, permission.
    let replace = flagged(f.grant_of(L160, DEVICE, f.safe, 3, true, NOW + 3600), 0, 3);
    let (second, _) = f.pair_160(&replace, 4);
    assert_ne!(second, key);
    assert_eq!(ops(&replace, Some(second)), [1, 2, 3, 0]);
    assert_eq!(f.pair_160(&flagged(replace.clone(), 0, 1), 5).0, second);
    // A key for a shared Safe.
    let shared = flagged(f.grant_of(L160, TEAM, SHARED, 0, false, NOW + 3600), 0, 2);
    let (review, line) = also(&f, &shared);
    assert!(!review.own_payment_key && line.is_some());
    f.pair_160(&shared, 6);

    // A key that the computer made: its key again, the grant and the permission.
    let computer = f.manage(1, &[&[1, L160], &DEVICE.to_be_bytes(), &[0; 48], &[2], &[6; 32], &f.safe, &[24]], NOW + 3600);
    let (review, line) = also(&f, &computer);
    assert!(review.confirm_twice && !review.own_payment_key && line.is_some());
    let parts = f.approve_cut(&computer, true, 0, &[32, PROOF, PROOF]);
    assert_eq!(parts[0], [6; 32]);
    let statements = Request::parse(&computer, Some(NOW)).unwrap().statements(None, None).unwrap();
    assert_eq!(statements.iter().map(|s| s.op).collect::<Vec<_>>(), [1, 0]);
    for (s, proof) in statements.iter().zip(&parts[1..]) {
        assert!(verify(&f.signer, &s.digest, proof), "op {}", s.op);
    }

    // Never for the type of the manager's own key, never for a guardian, and no other flag.
    let refused = |request: Vec<u8>, why: &str| {
        let Err(e) = wallet_review(f.state.clone(), request, NOW) else { panic!("not refused: {why}") };
        assert!(format!("{e:?}").contains(why), "{e:?}");
    };
    refused(flagged(f.grant(DEVICE, f.safe, 0, false, NOW + 3600), 0, 2), "always allowed");
    refused(flagged(f.grant(DEVICE, f.safe, 3, true, NOW + 3600), 0, 3), "always allowed");
    refused(f.manage(1, &[&[2, 1], &GUARDIAN.to_be_bytes(), &[0; 48], &[2], &[6; 32], &[0; 20], &[32]], NOW + 3600), "guardian");
    for flags in [4, 5, 8, 0x82, 0xff] {
        refused(flagged(plain.clone(), 0, flags), "complete");
    }
}

/// Another device's key for the wallet's own Safe, at the first row of its own block.
const SECOND: u128 = DEVICE + (1 << 32);

#[test]
fn this_phone_pays_as_a_second_device() {
    let mut f = fixture();
    let safe = f.safe;
    let request = f.grant(SECOND, safe, 0, false, NOW + 3600);
    let review = wallet_review(f.state.clone(), request.clone(), NOW).unwrap();
    assert_eq!(review.title, "Pay from this phone");
    assert!(review.own_payment_key);
    assert!(review.lines.iter().any(|l| l.label == "Other devices" && l.value.contains("still can")));
    let (key, stamp) = f.pair(&request, 9);
    // It pays and signs messages for the wallet's own Safe, only from its own row.
    let pay = pay(1, 0);
    let vote = f.vote(0x10, SECOND, stamp, safe, &pay);
    let review = wallet_review(f.state.clone(), vote.clone(), NOW).unwrap();
    assert!(review.lines.iter().all(|l| l.label != "Approval"), "not a shared Safe's approval");
    let digest = Request::parse(&vote, Some(NOW)).unwrap().vote_digest().unwrap().1;
    assert!(verify(&key, &digest, &f.approve(&vote, false, 0)[1]));
    f.approve(&f.vote(0x11, SECOND, stamp, safe, b"hello"), false, 0);
    for row in [DEVICE, SECOND + (1 << 32)] {
        assert!(wallet_review(f.state.clone(), f.vote(0x10, row, stamp, safe, &pay), NOW).is_err());
    }
    // A second device never ends the others.
    let retiring = f.grant(SECOND, safe, 0, true, NOW + 3600);
    assert!(wallet_review(f.state.clone(), retiring, NOW).is_err());
}

#[test]
fn one_device_is_removed() {
    let mut f = fixture();
    let (own, _) = f.pair(&f.grant(DEVICE, f.safe, 0, false, NOW + 3600), 9);
    let remove = |f: &Fixture, keys: &[(u128, Word)]| {
        let head = [vec![9; 32], 0u64.to_be_bytes().to_vec(), 7u64.to_be_bytes().to_vec()].concat();
        let keys: Vec<u8> = keys.iter().flat_map(|(row, key)| [row.to_be_bytes().as_slice(), key].concat()).collect();
        f.manage(10, &[&head, &[(keys.len() / 48) as u8], &keys], NOW + 3600)
    };
    let keys = [(SECOND, [6; 32]), (SECOND + 2, [7; 32]), (SECOND + 3, [8; 32]), (SECOND + 31, [9; 32])];
    let request = remove(&f, &keys);
    let review = wallet_review(f.state.clone(), request.clone(), NOW).unwrap();
    assert_eq!(review.title, "Remove a paying device");
    assert!(review.needs_words && review.confirm_twice && !review.own_payment_key);
    assert!(review.warnings.iter().any(|w| w.contains("can't check it")));
    assert!(review.warnings.iter().all(|w| !w.contains("This phone's own")));
    let shown: Vec<_> = review.lines.iter().filter(|l| l.label.starts_with("Key for")).map(|l| (l.label.as_str(), l.value.clone())).collect();
    let words = |key: &Word| check_code(key).join(" ");
    assert_eq!(shown[0], ("Key for your own Safe", words(&keys[0].1)));
    assert_eq!(shown[1..], [1, 2, 3].map(|i| ("Key for a shared Safe", words(&keys[i].1))));
    // One proof by the words' key for each row, and nothing else. The reply isn't the largest one.
    let proofs = f.approve_cut(&request, true, 0, &[PROOF; 4]);
    let statements = Request::parse(&request, Some(NOW)).unwrap().statements(None, None).unwrap();
    assert_eq!(statements.len(), 4);
    for (s, proof) in statements.iter().zip(&proofs) {
        assert!(s.op == 1 && verify(&f.signer, &s.digest, proof));
    }
    // Only keys for shared Safes: the phone doesn't say that the device can't pay any more.
    let review = wallet_review(f.state.clone(), remove(&f, &keys[1..]), NOW).unwrap();
    assert!(review.lines.iter().any(|l| l.value.contains("doesn't end the device's key for your own Safe")));
    // The phone knows its own key, and where it is.
    let review = wallet_review(f.state.clone(), remove(&f, &[(DEVICE, own)]), NOW).unwrap();
    assert!(review.warnings.iter().any(|w| w.contains("This phone's own payment key")));
    assert!(wallet_review(f.state.clone(), remove(&f, &[(SECOND, own)]), NOW).is_err());
    // It needs the words' key, and signs nothing it hasn't recorded.
    assert!(wallet_reserve(f.state.clone(), request.clone(), NOW, None, vec![], None).is_err());
    assert!(wallet_sign(fixture().state, request, NOW, Some(f.words.clone()), None).is_err());
}
