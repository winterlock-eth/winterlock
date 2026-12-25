//! The wallet state from words to signatures. Requests are encoded here from the protocol
//! document, and every proof is checked against the digest that the parser gives.
use winterlock_admin::{
    request::{DEVICE, Request, TEAM},
    wallet::{
        Manager, NextWords, guardian_create, wallet_about, wallet_check, wallet_create, wallet_reserve, wallet_review,
        wallet_setup_code, wallet_sign, wallet_unlocks,
    },
};
use std::sync::{Arc, LazyLock};
use winterlock_core::{U256, leansphincs_f::verify, safe::SafeTx};

const CHAIN: u64 = 11_155_111;
const NOW: u64 = 1_800_000_000;
const PROOF: usize = 4_660;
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
    let parsed = Request::parse(request, NOW).unwrap();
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
        let head = if retire { [vec![9; 32], epoch.to_be_bytes().to_vec(), 4u64.to_be_bytes().to_vec()].concat() }
            else { [vec![0; 32], epoch.to_be_bytes().to_vec(), vec![0; 8]].concat() };
        let rights = if row == DEVICE { 24 } else { 8 };
        self.manage(1, &[&[0, 1], &row.to_be_bytes(), &head, &[retire as u8], &[0; 32], &scope, &[rights]], deadline)
    }

    fn vote(&self, kind: u8, row: u128, stamp: Word, safe: [u8; 20], content: &[u8]) -> Vec<u8> {
        [b"WLQ1".as_slice(), &[kind], &CHAIN.to_be_bytes(), &self.genesis, &[1; 32], &row.to_be_bytes(), &stamp, &safe,
            &4u16.to_be_bytes(), b"site", &(content.len() as u32).to_be_bytes(), content].concat()
    }

    /// Reserve and sign as the app does, and split the reply into its parts.
    fn approve(&mut self, request: &[u8], words: bool, fresh: u8) -> Vec<Vec<u8>> {
        self.approve_with(request, words, fresh, None)
    }

    fn approve_with(&mut self, request: &[u8], words: bool, fresh: u8, next: Option<&Arc<Manager>>) -> Vec<Vec<u8>> {
        wallet_review(self.state.clone(), request.to_vec(), NOW).unwrap();
        let words = words.then(|| self.words.clone());
        let next = next.cloned();
        self.state = wallet_reserve(self.state.clone(), request.to_vec(), NOW, words.clone(), vec![fresh; 32], next.clone()).unwrap();
        wallet_check(self.state.clone()).unwrap();
        parts(request, &wallet_sign(self.state.clone(), request.to_vec(), NOW, words, next).unwrap())
    }

    /// Pair this phone's key at `row` and check every proof. Returns its public key and stamp.
    fn pair(&mut self, request: &[u8], fresh: u8) -> (Word, Word) {
        let parts = self.approve(request, true, fresh);
        let made: Word = parts[0].as_slice().try_into().unwrap();
        let r = Request::parse(request, NOW).unwrap();
        let statements = r.statements(Some(made)).unwrap();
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
    let digest = Request::parse(&request, NOW).unwrap().vote_digest().unwrap().1;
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
    let digest = Request::parse(&message, NOW).unwrap().vote_digest().unwrap().1;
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
    let digest = Request::parse(&vote, NOW).unwrap().vote_digest().unwrap().1;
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
    assert!(wallet_unlocks(f.state.clone(), MANAGER.clone()).unwrap());
    // 12 words made of the same bytes are another wallet.
    assert!(!wallet_unlocks(f.state.clone(), OTHER.clone()).unwrap());
    assert!(Manager::new(vec![7; 24]).is_err());
    let grant = f.grant(DEVICE, f.safe, 0, false, NOW + 3600);
    let reserve = |state: &[u8], request: &[u8], words: &Arc<Manager>, fresh: Vec<u8>| {
        wallet_reserve(state.to_vec(), request.to_vec(), NOW, Some(words.clone()), fresh, None)
    };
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
    // The first format is still read: one manager, no guardian.
    let first = [b"WLP1".as_slice(), &f.genesis, &[0; 16]].concat();
    assert_eq!(code_key(&first, b"WLS1"), f.genesis);
    assert!(wallet_unlocks(first, MANAGER.clone()).unwrap());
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
        f.manage(3, &[&WRITTEN, &[1]], NOW + 60),
    ] {
        assert!(!review(other).own_payment_key);
    }
}

#[test]
fn changes_the_words_one_network_at_a_time() {
    let mut f = fixture();
    let old = f.genesis;
    let new = phone(&OTHER).genesis;
    let rotate = f.manage(3, &[&WRITTEN, &[1]], NOW + 3600);
    let shown = wallet_review(f.state.clone(), rotate.clone(), NOW).unwrap();
    assert!(shown.needs_words && shown.confirm_twice && shown.words_note.is_empty());
    assert_eq!(shown.next_words, NextWords::Make);
    let reserve = |state: &[u8], request: &[u8], words: &Arc<Manager>, next: Option<&Arc<Manager>>| {
        wallet_reserve(state.to_vec(), request.to_vec(), NOW, Some(words.clone()), vec![], next.cloned())
    };
    // New words are needed, and must be new. The phone can't make the original key type from words.
    assert!(reserve(&f.state, &rotate, &MANAGER, None).is_err());
    assert!(reserve(&f.state, &rotate, &MANAGER, Some(&MANAGER)).is_err());
    assert!(wallet_review(f.state.clone(), f.manage(3, &[&WRITTEN, &[2]], NOW + 3600), NOW).is_err());

    let unchanged = f.state.clone();
    let reply = f.approve_with(&rotate, true, 0, Some(&OTHER));
    let statements = Request::parse(&rotate, NOW).unwrap().statements(Some(new)).unwrap();
    assert_eq!((reply[0].as_slice(), statements[0].op, statements[1].op, reply.len()), (&new[..], 1, 2, 3));
    assert!(verify(&old, &statements[0].digest, &reply[1]), "the old words grant");
    assert!(verify(&new, &statements[1].digest, &reply[2]), "the new words prove possession");
    // The new key is stored before anything is signed with it.
    assert!(wallet_sign(unchanged, rotate.clone(), NOW, Some(MANAGER.clone()), Some(OTHER.clone())).is_err());
    assert!(wallet_sign(f.state.clone(), rotate.clone(), NOW, Some(MANAGER.clone()), Some(THIRD.clone())).is_err());
    // A lost reply: the same request again gives the same bytes and records nothing.
    let changed = f.state.clone();
    assert_eq!(f.approve_with(&rotate, true, 0, Some(&OTHER)), reply);
    assert_eq!(f.state, changed);

    // The next network moves to the same new words. Other new words are refused.
    let base = manage(3, BASE, &old, &old, &[&WRITTEN, &[1]], NOW + 3600);
    let shown = wallet_review(f.state.clone(), base.clone(), NOW).unwrap();
    assert_eq!(shown.next_words, NextWords::Type);
    assert!(shown.words_note.contains("older words"), "{}", shown.words_note);
    assert!(reserve(&f.state, &base, &MANAGER, Some(&THIRD)).is_err());
    assert!(reserve(&f.state, &base, &OTHER, Some(&OTHER)).is_err(), "the request names the old words as signer");
    assert_eq!(f.approve_with(&base, true, 0, Some(&OTHER))[0], new);

    // Both sets are this wallet's words, and each signs only where a request names its key.
    assert!(wallet_unlocks(f.state.clone(), MANAGER.clone()).unwrap() && wallet_unlocks(f.state.clone(), OTHER.clone()).unwrap());
    assert!(!wallet_unlocks(f.state.clone(), THIRD.clone()).unwrap());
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
    let again = f.manage(3, &[&WRITTEN, &[1]], NOW + 3600);
    assert_eq!(wallet_review(f.state.clone(), again.clone(), NOW).unwrap().next_words, NextWords::Make);
    assert!(reserve(&f.state, &again, &OTHER, Some(&MANAGER)).is_err());
    assert_eq!(f.approve_with(&again, true, 0, Some(&THIRD))[0], phone(&THIRD).genesis);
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
        let statements = Request::parse(request, NOW).unwrap().statements(None).unwrap();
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
    assert!(!wallet_unlocks(state, MANAGER.clone()).unwrap());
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
    let statements = Request::parse(&request, NOW).unwrap().statements(None).unwrap();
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
