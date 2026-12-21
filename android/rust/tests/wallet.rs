//! The wallet state from words to signatures. Requests are encoded here from the protocol
//! document, and every proof is checked against the digest that the parser gives.
use winterlock_admin::{
    request::{DEVICE, Request, TEAM},
    wallet::{
        Manager, wallet_check, wallet_create, wallet_reserve, wallet_review, wallet_setup_code, wallet_sign, wallet_unlocks,
    },
};
use std::sync::{Arc, LazyLock};
use winterlock_core::{U256, leansphincs_f::verify, safe::SafeTx};

const CHAIN: u64 = 11_155_111;
const NOW: u64 = 1_800_000_000;
const PROOF: usize = 4_660;
static MANAGER: LazyLock<Arc<Manager>> = LazyLock::new(|| Manager::new(vec![7; 32]).unwrap());
static OTHER: LazyLock<Arc<Manager>> = LazyLock::new(|| Manager::new(vec![7; 16]).unwrap());
const SHARED: [u8; 20] = [0x5a; 20];
type Word = [u8; 32];

struct Fixture {
    state: Vec<u8>,
    genesis: Word,
    safe: [u8; 20],
}

fn fixture() -> Fixture {
    let state = wallet_create(MANAGER.clone()).unwrap();
    let code = wallet_setup_code(state.clone()).unwrap();
    assert_eq!(&code[..4], b"WLS1");
    let genesis: Word = code[4..].try_into().unwrap();
    let owner = winterlock_admin::request::member(&genesis).unwrap();
    Fixture { state, genesis, safe: winterlock_admin::request::solo_safe(&owner) }
}

impl Fixture {
    fn manage(&self, kind: u8, parts: &[&[u8]], deadline: u64) -> Vec<u8> {
        let mut out = [b"WLQ1".as_slice(), &[kind], &CHAIN.to_be_bytes(), &self.genesis, &[1; 32], &[2; 32], &[1], &self.genesis].concat();
        parts.iter().for_each(|p| out.extend_from_slice(p));
        out.extend(deadline.to_be_bytes());
        out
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
        wallet_review(self.state.clone(), request.to_vec(), NOW).unwrap();
        let words = words.then(|| MANAGER.clone());
        self.state = wallet_reserve(self.state.clone(), request.to_vec(), NOW, words.clone(), vec![fresh; 32]).unwrap();
        wallet_check(self.state.clone()).unwrap();
        let reply = wallet_sign(self.state.clone(), request.to_vec(), NOW, words).unwrap();
        let parsed = Request::parse(request, NOW).unwrap();
        assert_eq!(&reply[..5], &[b"WLA1".as_slice(), &[parsed.kind]].concat());
        assert_eq!(reply[5..37], parsed.hash);
        let body = &reply[37..];
        let (first, rest) = body.split_at(body.len() % PROOF);
        let mut out = vec![first.to_vec()];
        out.extend(rest.chunks(PROOF).map(<[u8]>::to_vec));
        out
    }

    /// Pair this phone's key at `row` and check every proof. Returns its public key and stamp.
    fn pair(&mut self, request: &[u8], fresh: u8) -> (Word, Word) {
        let parts = self.approve(request, true, fresh);
        let made: Word = parts[0].as_slice().try_into().unwrap();
        let r = Request::parse(request, NOW).unwrap();
        let statements = r.statements(Some(made)).unwrap();
        assert_eq!(statements.len(), parts.len() - 1);
        for (s, proof) in statements.iter().zip(&parts[1..]) {
            let key = if s.op == 2 { made } else { self.genesis };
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
    let once = wallet_sign(paired.clone(), first.clone(), NOW, Some(MANAGER.clone())).unwrap();
    assert_eq!(f.pair(&first, 2), (key, stamp));
    assert_eq!(f.state, paired, "a repeat records nothing");
    assert_eq!(wallet_sign(f.state.clone(), first, NOW, Some(MANAGER.clone())).unwrap(), once);
    assert_eq!(f.pair(&f.grant(DEVICE, f.safe, 0, false, NOW + 3700), 2), (key, stamp));

    let request = f.vote(0x10, DEVICE, stamp, f.safe, &pay(5, 7));
    let review = wallet_review(f.state.clone(), request.clone(), NOW).unwrap();
    assert!(!review.needs_words && !review.confirm_twice && review.warnings.is_empty());
    assert_eq!(review.transaction.unwrap().value_wei, "5");
    // Nothing is signed before it is recorded.
    assert!(wallet_sign(f.state.clone(), request.clone(), NOW, None).is_err());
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
        assert!(wallet_reserve(f.state.clone(), bad, NOW, None, vec![]).is_err());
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
        wallet_reserve(state.to_vec(), request.to_vec(), NOW, Some(words.clone()), fresh)
    };
    assert!(reserve(&f.state, &grant, &OTHER, vec![1; 32]).is_err());
    assert!(reserve(&f.state, &grant, &MANAGER, vec![0; 32]).is_err());
    assert!(reserve(&f.state, &grant, &MANAGER, vec![]).is_err());
    let paired = reserve(&f.state, &grant, &MANAGER, vec![1; 32]).unwrap();
    // Two places never share a seed.
    assert!(reserve(&paired, &f.grant(TEAM, SHARED, 0, false, NOW + 3600), &MANAGER, vec![1; 32]).is_err());
    let other = Fixture { state: wallet_create(OTHER.clone()).unwrap(), ..fixture() };
    assert!(wallet_review(other.state, grant.clone(), NOW).is_err());
    // An approval that wasn't recorded, and one that expired after it was.
    assert!(wallet_sign(f.state.clone(), grant.clone(), NOW, Some(MANAGER.clone())).is_err());
    assert!(wallet_sign(paired.clone(), grant, NOW + 3600, Some(MANAGER.clone())).is_err());
    for cut in [0, 3, 40, paired.len() - 1] {
        assert!(wallet_check(paired[..cut].to_vec()).is_err());
    }
    assert!(wallet_check([paired, vec![0]].concat()).is_err());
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
    // Not finished yet, so refused before review.
    assert!(wallet_review(f.state.clone(), f.manage(3, &[&head, &[1]], NOW + 60), NOW).is_err());
}
