//! The signer's requests on the board: the shared vectors, what each kind shows, what binds a key,
//! and one wallet from the enrolment to a payment.
mod common;

use common::*;
use serde_json::Value;
use winterlock_board::board::requests::{NO_KEY, NO_PLACE, OTHER_MANAGER, OTHER_TYPE};
use winterlock_board::input::Button::{Both, Right};
use winterlock_board::proto::{self, Code, Deframer, ty};
use winterlock_board::review::possession;
use winterlock_board::store::{Binding, Phase};
use winterlock_core::hex;
use winterlock_core::keccak::keccak256;
use winterlock_core::leansphincs160::{check_code, key_material, verify_proof};
use winterlock_request::{Body, Request, tokens::TOKENS};

const REFUSED: u8 = Code::Refused as u8;

fn vectors() -> Value {
    serde_json::from_str(include_str!(
        "../../../../android/rust/fixtures/signer_requests.json"
    ))
    .unwrap()
}

fn bytes(v: &Value, k: &str) -> Vec<u8> {
    hex::decode(v[k].as_str().unwrap()).unwrap()
}

/// The binding of a key that signs this vote.
fn bound(raw: &[u8]) -> Binding {
    let r = Request::parse(raw, None).unwrap();
    let Body::Vote {
        plan,
        row,
        stamp,
        safe,
        ..
    } = r.body
    else {
        panic!("a vote")
    };
    Binding {
        place: [1; 32],
        chain: r.chain,
        owner: r.owner,
        plan,
        row,
        safe,
        stamp,
    }
}

fn board_for(raw: &[u8]) -> TestBoard {
    let mut b = boot(Shared::from(flash_for(&[bound(raw)])));
    unlock(&mut b);
    b
}

#[test]
fn accepted_vectors_are_signed_with_their_digests() {
    let v = vectors();
    let mut signed = std::collections::BTreeMap::new();
    for case in v["accepted"].as_array().unwrap() {
        let (name, raw) = (&case["name"], bytes(case, "request"));
        let kind = raw[4];
        match kind {
            0x09 if raw[45 + 97] == 4 => {
                let mut b = boot(Shared::from(empty_flash()));
                b.platform.threads = true;
                unlock(&mut b);
                let reply = approve(&mut b, 5, &raw).unwrap();
                let r = Request::parse(&raw, None).unwrap();
                let (material, key) = (material(&reply), b.store().keys()[0]);
                assert_eq!(material, key.material(), "{name}");
                // the digest for the vector's key is the vector's, and the board's is made alike
                let made = bytes(case, "made").try_into().unwrap();
                assert_eq!(
                    possession(&r, made).unwrap().as_slice(),
                    bytes(&case["statements"][0], "digest")
                );
                assert!(
                    verify_proof(&material, &possession(&r, material).unwrap(), &reply[69..]),
                    "{name}"
                );
                assert_eq!(
                    key.binding.stamp,
                    r.registration(material).unwrap(),
                    "{name}"
                );
            }
            0x10 | 0x11 => {
                let mut b = board_for(&raw);
                let proof = sign(&mut b, 5, &raw);
                let digest = bytes(case, "vote").try_into().unwrap();
                assert!(
                    verify_proof(&key_material(&a_key().public_key()), &digest, &proof),
                    "{name}"
                );
            }
            _ => {
                let mut b = boot(Shared::from(ready_flash().0));
                unlock(&mut b);
                let (code, why) = refuses(&mut b, &raw);
                let known = match kind {
                    0x09 => why == OTHER_TYPE,
                    0x12 => why.contains("can't show typed data"),
                    _ => why.contains("has no clock"),
                };
                assert!(code == REFUSED && known, "{name}: {why}");
                continue;
            }
        }
        *signed.entry(kind).or_insert(0) += 1;
    }
    assert_eq!(
        signed.into_iter().collect::<Vec<_>>(),
        [(0x09, 6), (0x10, 8), (0x11, 4)]
    );
}

#[test]
fn refused_vectors_are_refused_for_their_reason() {
    let v = vectors();
    let mut b = boot(Shared::from(ready_flash().0));
    unlock(&mut b);
    let mut late = 0;
    for case in v["refused"].as_array().unwrap() {
        let (name, raw) = (case["name"].as_str().unwrap(), bytes(case, "request"));
        if raw.len() > proto::MAX_PAYLOAD {
            continue; // a frame can't carry it: see an_oversized_request_is_refused
        }
        // a board without a clock takes an enrolment whatever its date is, and shows the date
        if name == "expired, on a device without the words" {
            ask(&mut b, 9, &raw);
            assert!(
                read_pages(&mut b)
                    .iter()
                    .any(|p| p[0].starts_with("Valid until"))
            );
            cancel(&mut b, 10);
            late += 1;
            continue;
        }
        let why = Request::parse(&raw, None).unwrap_err();
        assert_eq!(refuses(&mut b, &raw), (REFUSED, why.to_string()), "{name}");
    }
    assert_eq!(late, 1);
}

/// The whole way: kind 09 makes a key and proves it, the grant's registration follows from the
/// material, and a payment with that stamp is signed by that key. The board can be the wallet's first
/// device or a further one.
#[test]
fn an_enrolment_then_a_payment() {
    let further = |device: u128, e: Enrol| Enrol {
        row: e.row + (device << 32),
        ..e
    };
    for e in [
        Enrol::default(),
        Enrol::shared(),
        further(1, Enrol::default()),
        further(1, Enrol::shared()),
        further(15, Enrol::default()),
    ] {
        let mut b = boot(Shared::new());
        b.platform.threads = true;
        setup(&mut b, 1, PIN);
        let raw = e.bytes();
        ask(&mut b, 2, &raw);
        read_pages(&mut b);
        b.button(Both);
        let reply = answer(&b, 2).unwrap().payload.clone();
        assert_eq!(
            reply[..37],
            [b"WLA1\x09".to_vec(), keccak256(&raw).to_vec()].concat()
        );
        // the screen has the check code of the material in the reply
        let material = material(&reply);
        assert_eq!(title(&b), "Key check code");
        assert_eq!(text(&b)[1..5].join(" "), check_code(&material).join(" "));
        press(&mut b, &[Right, Right]);
        assert_eq!(text(&b)[1..3], ["Payment signer.", "Keys: 1 of 4"]);
        let r = Request::parse(&raw, None).unwrap();
        assert!(verify_proof(
            &material,
            &r.statements(Some(material)).unwrap()[0].digest,
            &reply[69..]
        ));

        // what the wallet does after the grant, also after a restart
        let vote = e.vote(r.registration(material).unwrap());
        let pay = vote.pay(3);
        let digest = Request::parse(&pay, None).unwrap().vote_digest().unwrap().1;
        let proof = sign(&mut b, 3, &pay);
        assert!(verify_proof(&material, &digest, &proof));
        let mut b = restart(&b);
        assert_eq!(approve(&mut b, 4, &pay).unwrap_err().0, Code::Locked as u8);
        assert_eq!(approve(&mut b, 4, &raw).unwrap_err().0, Code::Locked as u8);
        unlock(&mut b);
        assert_eq!(sign(&mut b, 5, &pay), proof);
        // a message: only by the key of the wallet's own Safe
        let message = approve(&mut b, 6, &vote.message(b"hello"));
        assert_eq!(message.is_ok(), e.scope == SAFE);
    }
}

/// The same enrolment again, also with a new date, finds its key by the request's place.
#[test]
fn a_repeated_enrolment_gives_the_same_key() {
    let mut b = boot(Shared::from(empty_flash()));
    unlock(&mut b);
    let e = Enrol::default();
    let first = approve(&mut b, 2, &e.bytes()).unwrap();
    let used = b.store().usage().0;
    // the same request: the same bytes, and nothing is written
    ask(&mut b, 3, &e.bytes());
    assert_eq!(text(&b)[0], "Same key again [1/6]");
    cancel(&mut b, 4);
    assert_eq!(approve(&mut b, 5, &e.bytes()).unwrap(), first);
    assert_eq!((b.store().keys().len(), b.store().usage().0), (1, used));
    // a new date: the same key and another statement, which is one record
    let mut b = restart(&b);
    unlock(&mut b);
    let later = Enrol {
        deadline: e.deadline + 600,
        ..e.clone()
    };
    let again = approve(&mut b, 6, &later.bytes()).unwrap();
    assert_eq!(material(&again), material(&first));
    assert_ne!(again[69..], first[69..]);
    assert_eq!(
        (b.store().keys().len(), b.store().keys()[0].budget.count),
        (1, 2)
    );
    // the same place under another type of the manager's key has another registration
    let other = Enrol {
        manager: 2,
        ..e.clone()
    };
    assert_eq!(
        refuses(&mut b, &other.bytes()),
        (REFUSED, OTHER_MANAGER.into())
    );
    // after a retirement the grant writes in a new epoch: another place, another key
    let next = approve(&mut b, 7, &Enrol { epoch: 1, ..e }.bytes()).unwrap();
    assert_ne!(material(&next), material(&first));
    assert_eq!(b.store().keys().len(), 2);
}

/// All of a vote's binding must match a key: refused before anything is shown.
#[test]
fn a_vote_must_match_its_key_in_everything() {
    let vote = Enrol::shared().vote([0x33; 32]);
    let raw = vote.pay(1);
    let mut b = board_for(&raw);
    let owner = {
        let mut raw = raw.clone();
        raw[13] ^= 1; // the first manager key, which gives the owner
        raw
    };
    let chain = Vote {
        chain: 84_532,
        ..vote.clone()
    }
    .pay(1);
    let plan = Vote {
        plan: [0x34; 32],
        ..vote.clone()
    }
    .pay(1);
    let row = Vote {
        row: TEAM + 1,
        ..vote.clone()
    }
    .pay(1);
    let safe = Vote {
        safe: [0x5B; 20],
        ..vote.clone()
    }
    .pay(1);
    let stamp = Vote {
        stamp: [0x35; 32],
        ..vote
    }
    .pay(1);
    for (what, other) in [
        ("owner", owner),
        ("chain", chain),
        ("plan", plan),
        ("row", row),
        ("Safe", safe),
        ("stamp", stamp),
    ] {
        assert!(
            Request::parse(&other, None).is_ok(),
            "{what}: a request like any other"
        );
        assert_eq!(refuses(&mut b, &other), (REFUSED, NO_KEY.into()), "{what}");
    }
    sign(&mut b, 2, &raw);
}

/// A Safe that has a key already: the board says so, and which key this one would be.
#[test]
fn a_further_key_for_the_same_safe_says_so() {
    let e = |i: u8| Enrol {
        plan: [0x91 + i; 32],
        ..Default::default()
    };
    let binding = |i: u8, safe: [u8; 20]| Binding {
        place: Request::parse(&e(i).bytes(), None)
            .unwrap()
            .place()
            .unwrap(),
        safe,
        ..bound(&Enrol::default().vote([i + 1; 32]).pay(1))
    };
    // one key for another Safe, one for this one
    let mut b = boot(Shared::from(flash_for(&[
        binding(7, SHARED),
        binding(8, SAFE),
    ])));
    unlock(&mut b);
    let says = "One more key / This board already / has a key for this / Safe.";
    let own = pages_of(&mut b, &e(0).bytes());
    assert_eq!(own[1], says);
    assert_eq!(
        own.last().unwrap(),
        "Make the key? / Key 3 of 4 / Sepolia / Takes about 30 s."
    );
    cancel(&mut b, 3);
    b.platform.sent.clear();
    // another network, or another Safe: no such page
    for e in [
        Enrol {
            chain: 84_532,
            ..e(0)
        },
        Enrol {
            scope: [0x5B; 20],
            ..Enrol::shared()
        },
    ] {
        let pages = pages_of(&mut b, &e.bytes());
        assert!(!pages.iter().any(|p| p == says) && pages.last().unwrap().contains("Key 3 of 4"));
        cancel(&mut b, 3);
        b.platform.sent.clear();
    }
    // the same place again: which key it is, and that nothing new is made
    let first = approve(&mut b, 4, &e(0).bytes()).unwrap();
    let again = pages_of(&mut b, &e(0).bytes());
    assert!(again[0].starts_with("Same key again / ") && again[1] == says);
    assert_eq!(
        again.last().unwrap(),
        "Prove it again? / Key 3 of 4 / Sepolia"
    );
    cancel(&mut b, 5);
    assert_eq!(material(&first), b.store().keys()[2].material());
}

/// What can't be registered or proved is refused before the user is asked and a key is made.
#[test]
fn an_enrolment_that_cannot_be_registered_is_refused_at_once() {
    let mut b = boot(Shared::from(empty_flash()));
    unlock(&mut b);
    let mut raw = Enrol::default().bytes();
    // the head is at 159: a digest, the epoch, and the count of writes at its end
    raw[159] = 1;
    raw[159 + 40..159 + 48].fill(0xFF);
    assert!(
        Request::parse(&raw, None).is_ok(),
        "a request like any other"
    );
    assert_eq!(refuses(&mut b, &raw).0, REFUSED);
    raw[159 + 47] = 0xFE;
    approve(&mut b, 3, &raw).unwrap();
}

#[test]
fn four_keys_and_no_more() {
    let enrol = |i: u8| Enrol {
        scope: [0x60 + i; 20],
        row: TEAM + i as u128,
        ..Enrol::shared()
    };
    let bindings: Vec<_> = (0..4)
        .map(|i| {
            let r = Request::parse(&enrol(i).bytes(), None).unwrap();
            let e = enrol(i);
            let stamp = r.registration(key_material(&a_key().public_key())).unwrap();
            Binding {
                place: r.place().unwrap(),
                chain: e.chain,
                owner: r.owner,
                plan: e.plan,
                row: e.row,
                safe: e.scope,
                stamp,
            }
        })
        .collect();
    let mut b = boot(Shared::from(flash_for(&bindings)));
    unlock(&mut b);
    assert_eq!(
        refuses(&mut b, &enrol(4).bytes()),
        (REFUSED, NO_PLACE.into())
    );
    // each of the four still answers its own enrolment and signs its own votes
    for i in 0..4 {
        approve(&mut b, 2, &enrol(i).bytes()).unwrap();
        sign(&mut b, 3, &enrol(i).vote(bindings[i as usize].stamp).pay(1));
        assert_eq!(b.store().keys()[i as usize].budget.count, 2);
    }
}

#[test]
fn a_cut_or_longer_request_is_refused() {
    let (flash, stamp) = ready_flash();
    let mut b = boot(Shared::from(flash));
    unlock(&mut b);
    let vote = Enrol::default().vote(stamp);
    for raw in [
        Enrol {
            epoch: 9,
            ..Default::default()
        }
        .bytes(),
        vote.pay(1),
        vote.message(b"hello there"),
    ] {
        for n in 0..raw.len() {
            assert_eq!(refuses(&mut b, &raw[..n]).0, REFUSED);
        }
        assert_eq!(refuses(&mut b, &[&raw[..], &[0]].concat()).0, REFUSED);
    }
    // each kind in the other's frame
    let bad = Code::BadPayload as u8;
    request(&mut b, ty::SIGN, 8, &Enrol::default().bytes());
    assert_eq!(error(&b, 8).0, bad);
    request(&mut b, ty::ENROL, 9, &[&[1; 32][..], &vote.pay(1)].concat());
    assert_eq!(error(&b, 9).0, bad);
}

/// The longest request that a frame carries is signed. A longer frame is skipped, and the reader
/// has its id for an answer.
#[test]
fn an_oversized_request_is_refused() {
    let (flash, stamp) = ready_flash();
    let vote = Enrol::default().vote(stamp);
    let call = |n: usize| {
        vote.tx(&Tx {
            data: vec![0xEE; n],
            ..Default::default()
        })
    };
    let longest = call(proto::MAX_PAYLOAD - call(0).len());
    assert_eq!(longest.len(), 16_384);
    let mut b = boot(Shared::from(flash));
    unlock(&mut b);
    let mut link = Deframer::new();
    link.push(&proto::encode(ty::SIGN, 3, &longest));
    b.frame(&link.next_frame().unwrap());
    assert_eq!(title(&b), "Contract call");
    read_pages(&mut b);
    b.button(Both);
    assert_eq!(answer(&b, 3).unwrap().ty, ty::A_REPLY);
    // the same with one byte more, as a careless client would frame it
    let mut head = proto::encode(ty::SIGN, 4, &[])[..12].to_vec();
    head[8..10].copy_from_slice(&16_385u16.to_be_bytes());
    let crc = winterlock_board::crc::crc16(&head[4..10]).to_be_bytes();
    head[10..].copy_from_slice(&crc);
    link.push(&[&head[..], &call(16_385 - call(0).len()), &[0; 4]].concat());
    link.push(&proto::encode(ty::STATUS, 5, &[]));
    assert_eq!(
        (link.next_frame().unwrap().id, link.too_long.take()),
        (5, Some(4))
    );
    let mut link = Deframer::new();
    link.push(&proto::too_long(4));
    assert_eq!(link.next_frame().unwrap().ty, ty::A_ERROR);
}

// --- what is shown ---

/// The pages of a vote by a key for its place, each as "title / lines", without the numbers and the
/// buttons.
fn shown(raw: &[u8]) -> Vec<String> {
    let mut b = board_for(raw);
    pages_of(&mut b, raw)
}

fn pages_of(b: &mut TestBoard, raw: &[u8]) -> Vec<String> {
    ask(b, 2, raw);
    assert!(answer(b, 2).is_none(), "{:?}", error(b, 2));
    let pages = read_pages(b);
    let n = pages.len();
    let bare = |(i, p): (usize, Vec<String>)| {
        let title = p[0]
            .strip_suffix(&format!(" [{}/{n}]", i + 1))
            .unwrap()
            .to_string();
        [&[title], &p[1..p.len() - 1]].concat().join(" / ")
    };
    pages.into_iter().enumerate().map(bare).collect()
}

/// Under an amount that leaves room for it.
const VALID: &str = "Nonce 7 / Approved payments / stay valid.";
const FROM: &str =
    "From Safe / 0x64D0 59a3 fBbe 61D5 / 6C96 24cA C425 FC8c / 13ec 5eD2 / Your own Safe";

#[test]
fn the_pages_of_a_payment() {
    let own = Enrol::default().vote([3; 32]);
    let to = "To / 0x1111 1111 1111 1111 / 1111 1111 1111 1111 / 1111 1111";
    let sign = "Send it? / 0.5 ETH / Nonce 7 / Sepolia / No network fee";
    assert_eq!(
        shown(&own.pay(7)),
        [
            &format!("Send test ETH / 0.5 ETH / {VALID}"),
            to,
            FROM,
            sign
        ]
    );
    // the network fee, the site's name, and a nonce as long as one can be
    let vote = Vote {
        site: "b\u{fc}cher.example says: pay\nnow".into(),
        chain: 421_614,
        ..own.clone()
    };
    let tx = Tx {
        value: 1,
        gas: [60_000, 150_000, 1],
        receiver: [0x22; 20],
        nonce: u64::MAX,
        ..Default::default()
    };
    assert_eq!(
        shown(&vote.tx(&tx)),
        [
            "Send test ETH / 0.000000000000000001 / ETH / #18446744073709551615",
            to,
            "Network fee / About / 0.00000000000021 / test ETH at most, / paid from the Safe.",
            "Network fee / The final fee can / differ. A failed / payment can still / cost a fee.",
            "Gas, 1 wei each / Call gas / 60000 / Base gas / 150000",
            "Fee receiver / 0x2222 2222 2222 2222 / 2222 2222 2222 2222 / 2222 2222",
            FROM,
            "Site / The computer says: / b\\u{fc}cher.example / says: pay\\n / now",
            "Send it? / 0.000000000000000001 / ETH / #18446744073709551615 / Arbitrum Sepolia",
        ]
    );
    // a shared Safe
    let shared = shown(&Enrol::shared().vote([3; 32]).pay(7));
    assert_eq!(
        shared[2..4],
        [
            "From Safe / 0x5a5A 5a5a 5A5a 5a5a / 5a5A 5a5A 5A5a 5a5A / 5A5A 5A5A / A shared Safe",
            "One approval / One of this Safe's / approvals. The board / can't see the others / or how many it needs.",
        ]
    );
    // a cancellation
    let cancel = own.tx(&Tx {
        to: SAFE,
        value: 0,
        ..Default::default()
    });
    let text = [
        "Cancel / A zero-value call to / the Safe can replace / a pending transaction / at this nonce. The",
        "Cancel / network decides which / executes. / Nonce 7",
    ];
    let sign = "Cancel it? / No amount / Nonce 7 / Sepolia / No network fee";
    assert_eq!(shown(&cancel), [text[0], text[1], FROM, sign]);
    // an amount that the last page can't repeat in two lines is no payment
    let mut raw = own.pay(7);
    let value = raw.len() - 221 + 20;
    raw[value..value + 32].fill(0xFF);
    let (code, why) = refuses(&mut board_for(&raw), &raw);
    assert!(code == REFUSED && why.contains("can't show all"), "{why}");
}

#[test]
fn the_pages_of_a_token_payment() {
    let own = Enrol::default().vote([3; 32]);
    let usdc = TOKENS.iter().find(|t| t.chain == SEPOLIA).unwrap().address;
    let to = "0x2222 2222 2222 2222 / 2222 2222 2222 2222 / 2222 2222";
    let listed = shown(&own.tx(&Tx::token(usdc, [0x22; 20], 2_500_000)));
    assert_eq!(
        listed,
        [
            &format!("Send test token / 2.5 USDC / {VALID}"),
            &format!("To / {to}"),
            "Token / 0x1c7D 4B19 6Cb0 C7B0 / 1d74 3Fbc 6116 a902 / 379C 7238 / On this board's list",
            FROM,
            "Send it? / 2.5 USDC / Nonce 7 / Sepolia / No network fee",
        ]
    );
    // the same contract on another network isn't on the list, and neither is another contract: the
    // raw amount, the contract in full, and a second approval
    for (vote, token) in [
        (
            Vote {
                chain: 84_532,
                ..own.clone()
            },
            usdc,
        ),
        (own.clone(), [0x44; 20]),
    ] {
        let tx = Tx::token(token, [0x22; 20], u128::MAX);
        let pages = shown(&vote.tx(&tx));
        let contract = winterlock_board::ui::address_lines(&token).join(" / ");
        assert_eq!(
            pages[..7],
            [
                "Unknown token / These bytes match a / token transfer. / Another contract can / use the same selector",
                "Unknown token / for a different / action. Token / identity and decimals / are unknown.",
                &format!("Token contract / {contract}"),
                &format!("Token recipient / {to}"),
                "Raw token units / 340282366920938463463 / 374607431768211455",
                &format!("Sends test ETH / 0 ETH / {VALID}"),
                "Selector / 0xa9059cbb / Calldata: / 68 bytes",
            ]
        );
        assert!(
            pages[7].starts_with("Calldata hash / ") && pages[9].starts_with("Unverified call / ")
        );
        assert!(pages[10].starts_with("Sign the call? / Contract call / Nonce 7 / "));
        assert_eq!(pages.len(), 11);
    }
}

/// A call: every field that is signed, the data by its hash.
#[test]
fn the_pages_of_a_call() {
    let own = Enrol::default().vote([3; 32]);
    let data = vec![0xde, 0xad, 0xbe, 0xef, 0x00];
    let hash = keccak256(&data);
    let row = |i: usize| {
        hash[8 * i..8 * i + 8]
            .chunks(2)
            .map(hex::encode)
            .collect::<Vec<_>>()
            .join(" ")
    };
    assert_eq!(
        shown(&own.tx(&Tx {
            value: 5,
            data,
            ..Default::default()
        })),
        [
            "Contract call / The board can't tell / what this call does. / An unverified call / can move assets or",
            "Contract call / grant access, even if / it sends zero ETH.",
            "Call target / 0x1111 1111 1111 1111 / 1111 1111 1111 1111 / 1111 1111",
            "Sends test ETH / 0.000000000000000005 / ETH / Nonce 7",
            "Selector / 0xdeadbeef / Calldata: / 5 bytes",
            &format!(
                "Calldata hash / {} / {} / {} / {}",
                row(0),
                row(1),
                row(2),
                row(3)
            ),
            FROM,
            "Unverified call / Sign only if you / verified the target / and the calldata hash / independently.",
            "Sign the call? / 0.000000000000000005 / ETH / Nonce 7 / Sepolia",
        ]
    );
    // selectors that hand out rights, and data too short for one
    for (data, page) in [
        (
            vec![0x09, 0x5e, 0xa7, 0xb3],
            "Careful / This selector can / grant permission to",
        ),
        (
            vec![0xa2, 0x2c, 0xb4, 0x65, 1],
            "Careful / This selector can / grant permission to",
        ),
        (
            vec![0x23, 0xb8, 0x72, 0xdd, 1],
            "Careful / This selector can / transfer assets from",
        ),
    ] {
        assert!(
            shown(&own.tx(&Tx {
                data,
                ..Default::default()
            }))[5]
                .starts_with(page)
        );
    }
    let short = shown(&own.tx(&Tx {
        data: vec![1, 2, 3],
        ..Default::default()
    }));
    assert_eq!(
        short[4],
        "Selector / Fewer than four bytes / Calldata: / 3 bytes"
    );
}

/// A call takes two approvals, each a hold of its own. The step between them takes no single press.
#[test]
fn a_call_is_approved_twice() {
    let raw = Enrol::default().vote([3; 32]).tx(&Tx {
        data: vec![1; 40],
        ..Default::default()
    });
    let mut b = board_for(&raw);
    ask(&mut b, 2, &raw);
    while title(&b) != "Unverified call" {
        b.button(Both);
        assert_ne!(title(&b), "Unverified call");
        b.button(Right);
    }
    let corner = b.screen().corner.clone();
    b.button(Right);
    assert_eq!(
        (b.screen().corner.clone(), b.screen().right.as_str()),
        (corner, "hold both: go on")
    );
    b.button(Both);
    assert_eq!(
        (title(&b), b.store().keys()[0].budget.count),
        ("Sign the call?", 0)
    );
    b.button(Both);
    assert_eq!(
        (title(&b), answer(&b, 2).unwrap().ty),
        ("Signed", ty::A_REPLY)
    );
}

#[test]
fn the_pages_of_a_message() {
    let own = Vote {
        site: "example.org".into(),
        ..Enrol::default().vote([3; 32])
    };
    let safe = FROM.replace("From Safe", "For Safe");
    let text = "Sign in to example.org and agree to the terms of use\n\nNonce: 1\nA\nB";
    assert_eq!(
        shown(&own.message(text.as_bytes())),
        [
            "Sign message / 66 bytes of text. / \\n ends a line.",
            "Message / Sign in to / example.org and agree / to the terms of use\\n / \\n",
            "Message / Nonce: 1\\n / A\\n / B",
            &safe,
            "Site / The computer says: / example.org",
            "Sign message? / Message, 66 bytes / Sepolia",
        ]
    );
    // every kind of mark: characters that the display doesn't have, a long word, a hidden space
    let text = "Gr\u{fc}\u{df}e \u{1f44b} \\ https://example.org/a/long/path \nok";
    let pages = shown(&own.message(text.as_bytes()));
    assert_eq!(
        pages[..4],
        [
            "Sign message / 50 bytes of text. / \\n ends a line. / \\ joins two lines. / \\u{..} is a character",
            "Sign message / by its number.",
            "Message / Gr\\u{fc}\\u{df}e / \\u{1f44b} \\\\ / https://example.org/\\ / a/long/path\\u{20}\\n",
            "Message / ok",
        ]
    );
    // bytes that aren't text, as hex and with a second approval
    let raw = own.message(&[0xFF, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]);
    let pages = shown(&raw);
    assert_eq!(pages[1], "Message, hex / ff00 0102 0304 0506 / 0708 090a");
    assert!(pages[4].starts_with("Not readable / This message isn't / readable text. Sign"));
    // the longest ones: each is shown whole, and fits (the bench checks every screen)
    for (message, pages) in [
        (vec![b'\n'; 2000], 500 + 4),
        (vec![b'x'; 2000], 25 + 4),
        (vec![b' '; 2000], 167 + 4),
        (vec![0; 2000], 125 + 4),
        (vec![0xFF; 2000], 63 + 5),
        ("\u{430}".repeat(1000).into_bytes(), 125 + 4),
    ] {
        assert_eq!(
            shown(&own.message(&message)).len(),
            pages,
            "{:?}",
            &message[..2]
        );
    }
}

/// Different messages never give the same pages (review.rs reads random texts back from theirs).
#[test]
fn no_two_messages_look_the_same() {
    let (flash, stamp) = ready_flash();
    let mut b = boot(Shared::from(flash));
    unlock(&mut b);
    let vote = Enrol::default().vote(stamp);
    let mut seen = std::collections::HashMap::new();
    for text in [
        "Sign in to example.org",
        "Sign in to\nexample.org",
        "Sign in to example.org\n",
        "Sign in to example.org ",
        "Sign in to  example.org",
        "Sign in to\\nexample.org",
        "a \nb",
        "a\n b",
        "a\nb",
        "a\\ b",
        "pay 1  000",
        "pay 1 000 ",
        "pay 1 000",
        "\u{fc}",
        "\\u{fc}",
        "u{fc}",
    ] {
        ask(&mut b, 2, &vote.message(text.as_bytes()));
        // the message's own pages, without the number of bytes
        let pages: Vec<_> = read_pages(&mut b)
            .into_iter()
            .filter(|p| p[0].starts_with("Message"))
            .collect();
        cancel(&mut b, 3);
        if let Some(other) = seen.insert(pages.clone(), text) {
            panic!("{text:?} looks like {other:?}: {pages:?}");
        }
    }
}

#[test]
fn the_pages_of_an_enrolment() {
    let mut b = boot(Shared::from(empty_flash()));
    unlock(&mut b);
    let kind = "Key type / leanSPHINCS:160-v1 / Experimental: tested, / not proved.";
    let until =
        "Valid until / 2027-01-15 / 09:00:00 UTC / The board can't check / it: it has no clock.";
    let last = "Make the key? / Key 1 of 4 / Sepolia / Takes about 30 s.";
    let own = pages_of(&mut b, &Enrol::default().bytes());
    assert_eq!(
        own,
        [
            "New payment key / This board can then / pay from your Safe / and sign messages on / its own.",
            &FROM.replace("From", "For"),
            "The key may / Approve payments, / calls, cancellations / and messages.",
            kind,
            until,
            last,
        ]
    );
    cancel(&mut b, 9);
    b.platform.sent.clear();
    let shared = pages_of(&mut b, &Enrol::shared().bytes());
    assert_eq!(
        shared,
        [
            "New payment key / Makes a key on this / board that approves / payments of this / shared Safe. It",
            "New payment key / counts as one of its / approvals.",
            "For Safe / 0x5a5A 5a5a 5A5a 5a5a / 5a5A 5a5A 5A5a 5a5A / 5A5A 5A5A / A shared Safe",
            &FROM
                .replace("From Safe", "Wallet")
                .replace("Your own Safe", "The wallet's Safe"),
            "The key may / Approve payments, / calls and / cancellations. No / messages.",
            kind,
            until,
            last,
        ]
    );
    // a date that the board can't write
    cancel(&mut b, 9);
    b.platform.sent.clear();
    let never = Enrol {
        deadline: u64::MAX,
        ..Default::default()
    };
    assert_eq!(refuses(&mut b, &never.bytes()).0, REFUSED);
    assert_eq!(
        (b.store().phase(), b.store().keys().len()),
        (Phase::Ready, 0)
    );
}
