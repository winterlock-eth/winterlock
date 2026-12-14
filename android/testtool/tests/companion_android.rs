//! Exercise the APK's actual exported signer against the extension's QR collector.
//! All keys here are disposable test vectors. The transfer fields are from a local
//! Sepolia-fork companion journey, with the test account and relayer's native refund.
use winterlock_admin::{
    AdminKey, Signed, companion_identity, new_companion, new_evm_companion, read_request, review_companion,
};
use winterlock_admin_tool::companion::{self, CompanionAnswer};
use winterlock_core::{
    admin::{AdminKeyInfo, Ask, KeyRef, Op, Request},
    admin_owner::{parse_tx_signature, tree_seed},
    hex,
    safe::decode_tx,
    wots,
};

fn collect(raw: &[u8], signed: &Signed) -> Vec<u8> {
    let mut collector = CompanionAnswer::new(raw).unwrap();
    let mut parts: Vec<_> = (0..signed.fragments())
        .map(|_| signed.next_part())
        .collect();
    parts.reverse();
    for part in parts {
        collector.take(&part).unwrap();
    }
    collector.result().unwrap()
}

#[test]
fn legacy_pairing_certificate_payment_and_retries() {
    pairing_certificate_payment_and_retries(false);
}

#[test]
fn evm_pairing_certificate_payment_and_retries() {
    pairing_certificate_payment_and_retries(true);
}

fn pairing_certificate_payment_and_retries(evm: bool) {
    let admin = if evm { AdminKey::from_evm_seed } else { AdminKey::from_seed };
    let k = admin(vec![1; 16]).unwrap();
    let device = if evm { new_evm_companion } else { new_companion };
    let fresh = device(k.clone(), vec![2; 32]).unwrap();
    let id = companion_identity(k.clone(), fresh.clone()).unwrap();
    assert!(companion_identity(AdminKey::from_seed(vec![3; 16]).unwrap(), fresh.clone()).is_err());
    let bytes = companion::setup(&id.qr).unwrap();
    let info = AdminKeyInfo::from_cbor(&bytes[32..]).unwrap();
    let pk = bytes[..32].try_into().unwrap();
    assert_ne!(info.key.key, pk);
    let pairing = Request {
        owner: info.owner,
        number: 1,
        ask: Ask::Op(Op::Set {
            slot: 1,
            was: KeyRef::NONE,
            key: KeyRef::f(pk),
        }),
    };
    let pairing_qr = ur::ur::encode(
        &pairing.to_cbor(),
        &ur::Type::Custom(winterlock_admin::REQUEST_TYPE),
    )
    .to_uppercase();
    let req = read_request(pairing_qr.clone()).unwrap();
    let signed = k.sign(req.clone(), None).unwrap();
    let log = k.log_records(vec![], req, signed).unwrap();
    let mut raw = vec![1, 0];
    raw.extend(pk);
    raw.extend(11155111u32.to_be_bytes());
    raw.extend(info.owner);
    raw.extend([7; 20]);
    raw.push(1);
    raw.extend(1u32.to_be_bytes());
    raw.extend(0u32.to_be_bytes());
    if !evm {
        assert_eq!(
            hex::encode(&raw),
            include_str!("../../rust/fixtures/companion-header.hex").trim()
        );
    }
    let enroll = CompanionAnswer::new(&raw).unwrap().qr();
    let review = |state: &Vec<u8>, qr: String| {
        review_companion(k.clone(), log.clone(), state.clone(), qr, vec![5; 32])
    };
    assert!(
        review_companion(
            k.clone(),
            vec![],
            fresh.clone(),
            enroll.clone(),
            vec![5; 32]
        )
        .is_err()
    );
    for idx in [2, 38, 78, 82] {
        let mut bad = raw.clone();
        bad[idx] ^= 2;
        assert!(
            review(
                &fresh,
                ur::ur::encode(&bad, &ur::Type::Custom(companion::REQUEST))
            )
            .is_err()
        );
    }
    let tree = review(&fresh, enroll.clone()).unwrap();
    assert!(tree.sign_reserved(fresh.clone()).is_err());
    let enrolled = tree.reserve(fresh.clone()).unwrap();
    assert!(tree.reserve(enrolled.clone()).is_err());
    let certificate = tree.sign_reserved(enrolled.clone()).unwrap();
    let checked = collect(&raw, &certificate);
    let root: wots::Value = checked[..wots::N].try_into().unwrap();
    assert_eq!(tree.details().root, hex::encode0x(&root));
    let again = review(&enrolled, enroll.clone()).unwrap();
    assert!(again.details().repeat);
    assert_eq!(
        again.sign_reserved(enrolled.clone()).unwrap().bytes(),
        certificate.bytes()
    );
    let at = companion::parse(&raw).unwrap().at;
    raw[1] = 1;
    raw.extend(root);
    let fields =
        hex::decode(include_str!("../../rust/fixtures/companion-transfer.hex").trim()).unwrap();
    raw.extend(&fields);
    let payment = CompanionAnswer::new(&raw).unwrap().qr();
    let fixture = format!("{pairing_qr}\n{enroll}\n{payment}\n");
    if !evm {
        assert_eq!(
            fixture,
            include_str!("../../rust/fixtures/companion-requests.txt")
        );
    }
    let tx = decode_tx(&fields).unwrap();
    let hash = tx.hash(at.chain, &at.safe);
    assert!(review(&fresh, payment.clone()).is_err());
    let a = review(&enrolled, payment.clone()).unwrap();
    let d = a.details();
    assert_eq!(d.digest, hex::encode0x(&hash));
    let t = d.transfer.unwrap();
    assert_eq!(t.amount_eth, "0.01");
    assert_eq!(t.safe_tx_gas, 61_997);
    assert_eq!(t.base_refund, "0.001670709677132971");
    assert_eq!(t.gas_price, 1);
    assert!(!t.second && !t.cancel);
    assert!(a.sign_reserved(enrolled.clone()).is_err());
    let used = a.reserve(enrolled.clone()).unwrap();
    let signed = a.sign_reserved(used.clone()).unwrap();
    let data = collect(&raw, &signed);
    let sig = parse_tx_signature(&data).unwrap();
    assert_eq!(sig.safe, at.safe);
    assert_eq!(sig.words, tx.words());
    assert_eq!(sig.which, 0);
    assert_eq!(
        wots::verify_root(&tree_seed(&at), 0, &hash, sig.wots_sig, sig.path),
        Some(root)
    );
    let retry = review(&used, payment).unwrap();
    assert!(retry.details().repeat);
    assert_eq!(
        retry.sign_reserved(used.clone()).unwrap().bytes(),
        signed.bytes()
    );
    let qr = |r: &[u8]| ur::ur::encode(r, &ur::Type::Custom(companion::REQUEST));
    for idx in [87, 111 + 52, 111 + 149, 111 + 189] {
        let mut bad = raw.clone();
        bad[idx] ^= 1;
        assert!(review(&used, qr(&bad)).is_err());
    }
    let mut bad = raw.clone();
    bad.push(1);
    assert!(review(&used, qr(&bad)).is_err());
    assert!(
        review(&enrolled, qr(&bad))
            .unwrap()
            .details()
            .transfer
            .unwrap()
            .raw_call
    );
    for chain in [1u32, 10, 42161] {
        let mut bad = raw.clone();
        bad[34..38].copy_from_slice(&chain.to_be_bytes());
        assert!(review(&used, qr(&bad)).is_err());
    }
    let mut bad = raw.clone();
    bad[111 + 169..111 + 189].fill(0); // implicit refund receiver
    assert!(review(&used, qr(&bad)).is_err());
    let mut cancel = raw.clone();
    cancel[111..111 + 20].copy_from_slice(&at.safe);
    cancel[111 + 20..111 + 52].fill(0);
    let alternative = review(&used, qr(&cancel)).unwrap();
    assert!(alternative.details().transfer.unwrap().cancel);

    // Hash vectors from viem's hashMessage and hashTypedData, independent of the phone.
    let personal = "Sign in to Winterlock test";
    let typed = r#"["Mail",[["name","string","A dapp"],["version","string","1"],["chainId","uint256","11155111"]],[["to","address","0x0707070707070707070707070707070707070707"],["contents","string","Hello from a test page"]]]"#;
    let site = b"https://test.example";
    let message = |kind: u8, h: &str, body: &str| {
        let mut b = raw[..87].to_vec();
        b[1] = kind;
        b.extend(hex::decode_array::<32>(h).unwrap());
        b.push(site.len() as u8);
        b.extend(site);
        b.extend(body.as_bytes());
        b
    };
    let p = message(
        2,
        "8a05be7a4432342a22f9048d36aecfe50e3aea48b659b65bcf55847b2c3b488c",
        personal,
    );
    let t = message(
        3,
        "90dde7e53c4e2173cc8c9e43441f0ed5f5708b478d42b1ed99e8db643192df49",
        typed,
    );
    let mut previous = used.clone();
    for b in [&p, &t] {
        let approved = review(&previous, qr(b)).unwrap();
        let details = approved.details();
        let m = details.message.unwrap();
        assert_eq!(m.site, "https://test.example");
        assert_eq!(m.typed, b[1] == 3);
        assert!(m.content.contains(if m.typed {
            "Hello from a test page"
        } else {
            personal
        }));
        assert!(details.transfer.is_none() && !details.repeat);
        assert!(approved.sign_reserved(previous.clone()).is_err());
        let next = approved.reserve(previous).unwrap();
        let sig = approved.sign_reserved(next.clone()).unwrap();
        assert_eq!(
            collect(b, &sig).len(),
            128 + winterlock_core::leansphincs_f::SIG_BYTES
        );
        let retry = review(&next, qr(b)).unwrap();
        assert!(retry.details().repeat);
        assert_eq!(retry.reserve(next.clone()).unwrap(), next);
        assert_eq!(
            retry.sign_reserved(next.clone()).unwrap().bytes(),
            sig.bytes()
        );
        previous = next;
        for idx in [86, 87, 119, b.len() - 1] {
            let mut changed = b.clone();
            changed[idx] ^= 1;
            assert!(review(&previous, qr(&changed)).is_err());
        }
    }

    // Test a real one-time signature on a decoded ERC-20 transfer and an arbitrary CALL.
    let mut token = raw.clone();
    token[111..131].copy_from_slice(&hex::h20("1c7d4b196cb0c7b01d743fbc6116a902379c7238"));
    token[131..163].fill(0);
    token[111 + 220] = 1; // nonce 1
    token.extend(hex::decode("a9059cbb").unwrap());
    token.extend([0; 12]);
    token.extend([9; 20]);
    token.extend(winterlock_core::U256::from_u64(1_500_000).0);
    let mut call = raw.clone();
    call[111 + 220] = 2;
    call.extend([0xde, 0xad, 0xbe, 0xef, 1, 2, 3]);
    let codes = format!("{}\n{}\n{}\n{}\n", qr(&p), qr(&t), qr(&token), qr(&call));
    if !evm {
        assert_eq!(
            codes,
            include_str!("../../rust/fixtures/companion-actions.txt")
        );
    }
    for b in [&token, &call] {
        let approval = review(&previous, qr(b)).unwrap();
        let display = approval.details().transfer.unwrap();
        if display.nonce == 1 {
            assert_eq!(display.amount_usdc.as_deref(), Some("1.5"));
            assert!(!display.raw_call);
        } else {
            assert_eq!(display.calldata, "0xdeadbeef010203");
            assert!(display.raw_call);
        }
        let next = approval.reserve(previous).unwrap();
        let result = collect(b, &approval.sign_reserved(next.clone()).unwrap());
        let sig = parse_tx_signature(&result).unwrap();
        let tx = decode_tx(&b[111..]).unwrap();
        assert_eq!(sig.words, tx.words());
        assert_eq!(
            wots::verify_root(
                &tree_seed(&at),
                2 * display.nonce,
                &tx.hash(at.chain, &at.safe),
                sig.wots_sig,
                sig.path
            ),
            Some(root)
        );
        previous = next;
    }
    // A replacement phone with the original admin words has a different transaction key.
    let words = winterlock_admin::words_of_seed(vec![1; 16]).unwrap();
    let recovered =
        admin(winterlock_admin::seed_of_words(words.join(" ")).unwrap()).unwrap();
    let fresh_device = new_evm_companion(recovered.clone(), vec![8; 32]).unwrap();
    let replacement = companion_identity(recovered.clone(), fresh_device.clone()).unwrap();
    assert_eq!(k.view().owner, recovered.view().owner);
    assert_ne!(replacement.key, id.key);
    let identity = companion::setup(&replacement.recovery_qr).unwrap();
    let new_key = identity[..32].try_into().unwrap();
    let replace = Request {
        owner: info.owner,
        number: 2,
        ask: Ask::Op(Op::Set {
            slot: 1,
            was: KeyRef::f(pk),
            key: KeyRef::f(new_key),
        }),
    };
    let req = read_request(ur::ur::encode(
        &replace.to_cbor(),
        &ur::Type::Custom(winterlock_admin::REQUEST_TYPE),
    ))
    .unwrap();
    let signed = recovered.sign(req.clone(), None).unwrap();
    let history = recovered.log_records(vec![], req, signed).unwrap();
    let new_review = |b: &[u8]| {
        review_companion(
            recovered.clone(),
            history.clone(),
            fresh_device.clone(),
            qr(b),
            vec![6; 32],
        )
    };
    assert!(new_review(&raw).is_err());
    let mut new_tree = raw[..87].to_vec();
    new_tree[1] = 0;
    new_tree[2..34].copy_from_slice(&new_key);
    new_tree[82] = 2;
    let reservation = new_review(&new_tree).unwrap();
    assert_ne!(reservation.details().root, tree.details().root);
    let cert = reservation
        .sign_reserved(reservation.reserve(fresh_device).unwrap())
        .unwrap();
    collect(&new_tree, &cert);

    // A later admin operation on the paired slot disables its previous generation.
    let clear = Request {
        owner: info.owner,
        number: 2,
        ask: Ask::Op(Op::Set {
            slot: 1,
            was: KeyRef::f(pk),
            key: KeyRef::NONE,
        }),
    };
    let clear = read_request(ur::ur::encode(
        &clear.to_cbor(),
        &ur::Type::Custom(winterlock_admin::REQUEST_TYPE),
    ))
    .unwrap();
    let signature = k.sign(clear.clone(), None).unwrap();
    let mut revoked = log.clone();
    revoked.extend(k.log_records(log.clone(), clear, signature).unwrap());
    assert!(review_companion(k.clone(), revoked, used.clone(), qr(&raw), vec![5; 32]).is_err());
    raw[111 + 51] ^= 1;
    // A changed transfer cannot consume the reserve, even if the browser
    // missed the first response. Two competing cancel reviews still race.
    assert!(review(&used, qr(&raw)).is_err());
    cancel[111 + 116] ^= 1; // change the base gas
    let second = review(&used, qr(&cancel)).unwrap();
    assert!(second.details().transfer.unwrap().second);
    let both = second.reserve(used).unwrap();
    assert!(alternative.reserve(both.clone()).is_err());
    assert!(alternative.sign_reserved(both.clone()).is_err());
    assert!(second.sign_reserved(both.clone()).is_ok());
    assert!(review(&both, qr(&cancel)).unwrap().details().repeat);
    raw[111 + 51] ^= 2;
    assert!(review(&both, qr(&raw)).is_err());
}

#[test]
fn first_wallet_two_commits_and_one_answer() {
    use winterlock_admin::review_companion_pair;
    let k = AdminKey::from_seed(vec![1; 16]).unwrap();
    let fresh = new_companion(k.clone(), vec![2; 32]).unwrap();
    let mut header =
        hex::decode(include_str!("../../rust/fixtures/companion-header.hex").trim()).unwrap();
    let owner = header[38..58].try_into().unwrap();
    header[58..78].copy_from_slice(&companion::solo_safe(&owner));
    let pairing = Request {
        owner,
        number: 1,
        ask: Ask::Op(Op::Set {
            slot: 1,
            was: KeyRef::NONE,
            key: KeyRef::f(header[2..34].try_into().unwrap()),
        }),
    };
    let raw = companion::pair_request(&pairing.to_cbor(), &header).unwrap();
    let encode =
        |b: &[u8]| ur::ur::encode(b, &ur::Type::Custom(companion::PAIR_REQUEST)).to_uppercase();
    let qr = encode(&raw);
    assert_eq!(
        qr,
        include_str!("../../signer/src/test/resources/companion-pair.txt").trim()
    );
    let admin_qr = ur::ur::encode(
        &pairing.to_cbor(),
        &ur::Type::Custom(winterlock_admin::REQUEST_TYPE),
    );
    let mut collector = companion::CompanionPair::new(&admin_qr, &header).unwrap();
    assert_eq!(collector.qr(), qr);
    assert!(read_request(qr.clone()).is_err());
    let review = |log, state, random| {
        review_companion_pair(k.clone(), log, state, qr.clone(), vec![random; 32])
    };
    let other = new_companion(k.clone(), vec![3; 32]).unwrap();
    assert!(review(vec![], other.clone(), 4).is_err());
    for idx in [0, 2, 3, 39, 59, 79, 83, 87] {
        let mut bad = raw.clone();
        bad[idx] ^= 1;
        assert!(
            review_companion_pair(k.clone(), vec![], fresh.clone(), encode(&bad), vec![4; 32])
                .is_err()
        );
    }

    let first = review(vec![], fresh.clone(), 4).unwrap();
    assert_eq!(first.pairing().owner, first.details().owner);
    assert_eq!(first.pairing().number, 1);
    assert!(!first.details().repeat);
    assert!(first.pairing_records(vec![], other).is_err());
    assert!(first.reserve(vec![], fresh.clone()).is_err());
    let log = first.pairing_records(vec![], fresh.clone()).unwrap();
    assert_eq!(log.len(), 1);
    assert!(first.pairing_records(log.clone(), fresh.clone()).is_err());
    let mut changed = log.clone();
    changed[0].answer[10] ^= 1;
    assert!(first.reserve(changed, fresh.clone()).is_err());

    // Restart after the admin write. No second admin signature or duplicate line.
    let resumed = review(log.clone(), fresh.clone(), 5).unwrap();
    assert!(
        resumed
            .pairing_records(log.clone(), fresh.clone())
            .unwrap()
            .is_empty()
    );
    assert!(resumed.sign_reserved(log.clone(), fresh.clone()).is_err());
    let committed = resumed.reserve(log.clone(), fresh).unwrap();
    assert!(resumed.sign_reserved(vec![], committed.clone()).is_err());
    let signed = resumed
        .sign_reserved(log.clone(), committed.clone())
        .unwrap();
    let parts: Vec<_> = (0..signed.fragments())
        .map(|_| signed.next_part())
        .collect();
    for part in parts.iter().rev() {
        collector.take(part).unwrap();
    }
    let answer = signed.bytes();
    let (admin, certificate) = companion::split_pair_answer(&answer).unwrap();
    assert_eq!(admin, log[0].answer);
    assert_eq!(collector.admin().unwrap(), admin);
    assert_eq!(
        &collector.enrollment().unwrap()[..wots::N],
        &certificate[32..32 + wots::N]
    );
    assert!(winterlock_admin_tool::answer_call(admin).is_ok());
    let tree = review_companion(
        k.clone(),
        log.clone(),
        committed.clone(),
        CompanionAnswer::new(&header).unwrap().qr(),
        vec![6; 32],
    )
    .unwrap();
    assert_eq!(
        tree.sign_reserved(committed.clone()).unwrap().bytes(),
        certificate
    );

    // Restart after the tree write. Even new entropy must return the identical answer.
    let retry = review(log.clone(), committed.clone(), 7).unwrap();
    assert!(retry.details().repeat);
    assert_eq!(
        retry.reserve(log.clone(), committed.clone()).unwrap(),
        committed
    );
    assert_eq!(retry.sign_reserved(log, committed).unwrap().bytes(), answer);
}
