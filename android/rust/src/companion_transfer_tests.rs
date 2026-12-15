use super::*;

const USDC: [u8; 20] = hex::h20("1c7D4B196Cb0C7B01d743Fbc6116a902379C7238");

fn place() -> Account {
    Account {
        chain: 11155111,
        safe: [1; 20],
        owner: [2; 20],
    }
}

fn payment() -> SafeTx {
    let mut data = vec![0xa9, 0x05, 0x9c, 0xbb];
    data.extend([0; 12]);
    data.extend([3; 20]);
    data.extend(U256::from_u64(4_000_001).0);
    SafeTx {
        to: USDC,
        data,
        safe_tx_gas: U256::from_u64(50_000),
        base_gas: U256::from_u64(100_000),
        gas_price: U256::from_u64(3),
        gas_token: USDC,
        refund_receiver: [4; 20],
        ..SafeTx::default()
    }
}

#[test]
fn pinned_token_and_separate_refund() {
    let mut tx = payment();
    let t = transfer(&tx, &place()).unwrap();
    assert!(!t.raw_call && !t.cancel && t.refund_usdc);
    assert_eq!(t.amount_usdc.as_deref(), Some("4.000001"));
    assert_eq!(t.token_units.as_deref(), Some("4000001"));
    assert_eq!(t.target, checksummed(&USDC));
    assert_eq!(t.recipient, checksummed(&[3; 20]));
    assert_eq!(t.gas_token, t.target);
    assert_eq!(t.receiver, checksummed(&[4; 20]));
    assert_eq!(t.base_refund, "0.3");
    assert_eq!(t.refund_at_limit, "0.45");
    assert_eq!(t.refund_units, "450000");
    assert_eq!(t.calldata, hex::encode0x(&tx.data));
    assert_eq!(t.selector.as_deref(), Some("0xa9059cbb"));

    tx.to = [8; 20];
    tx.data[36..].fill(0xff);
    let unknown = transfer(&tx, &place()).unwrap();
    assert!(unknown.raw_call && unknown.refund_usdc);
    assert_eq!(unknown.amount_usdc, None);
    assert_eq!(
        unknown.token_units.unwrap(),
        "115792089237316195423570985008687907853269984665640564039457584007913129639935"
    );
    tx.to = USDC;
    let mut other = place();
    other.chain = 421614;
    assert!(transfer(&tx, &other).is_err());
    tx.gas_token = [0; 20];
    let other_chain = transfer(&tx, &other).unwrap();
    assert!(other_chain.raw_call && !other_chain.refund_usdc);
    assert_eq!(other_chain.amount_usdc, None);
    let on_sepolia = transfer(&tx, &place()).unwrap();
    assert!(!on_sepolia.raw_call && !on_sepolia.refund_usdc);
    assert_eq!(on_sepolia.refund_at_limit, "0.00000000000045");
}

#[test]
fn contract_calls_preserve_selector_entire_payload_and_eth() {
    let mut tx = payment();
    tx.to = [8; 20];
    tx.data = vec![0xde, 0xad, 0xbe, 0xef, 0, 0, 0, 1];
    tx.value = U256::from_u64(17);
    let r = transfer(&tx, &place()).unwrap();
    assert!(r.raw_call && r.refund_usdc);
    assert_eq!(r.selector.as_deref(), Some("0xdeadbeef"));
    assert_eq!(r.calldata, "0xdeadbeef00000001");
    assert_eq!(r.value_wei, "17");
    assert_eq!(r.amount_eth, "0.000000000000000017");
    assert_eq!(r.token_units, None);
    tx.data.truncate(3);
    let short = transfer(&tx, &place()).unwrap();
    assert!(short.raw_call);
    assert_eq!(short.selector, None);
    assert_eq!(short.calldata, "0xdeadbe");
    tx.to = place().safe;
    tx.value = U256::ZERO;
    assert!(transfer(&tx, &place()).is_err());
    tx.data.clear();
    let cancel = transfer(&tx, &place()).unwrap();
    assert!(cancel.cancel && !cancel.raw_call);
}

#[test]
fn refuse_ambiguous_or_dangerous_requests() {
    let rejects = |change: fn(&mut SafeTx)| {
        let mut tx = payment();
        change(&mut tx);
        assert!(transfer(&tx, &place()).is_err());
    };
    rejects(|t| t.data.truncate(67));
    rejects(|t| t.data.push(0));
    rejects(|t| t.data[4] = 1);
    rejects(|t| t.data[16..36].fill(0));
    rejects(|t| t.data[16..36].copy_from_slice(&place().owner));
    rejects(|t| t.data[36..].fill(0));
    rejects(|t| t.value = U256::from_u64(1));
    rejects(|t| t.to = place().owner);
    rejects(|t| t.to = place().safe);
    rejects(|t| t.to = [0; 20]);
    rejects(|t| t.operation = Operation::DelegateCall);
    rejects(|t| t.gas_token = [5; 20]);
    rejects(|t| t.refund_receiver = [0; 20]);
    rejects(|t| t.base_gas = U256::from_u64(u64::MAX));
}

#[test]
fn display_the_same_immutable_flat_payment_or_cancellation_that_reserves_a_leaf() {
    use winterlock_core::{flat_offline::Device, flat_owner::Context, wots};
    let ctx = Context {
        chain: 31337,
        owner: [1; 20],
        plan: [2; 32],
        row: (1 << 64) + 1,
        stamp: [3; 32],
    };
    let safe = [5; 20];
    let tree = wots::Tree::create(&[1; 16], &[2; 32], 2, &wots::Prf::SIGNER).unwrap();
    let device = Device::new(ctx, safe, 7, &tree).unwrap();
    let live = device.registration();
    let mut journal = live.to_vec();
    for (to, amount) in [([6; 20], 42), (safe, 0)] {
        let tx = SafeTx {
            to,
            value: U256::from_u64(amount),
            nonce: U256::from_u64(7),
            ..SafeTx::default()
        };
        let request = device.review(live, 7, tx, &journal).unwrap();
        let mut shown = transfer(request.transaction(), &request.account()).unwrap();
        shown.second = request.second();
        assert_eq!(shown.second, amount == 0);
        assert_eq!(shown.cancel, request.is_cancellation());
        assert_eq!(shown.recipient, checksummed(&to));
        assert_eq!(shown.value_wei, amount.to_string());
        assert_eq!(shown.nonce, 7);
        assert!(!shown.raw_call);
        journal = request.reserve(&journal).unwrap();
    }
}
