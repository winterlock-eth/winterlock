//! Review the exact Safe transaction without requiring a signing protocol or key.
use super::checksummed;
use winterlock_core::{
    U256, hex,
    safe::{Account, Operation, SafeTx},
};

#[derive(Clone, uniffi::Record)]
pub struct TransferReview {
    pub target: String,
    pub recipient: String,
    pub amount_eth: String,
    pub value_wei: String,
    pub token_units: Option<String>,
    pub amount_usdc: Option<String>,
    pub raw_call: bool,
    pub selector: Option<String>,
    pub calldata: String,
    pub cancel: bool,
    pub nonce: u64,
    pub safe_tx_gas: u64,
    pub base_gas: u64,
    pub gas_price: u64,
    pub receiver: String,
    pub gas_token: String,
    pub refund_usdc: bool,
    pub base_refund: String,
    pub refund_at_limit: String,
    pub refund_units: String,
    pub second: bool,
}

pub fn transfer(tx: &SafeTx, at: &Account) -> Result<TransferReview, &'static str> {
    // Match the exact testnet address and six decimals in exposure/src/lib/chains.ts.
    // The request supplies no trusted token metadata, ABI names or amounts for display.
    let usdc = |address| {
        at.chain == 11155111 && address == hex::h20("1c7D4B196Cb0C7B01d743Fbc6116a902379C7238")
    };
    let refund_usdc = usdc(tx.gas_token);
    if tx.operation != Operation::Call {
        return Err("Delegatecalls are not supported.");
    }
    if tx.gas_token != [0; 20] && !refund_usdc {
        return Err("Only test ETH and Sepolia USDC refunds are supported.");
    }
    let cancel = at.is_cancellation(tx);
    if tx.to == [0; 20] || tx.to == at.owner || (tx.to == at.safe && !cancel) {
        return Err("Invalid target. Calls to this Safe are limited to cancellation.");
    }

    // Only the canonical transfer(address,uint256) shape may display decoded fields.
    // Any other contract can implement that selector, so an unpinned token still needs
    // raw review and the second approval. Never silently downgrade malformed transfers.
    let mut recipient = tx.to;
    let mut token_units = None;
    let mut amount_usdc = None;
    if tx.data.starts_with(&[0xa9, 0x05, 0x9c, 0xbb]) {
        if tx.data.len() != 68 || tx.data[4..16] != [0; 12] || !tx.value.is_zero() {
            return Err("Malformed token transfer or unexpected ETH attached.");
        }
        recipient.copy_from_slice(&tx.data[16..36]);
        let amount = U256::from_be_bytes(tx.data[36..68].try_into().unwrap());
        if recipient == [0; 20] || recipient == at.owner || recipient == at.safe || amount.is_zero()
        {
            return Err("Check the token recipient and amount.");
        }
        token_units = Some(amount.to_dec_string());
        if usdc(tx.to) {
            amount_usdc = Some(amount.format_units(6));
        }
    }
    let raw_call = !cancel && amount_usdc.is_none() && (!tx.data.is_empty() || tx.value.is_zero());
    let gas = |v: U256| v.to_u64().ok_or("Unsupported gas or nonce value.");
    let (price, base, limit) = (gas(tx.gas_price)?, gas(tx.base_gas)?, gas(tx.safe_tx_gas)?);
    if price > 0 && (tx.refund_receiver == [0; 20] || tx.refund_receiver == at.owner || limit == 0)
    {
        return Err("A paid refund must name its receiver and call gas limit.");
    }
    // Same comparison amount as mostPaid in app/src/lib/safe.ts. The Safe counts
    // overhead around the call as well, so this is not an absolute upper bound.
    let decimals = if refund_usdc { 6 } else { 18 };
    let refund = |gas: u64| U256::from_u128(u128::from(gas) * u128::from(price));
    let at_limit = refund(base.checked_add(limit).ok_or("Gas sum is too large.")?);
    Ok(TransferReview {
        target: checksummed(&tx.to),
        recipient: checksummed(&recipient),
        amount_eth: tx.value.format_units(18),
        value_wei: tx.value.to_dec_string(),
        token_units,
        amount_usdc,
        raw_call,
        selector: tx.data.get(..4).map(hex::encode0x),
        calldata: hex::encode0x(&tx.data),
        cancel,
        nonce: gas(tx.nonce)?,
        safe_tx_gas: limit,
        base_gas: base,
        gas_price: price,
        receiver: checksummed(&tx.refund_receiver),
        gas_token: checksummed(&tx.gas_token),
        refund_usdc,
        base_refund: refund(base).format_units(decimals),
        refund_at_limit: at_limit.format_units(decimals),
        refund_units: at_limit.to_dec_string(),
        second: false,
    })
}

#[cfg(test)]
#[path = "companion_transfer_tests.rs"]
mod transfer_tests;

/// Host qualification and the explicitly enabled local phone rehearsal only.
#[cfg(any(not(target_os = "android"), feature = "flat-prototype"))]
pub fn flat_review(request: &winterlock_core::flat_offline::Review<'_>) -> Result<TransferReview, &'static str> {
    let mut shown = transfer(request.transaction(), &request.account())?;
    shown.second = request.second();
    Ok(shown)
}
