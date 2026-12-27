//! Review the exact Safe transaction without requiring a signing protocol or key.
use super::{
    checksummed,
    request::{check_transaction, refund, token_transfer, tokens::token},
};
use winterlock_core::{
    U256, hex,
    safe::{Account, SafeTx},
};

#[derive(Clone, uniffi::Record)]
pub struct TransferReview {
    pub target: String,
    pub recipient: String,
    pub amount_eth: String,
    pub value_wei: String,
    pub token_units: Option<String>,
    /// Set only for a token on the phone's list, with its symbol.
    pub token_amount: Option<String>,
    pub token_symbol: Option<String>,
    pub raw_call: bool,
    pub selector: Option<String>,
    pub calldata: String,
    pub cancel: bool,
    pub nonce: u64,
    pub safe_tx_gas: u64,
    pub base_gas: u64,
    pub gas_price: u64,
    pub receiver: String,
    pub base_refund: String,
    pub refund_at_limit: String,
    pub refund_units: String,
    pub second: bool,
}

pub fn transfer(tx: &SafeTx, at: &Account) -> Result<TransferReview, &'static str> {
    check_transaction(tx, &at.owner, &at.safe)?;
    let cancel = at.is_cancellation(tx);
    // Only the canonical transfer(address,uint256) shape may display decoded fields.
    // Any other contract can implement that selector, so an unlisted token still needs
    // raw review and the second approval.
    let sent = token_transfer(tx);
    let (recipient, units) = sent.unwrap_or((tx.to, tx.value));
    let token = sent.and_then(|_| token(at.chain, &tx.to));
    let raw_call = !cancel && token.is_none() && !tx.data.is_empty();
    let gas = |v: U256| v.to_u64().ok_or("Unsupported gas or nonce value.");
    let (price, base) = (gas(tx.gas_price)?, gas(tx.base_gas)?);
    // Same comparison amount as mostPaid in app/src/lib/safe.ts. The Safe counts
    // overhead around the call as well, so this is not an absolute upper bound.
    let at_limit = refund(tx).ok_or("Gas sum is too large.")?;
    Ok(TransferReview {
        target: checksummed(&tx.to),
        recipient: checksummed(&recipient),
        amount_eth: tx.value.format_units(18),
        value_wei: tx.value.to_dec_string(),
        token_units: sent.map(|_| units.to_dec_string()),
        token_amount: token.map(|t| units.format_units(t.decimals)),
        token_symbol: token.map(|t| t.symbol.into()),
        raw_call,
        selector: tx.data.get(..4).map(hex::encode0x),
        calldata: hex::encode0x(&tx.data),
        cancel,
        nonce: gas(tx.nonce)?,
        safe_tx_gas: gas(tx.safe_tx_gas)?,
        base_gas: base,
        gas_price: price,
        receiver: checksummed(&tx.refund_receiver),
        base_refund: U256::from_u128(u128::from(base) * u128::from(price)).format_units(18),
        refund_at_limit: at_limit.format_units(18),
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
