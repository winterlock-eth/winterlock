package eth.winterlock.admin

import eth.winterlock.admin.core.CompanionDetails
import eth.winterlock.admin.core.TransferReview

/** Only values decoded or derived on this phone from the exact request being approved. */
internal fun Page.companionDetails(d: CompanionDetails) {
    val tx = d.transfer
    title(when {
        tx == null -> "Enroll a signing tree"
        tx.cancel -> "Cancel at nonce ${tx.nonce}"
        tx.amountUsdc != null -> "Send ${tx.amountUsdc} test USDC"
        tx.tokenUnits != null -> "Review an unverified token call"
        tx.rawCall -> "Review a contract call"
        else -> "Send ${tx.amountEth} test ETH"
    })
    warn("TESTNET ONLY   ${d.network}")
    heading("SAFE")
    mono(addressText(d.safe))
    if (tx == null) {
        text("This certificate authorizes this phone's one-time keys for Safe nonces ${d.start} through ${d.start + 511uL}. It does not send funds.")
        warn("Check the full Safe address and network independently before enrolling.")
    } else {
        callDetails(tx)
        if (tx.cancel) warn("A zero-value call to the Safe can replace a pending transaction at this nonce. The network decides which executes.")
        if (tx.second) warn("This is the second and last version for this nonce. Either signed version could execute.")
        refundDetails(tx)
        warn("The phone cannot check the chain, simulate this call or tell whether the recipient runs code.")
    }
    if (d.repeat) warn("Already reserved on this phone. Approving again returns the same signature.")
    heading("OWNER")
    mono(addressText(d.owner))
    text("Device slot ${d.slot} · Admin operation ${d.setting} · Tree starts at nonce ${d.start}")
    heading("TREE ROOT")
    mono(d.root, 14f)
    heading(if (tx == null) "CERTIFICATE HASH" else "SAFE TRANSACTION HASH")
    mono(d.digest, 14f)
}

private fun Page.callDetails(tx: TransferReview) {
    heading(when {
        tx.cancel -> "RECIPIENT • THIS SAFE"
        tx.tokenUnits != null -> "TOKEN CONTRACT"
        tx.rawCall -> "CALL TARGET"
        else -> "RECIPIENT"
    })
    mono(addressText(tx.target))
    if (tx.tokenUnits != null) {
        if (tx.amountUsdc != null) {
            text("Sepolia USDC · 6 decimals · ${tx.amountUsdc} test USDC")
            note("This address matches the phone's offline token list. Check the recipient.")
        } else {
            warn("These bytes match transfer(address,uint256). Another contract can use the same selector for a different action. Token identity and decimals are unknown.")
        }
        heading("TOKEN RECIPIENT")
        mono(addressText(tx.recipient))
        heading("TOKEN AMOUNT • RAW UNITS")
        mono(tx.tokenUnits!!, 15f)
    }
    text("CALL · Nonce ${tx.nonce} · ${tx.amountEth} test ETH")
    mono("${tx.valueWei} wei", 15f)
    if (tx.rawCall) {
        when (tx.selector) {
            "0x095ea7b3", "0xa22cb465" -> warn("This selector can grant permission to move your assets. Verify the spender and limits independently.")
            "0x23b872dd" -> warn("This selector can transfer assets from another address. Check the source, recipient and amount or token ID.")
            else -> warn("An unverified call can move assets or grant access, even if it sends zero ETH.")
        }
    }
    if (tx.calldata == "0x") {
        note("Empty calldata")
    } else {
        heading("SELECTOR")
        mono(tx.selector ?: "Fewer than four bytes")
        heading("FULL CALLDATA • ${(tx.calldata.length - 2) / 2} BYTES")
        mono(tx.calldata, 14f)
    }
}

private fun Page.refundDetails(tx: TransferReview) {
    val currency = if (tx.refundUsdc) "test USDC" else "test ETH"
    val unit = if (tx.refundUsdc) "raw USDC units" else "wei"
    heading("REFUND IN " + if (tx.refundUsdc) "SEPOLIA USDC" else "TEST ETH")
    if (tx.refundUsdc) {
        note("Gas token · 6 decimals")
        mono(addressText(tx.gasToken))
    }
    mono("Call gas   ${tx.safeTxGas}\nBase gas   ${tx.baseGas}\nGas price  ${tx.gasPrice} $unit")
    heading("REFUND RECEIVER")
    mono(addressText(tx.receiver))
    if (tx.gasPrice > 0uL) {
        text("Base refund at the signed price is ${tx.baseRefund} $currency. Including the call gas limit gives ${tx.refundAtLimit} $currency.")
        mono("${tx.refundUnits} $unit", 15f)
        warn("Actual gas use and overhead can change the refund. A failed transfer can still cost a refund. Check the gas price, token and receiver.")
    } else {
        text("No gas refund.")
    }
}

/** A separate explicit decision for a call whose effects this phone cannot determine. */
internal fun Page.rawCallConfirmation(tx: TransferReview) {
    check(tx.rawCall)
    title("Confirm an unverified testnet call")
    warn("Sign only if you independently verified the target and every byte of calldata. This contract could transfer assets or allow someone else to spend them.")
    callDetails(tx)
    refundDetails(tx)
}
