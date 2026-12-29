// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatOwner} from "./FlatOwner.sol";

interface ISafeState {
    function nonce() external view returns (uint256);
    function getThreshold() external view returns (uint256);
}

/// The first three words name the credential, the signing purpose and the Safe.
/// The transaction carries all ten SafeTx words (data replaced by its hash).
/// The last length counts only the cryptographic proof. The remaining bytes
/// belong to the consumer and have no authority over the owner's verdict.
library SafeEnvelope {
    bytes32 constant DOMAIN = keccak256("EIP712Domain(uint256 chainId,address verifyingContract)");
    bytes32 constant TX_TYPE = keccak256(
        "SafeTx(address to,uint256 value,bytes data,uint8 operation,uint256 safeTxGas,uint256 baseGas,uint256 gasPrice,address gasToken,address refundReceiver,uint256 nonce)"
    );
    bytes32 constant MESSAGE_TYPE = keccak256("SafeMessage(bytes message)");

    function split(bytes calldata envelope)
        internal
        pure
        returns (uint128 row, uint8 kind, address account, bytes calldata proof, bytes calldata evidence)
    {
        (row, kind, account) = abi.decode(envelope[:96], (uint128, uint8, address));
        require(kind <= 2);
        uint256 start = kind == 2 ? 160 : 448;
        uint256 length = uint256(bytes32(envelope[start - 32:start]));
        require(length <= 32768);
        proof = envelope[start:start + length];
        evidence = envelope[start + length:];
    }

    function digest(address account, bool message, bytes calldata envelope) internal view returns (bytes32) {
        bytes32 domain = keccak256(abi.encode(DOMAIN, block.chainid, account));
        bytes32 body = message
            ? keccak256(abi.encode(MESSAGE_TYPE, bytes32(envelope[96:128])))
            : keccak256(abi.encodePacked(TX_TYPE, envelope[96:416]));
        return keccak256(abi.encodePacked(hex"1901", domain, body));
    }

    function nonce(bytes calldata envelope) internal pure returns (uint256) {
        return uint256(bytes32(envelope[384:416]));
    }
}

/// Candidate for Safe 1.4.1 and 1.5.0. Only enroll trees for reviewed Safes
/// with these nonce semantics. A matching selector alone cannot establish
/// the behavior of an arbitrary account. Unaudited. No proxy initializer.
contract FlatSafeOwner is FlatOwner {
    /// A member's code is the 45-byte ERC-1167 proxy followed by its genesis key.
    /// Any other code, including this implementation's own, has no genesis.
    function _genesisMaterial() internal view virtual override returns (bytes32 material) {
        assembly ("memory-safe") {
            if eq(extcodesize(address()), 77) {
                extcodecopy(address(), 0, 45, 32)
                material := mload(0)
            }
        }
    }

    /// The Safe named in the envelope is answered for the nonce it is executing. A caller without code, which is a
    /// read from outside the chain, learns whether a live key approved this Safe's transaction or message: Safe's
    /// service asks that way before it stores a confirmation. A contract in its constructor has no code either and
    /// gets the same answer. Any other contract is refused. One that is itself an owner of the named Safe and
    /// passes the question on to this member would otherwise turn one vote into two.
    function _validate(bytes32 digest, bytes calldata envelope, bool legacy) private view {
        (uint128 row, uint8 kind, address account, bytes calldata proof,) = SafeEnvelope.split(envelope);
        if (msg.sender != account && msg.sender.code.length != 0) revert InvalidProof();
        if (legacy && !_safeFrom14(account)) revert InvalidProof();
        bool message = kind == 2;
        if (SafeEnvelope.digest(account, message, envelope) != digest) revert InvalidProof();
        uint256 nonce = 0;
        if (!message) {
            nonce = SafeEnvelope.nonce(envelope);
            // Both Safe releases advance nonce before checking owners.
            if (msg.sender == account && ISafeState(account).nonce() != nonce + 1) revert InvalidProof();
        }
        _vote(Vote(row, account, digest, message, nonce, message ? 0 : kind), proof);
    }

    function isValidSignature(bytes32 digest, bytes calldata envelope) external view returns (bytes4) {
        _validate(digest, envelope, false);
        return msg.sig;
    }

    /// Safe 1.4 uses this entry point for transactions and, through its message
    /// handler, for messages. Earlier Safes use it too, but their message handler
    /// passes a message's raw bytes and they never check that the bytes hash to
    /// the digest, so a transaction approval would pass as a message signature. So the
    /// named Safe is asked for its version, also for a read from outside the chain.
    function isValidSignature(bytes calldata data, bytes calldata envelope) external view returns (bytes4) {
        if (data.length != 66) revert InvalidProof();
        _validate(keccak256(data), envelope, true);
        return msg.sig;
    }

    /// Whether the account says it is Safe 1.4 or later: it answers VERSION() with
    /// one short string that starts with none of 0., 1.0., 1.1., 1.2. and 1.3.
    function _safeFrom14(address account) internal view returns (bool from14) {
        assembly ("memory-safe") {
            let p := mload(0x40)
            mstore(p, shl(224, 0xffa1ad74))
            // Yul evaluates arguments right to left: call first, then read the size.
            let ok := staticcall(gas(), account, p, 4, p, 96)
            if and(ok, eq(returndatasize(), 96)) {
                let lead := shr(224, mload(add(p, 64)))
                let old := or(eq(shr(16, lead), 0x302e), or(eq(lead, 0x312e302e), eq(lead, 0x312e312e)))
                old := or(old, or(eq(lead, 0x312e322e), eq(lead, 0x312e332e)))
                from14 := and(and(eq(mload(p), 32), lt(mload(add(p, 32)), 33)), iszero(old))
            }
        }
    }
}
