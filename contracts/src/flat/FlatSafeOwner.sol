// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatOwner} from "./FlatOwner.sol";

interface ISafeState {
    function nonce() external view returns (uint256);
    function getThreshold() external view returns (uint256);
}

/// The first two words identify the credential and signing purpose. The
/// transaction carries all ten SafeTx words (data replaced by its hash).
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
        returns (uint128 row, uint8 kind, bytes calldata proof, bytes calldata evidence)
    {
        (row, kind) = abi.decode(envelope[:64], (uint128, uint8));
        require(kind <= 2);
        uint256 start = kind == 2 ? 128 : 416;
        uint256 length = uint256(bytes32(envelope[start - 32:start]));
        require(length <= 32768);
        proof = envelope[start:start + length];
        evidence = envelope[start + length:];
    }

    function digest(address account, bool message, bytes calldata envelope) internal view returns (bytes32) {
        bytes32 domain = keccak256(abi.encode(DOMAIN, block.chainid, account));
        bytes32 body = message
            ? keccak256(abi.encode(MESSAGE_TYPE, bytes32(envelope[64:96])))
            : keccak256(abi.encodePacked(TX_TYPE, envelope[64:384]));
        return keccak256(abi.encodePacked(hex"1901", domain, body));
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

    function _validate(bytes32 digest, bytes calldata envelope) private view {
        (uint128 row, uint8 kind, bytes calldata proof,) = SafeEnvelope.split(envelope);
        bool message = kind == 2;
        if (SafeEnvelope.digest(msg.sender, message, envelope) != digest) revert InvalidProof();
        uint256 nonce = 0;
        if (!message) {
            nonce = uint256(bytes32(envelope[352:384]));
            // Both Safe releases advance nonce before checking owners.
            if (ISafeState(msg.sender).nonce() != nonce + 1) revert InvalidProof();
        }
        _vote(Vote(row, msg.sender, digest, message, nonce, message ? 0 : kind), proof);
    }

    function isValidSignature(bytes32 digest, bytes calldata envelope) external view returns (bytes4) {
        _validate(digest, envelope);
        return msg.sig;
    }

    function isValidSignature(bytes calldata data, bytes calldata envelope) external view returns (bytes4) {
        if (data.length != 66) revert InvalidProof();
        _validate(keccak256(data), envelope);
        return msg.sig;
    }
}
