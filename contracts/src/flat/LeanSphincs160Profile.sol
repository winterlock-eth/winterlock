// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IFlatVerifier} from "./Profiles.sol";

/// Experimental. Adapter for Ethereum's standalone leanSPHINCS verifier, 20-byte parameter set
/// ("leanSPHINCS:160-v1"): the Geas runtime vendored unchanged in contracts/vendor/lean-sphincs. Upstream is
/// under audit and may change. This adapter and that verifier are tested, not proved.
///
/// Key material is keccak256(pk), pk = PK.seed || PK.root, 20 bytes each. The proof is pk || signature,
/// exactly 40 + 6772 bytes. The verifier takes a 40-byte message: here the 32-byte digest followed by eight
/// zero bytes. A member admits this profile with `configure`. FlatOwner does not build it in.
contract LeanSphincs160Profile is IFlatVerifier {
    function verify(
        address verifier,
        bytes32 parameters,
        bytes32 key,
        bytes32 digest,
        uint64 index,
        uint8 height,
        bytes calldata proof
    ) external view returns (bool) {
        // Terminal assembly. Memory 0..7107 is scratch, including Solidity's free pointer.
        // Keep the ABI decoder, then build verify(bytes pk, bytes message, bytes sig) in the one form the
        // verifier takes: offsets 0x60, 0xc0 and 0x120, lengths 40, 40 and 6772, zero padding, 7108 bytes.
        assembly {
            function reject() {
                mstore(0, 0)
                return(0, 32)
            }
            if or(parameters, or(index, height)) { reject() }
            if iszero(eq(proof.length, 6812)) { reject() }
            mstore(0, shl(224, 0xde8f50a1))
            mstore(0x04, 0x60)
            mstore(0x24, 0xc0)
            mstore(0x44, 0x120)
            mstore(0x64, 40)
            // Zero the word that ends the public key's slot first: its 24 final bytes are padding.
            mstore(0xa4, 0)
            calldatacopy(0x84, proof.offset, 40)
            if iszero(eq(keccak256(0x84, 40), key)) { reject() }
            mstore(0xc4, 40)
            mstore(0xe4, digest)
            // The message's eight zero bytes and its 24 bytes of padding.
            mstore(0x104, 0)
            mstore(0x124, 6772)
            // Zero the last word first: its 12 final bytes pad the signature to 6784.
            mstore(0x1ba4, 0)
            calldatacopy(0x144, add(proof.offset, 40), 6772)
            // The verifier reverts on calldata of any other form and returns the word 0 for a wrong signature.
            // Yul evaluates arguments right to left: call first, then read the size.
            let ok := staticcall(gas(), verifier, 0, 7108, 0, 32)
            if iszero(ok) { reject() }
            if iszero(eq(returndatasize(), 32)) { reject() }
            mstore(0, eq(mload(0), 1))
            return(0, 32)
        }
    }
}
