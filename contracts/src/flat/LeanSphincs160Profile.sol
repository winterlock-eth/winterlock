// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IFlatVerifier} from "./Profiles.sol";

/// Experimental. Adapter for Ethereum's leanSPHINCS reference verifier, 20-byte parameter set
/// ("leanSPHINCS:160-v1"), vendored unchanged in contracts/vendor/lean-sphincs. Upstream is under audit
/// and may change. This adapter and that verifier are tested, not proved.
///
/// Key material is keccak256(pk), pk = PK.seed || PK.root, 20 bytes each. The proof is pk || signature,
/// exactly 40 + 6772 bytes. The verifier takes a 40-byte message: here the 32-byte digest followed by
/// eight zero bytes. A member admits this profile with `configure`. FlatOwner does not build it in.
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
        // Terminal assembly. Memory 0..6979 is scratch, including Solidity's free pointer.
        // Keep the ABI decoder, then build verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig).
        assembly {
            function reject() {
                mstore(0, 0)
                return(0, 32)
            }
            if or(parameters, or(index, height)) { reject() }
            if iszero(eq(proof.length, 6812)) { reject() }
            calldatacopy(0, proof.offset, 40)
            if iszero(eq(keccak256(0, 40), key)) { reject() }
            // The verifier refuses a key half with any of its 12 low bytes set: keep the 20 high bytes.
            let half := not(shr(160, not(0)))
            mstore(0, shl(224, 0xf2fd7e98))
            mstore(4, and(calldataload(proof.offset), half))
            mstore(36, and(calldataload(add(proof.offset, 20)), half))
            mstore(68, digest)
            mstore(100, 0)
            mstore(132, 160)
            mstore(164, 6772)
            // Zero the last word first: its 12 final bytes pad the signature to 6784.
            mstore(6948, 0)
            calldatacopy(196, add(proof.offset, 40), 6772)
            if iszero(staticcall(gas(), verifier, 0, 6980, 0, 32)) { reject() }
            if iszero(eq(returndatasize(), 32)) { reject() }
            mstore(0, eq(mload(0), 1))
            return(0, 32)
        }
    }
}
