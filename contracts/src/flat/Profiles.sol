// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IStatelessVerifier} from "../interfaces/IStatelessVerifier.sol";
import {IWotsVerifier} from "../interfaces/IWotsVerifier.sol";

/// Research interface. The profile fixes the meaning of key, proof and parameters.
/// An adapter with an external verifier must use the pinned dependency.
interface IFlatVerifier {
    function verify(
        address dependency,
        bytes32 parameters,
        bytes32 key,
        bytes32 digest,
        uint64 index,
        uint8 height,
        bytes calldata proof
    ) external view returns (bool);
}

struct Profile {
    address adapter;
    bytes32 runtime;
    address dependency;
    bytes32 dependencyRuntime;
    bytes32 parameters;
    bool oneTime;
}

library Profiles {
    /// The leanSPHINCS-f profile at its deterministic addresses (contracts/flat-owner.json).
    /// Owners serve it from code, so a member never stores it. FlatBuiltin.t.sol checks
    /// every word against the build and LEAN_SPHINCS_F against id().
    bytes32 internal constant LEAN_SPHINCS_F = 0x42db16e8a5ead64e15f7b2101cef65931abc4c8a63e39b9cfd393a7e00c792c1;

    function leanSphincsF() internal pure returns (Profile memory) {
        return Profile(
            0x3C00d05906454bC75bf8bfB6FEA6cfc77321EBd7,
            0x13a90ba229534ee8f85e493bddb1b2eb9b9e71021afa92308689ee7951920731,
            0x065259C4799A415065184B1e4d622517859A2adf,
            0x60a94c675161265d45f3343d1dc0f9eae885633695bbbb2d7c27efc2a26a8579,
            0,
            false
        );
    }

    function id(Profile memory p) internal pure returns (bytes32) {
        return keccak256(abi.encode(keccak256("Winterlock.profile.v1"), p));
    }

    function present(Profile memory p) internal view returns (bool) {
        return p.adapter.code.length != 0 && p.adapter.codehash == p.runtime
            && (p.dependency == address(0)
                    ? p.dependencyRuntime == 0
                    : p.dependency.code.length != 0 && p.dependency.codehash == p.dependencyRuntime);
    }

    /// The caller checks admission. Bound both verifier gas and return-data copying.
    function check(Profile memory p, bytes32 key, bytes32 digest, uint64 index, uint8 height, bytes calldata proof)
        internal
        view
        returns (bool valid)
    {
        if (proof.length > 32768 || !present(p)) return false;
        address adapter = p.adapter;
        bytes memory data =
            abi.encodeCall(IFlatVerifier.verify, (p.dependency, p.parameters, key, digest, index, height, proof));
        assembly ("memory-safe") {
            let ok := staticcall(3000000, adapter, add(data, 32), mload(data), 0, 32)
            valid := and(ok, and(eq(returndatasize(), 32), eq(mload(0), 1)))
        }
    }
}

/// LeanSphincsFVerifier takes a 32-byte root || P, a digest and exactly 4660 bytes.
contract LeanSphincsProfile is IFlatVerifier {
    function verify(
        address verifier,
        bytes32 parameters,
        bytes32 key,
        bytes32 digest,
        uint64 index,
        uint8 height,
        bytes calldata proof
    ) external view returns (bool) {
        // Terminal assembly. Memory 0..4723 is scratch, including Solidity's free pointer.
        // Keep the ABI decoder, then pass key || digest || proof directly to the verifier.
        assembly {
            function reject() {
                mstore(0, 0)
                return(0, 32)
            }
            if or(parameters, or(index, height)) { reject() }
            if iszero(eq(proof.length, 4660)) { reject() }
            mstore(0, key)
            mstore(32, digest)
            calldatacopy(64, proof.offset, 4660)
            if iszero(staticcall(gas(), verifier, 0, 4724, 0, 32)) { reject() }
            if iszero(eq(returndatasize(), 32)) { reject() }
            mstore(0, eq(mload(0), 1))
            return(0, 32)
        }
    }
}

/// The public seed is part of the key commitment. Generate it separately per
/// instance on the device. Proof = padded root || ABI uint128 seed || D6 proof.
contract D6Profile is IFlatVerifier {
    function keyOf(bytes32 root, uint128 seed) public pure returns (bytes32) {
        return keccak256(abi.encode(keccak256("Winterlock.D6.key.v1"), root, seed));
    }

    function verify(
        address verifier,
        bytes32 parameters,
        bytes32 key,
        bytes32 digest,
        uint64 index,
        uint8 height,
        bytes calldata proof
    ) external view returns (bool) {
        if (
            parameters != 0 || height == 0 || height > 64 || uint256(index) >> height != 0
                || proof.length != 64 + 1176 + 24 * uint256(height)
        ) return false;
        (bytes32 root, uint128 seed) = abi.decode(proof[:64], (bytes32, uint128));
        if (root == 0 || root != bytes32(bytes24(root)) || keyOf(root, seed) != key) return false;
        return IWotsVerifier(verifier).computeRoot(0x1af00000418, seed, index, digest, proof[64:]) == root;
    }
}

/// Original leanSphincs variant, using the vendored IStatelessVerifier ABI.
contract LeanSphincsOriginalProfile is IFlatVerifier {
    function verify(
        address verifier,
        bytes32 parameters,
        bytes32 key,
        bytes32 digest,
        uint64 index,
        uint8 height,
        bytes calldata proof
    ) external pure returns (bool) {
        if (parameters != 0 || index != 0 || height != 0 || proof.length != 5684) return false;
        return IStatelessVerifier(verifier).verify(key << 128, bytes32(bytes16(key)), digest, proof);
    }
}
