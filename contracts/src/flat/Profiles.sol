// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IStatelessVerifier} from "../interfaces/IStatelessVerifier.sol";
import {IWotsVerifier} from "../interfaces/IWotsVerifier.sol";
import {ILeanSphincs} from "../interfaces/ILeanSphincs.sol";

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
    /// The four profiles the project ships, at their deterministic addresses
    /// (contracts/flat-owner.json). Owners serve them from code, so a member never
    /// stores their descriptors, and a row of one keeps a one-byte code in place of
    /// the 32-byte ID. FlatBuiltin.t.sol checks every word against the build and
    /// each ID against id(). Admission and retirement apply to them as to any profile.
    bytes32 internal constant LEAN_SPHINCS_F = 0x42db16e8a5ead64e15f7b2101cef65931abc4c8a63e39b9cfd393a7e00c792c1;
    bytes32 internal constant LEAN_SPHINCS_ORIGINAL =
        0xb2b1d08210a49d310e066a30f2bd10a0cd2dda24a4a2664bf8b0b0bc6eb6106f;
    bytes32 internal constant D6 = 0xc777b4d3beb8e9a52b221b8b71e5926afbd69156442f9b5b25afdaae282d03e5;
    /// Ethereum's leanSPHINCS, 20-byte parameter set ("leanSPHINCS:160-v1"). Experimental: upstream is
    /// under audit and may change. Every member admits it from its creation (FlatOwner).
    bytes32 internal constant LEAN_SPHINCS_160 = 0x74243644039c4ae8ac0830a06dc0536f66f8ea3da79889af76133e445ec30eba;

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

    function leanSphincsOriginal() internal pure returns (Profile memory) {
        return Profile(
            0xd604Cde5cEBc04013e14aD5049ae4B55137Ca14a,
            0x81d551abb16f3c638013d5ff2a83d1c924897cc84db20cd40a27feadbcdd7c75,
            0x94171e94b542C453012263770De59c395dF99B3c,
            0xd5d316add944c64a1fcacc5534229722cac85be76556b94e65378389d7400b9c,
            0,
            false
        );
    }

    function d6() internal pure returns (Profile memory) {
        return Profile(
            0x4EdBaE0EE33a2Aab814937d8715C73830B1D1fDD,
            0xa9d7dfa4944ae7b10a1334195603b52f882787190e565db7138b4cb883985eb0,
            0xE26788f72565bFf28a5Cc7a34a82585203E8e6d2,
            0xf3cdc181f1eec8eec7a5ae70f95d5a7ffa5cc950fa1b4958ebdc3d665f3a06c1,
            0,
            true
        );
    }

    function leanSphincs160() internal pure returns (Profile memory) {
        return Profile(
            0x323E94759a3bf4ae981d370Fab63D6C50631B116,
            0x5f38a21cf53f059716b1062ae3fbc018ee860399deeb6a78e76ca0fc7aa059fe,
            0x65af858d458f0ddD3191473930570205fA8c065F,
            0x7f4f01064748f915da5d2761162d0899c90e50e4071630be24cde7e2200375ba,
            0,
            false
        );
    }

    /// 1, 2, 3 or 4 for a built-in profile, 0 for any other ID.
    function builtin(bytes32 profile) internal pure returns (uint8) {
        if (profile == LEAN_SPHINCS_F) return 1;
        if (profile == LEAN_SPHINCS_ORIGINAL) return 2;
        if (profile == D6) return 3;
        if (profile == LEAN_SPHINCS_160) return 4;
        return 0;
    }

    function builtinId(uint8 code) internal pure returns (bytes32) {
        return code == 1 ? LEAN_SPHINCS_F : code == 2 ? LEAN_SPHINCS_ORIGINAL : code == 3 ? D6 : LEAN_SPHINCS_160;
    }

    function builtinProfile(uint8 code) internal pure returns (Profile memory) {
        return code == 1 ? leanSphincsF() : code == 2 ? leanSphincsOriginal() : code == 3 ? d6() : leanSphincs160();
    }

    /// The key a D6 tree commits to, as D6Profile.keyOf computes it.
    function d6Key(bytes32 root, uint128 seed) internal pure returns (bytes32) {
        return keccak256(abi.encode(keccak256("Winterlock.D6.key.v1"), root, seed));
    }

    /// A built-in profile's check, done in place: the same tests as its adapter
    /// below, then one call straight to the pinned verifier. The adapter is neither
    /// called nor needed. FlatBuiltinCheck.t.sol compares the two.
    function checkBuiltin(uint8 code, bytes32 key, bytes32 digest, uint64 index, uint8 height, bytes calldata proof)
        internal
        view
        returns (bool)
    {
        Profile memory p = builtinProfile(code);
        if (p.dependency.codehash != p.dependencyRuntime) return false;
        if (code == 1) {
            if (index != 0 || height != 0 || proof.length != 4660) return false;
            return _ask(p.dependency, bytes.concat(key, digest, proof), bytes32(uint256(1)), true);
        }
        if (code == 2) {
            if (index != 0 || height != 0 || proof.length != 5684) return false;
            bytes memory request =
                abi.encodeCall(IStatelessVerifier.verify, (key << 128, bytes32(bytes16(key)), digest, proof));
            return _ask(p.dependency, request, bytes32(uint256(1)), false);
        }
        if (code == 4) {
            // The proof is the 40-byte public key, then the signature. The message is digest || 8 zero bytes.
            if (index != 0 || height != 0 || proof.length != 6812 || keccak256(proof[:40]) != key) return false;
            bytes memory call =
                abi.encodeCall(ILeanSphincs.verify, (proof[:40], bytes.concat(digest, bytes8(0)), proof[40:]));
            return _ask(p.dependency, call, bytes32(uint256(1)), true);
        }
        if (height == 0 || height > 64 || uint256(index) >> height != 0 || proof.length != 1240 + 24 * uint256(height))
        {
            return false;
        }
        bytes32 root = bytes32(proof[:32]);
        uint256 seed = uint256(bytes32(proof[32:64]));
        if (seed >> 128 != 0 || root == 0 || root != bytes32(bytes24(root)) || d6Key(root, uint128(seed)) != key) {
            return false;
        }
        bytes memory data =
            abi.encodeCall(IWotsVerifier.computeRoot, (0x1af00000418, uint128(seed), index, digest, proof[64:]));
        return _ask(p.dependency, data, root, false);
    }

    /// One call with at most 3 million gas, copying at most one word back. The
    /// two leanSPHINCS adapters written in assembly accept exactly one word;
    /// Solidity's decoder, used by the other two, accepts more.
    function _ask(address verifier, bytes memory data, bytes32 expected, bool exact) private view returns (bool valid) {
        assembly ("memory-safe") {
            let ok := staticcall(3000000, verifier, add(data, 32), mload(data), 0, 32)
            let size := returndatasize()
            valid := and(and(ok, eq(mload(0), expected)), or(eq(size, 32), and(iszero(exact), gt(size, 32))))
        }
    }

    function id(Profile memory p) internal pure returns (bytes32) {
        return keccak256(abi.encode(keccak256("Winterlock.profile.v1"), p));
    }

    function present(Profile memory p) internal view returns (bool) {
        return _plain(p.adapter) && p.adapter.codehash == p.runtime
            && (p.dependency == address(0)
                    ? p.dependencyRuntime == 0
                    : _plain(p.dependency) && p.dependency.codehash == p.dependencyRuntime);
    }

    /// Code that exists and is not an EIP-7702 delegation (0xef0100 || target).
    /// A delegated account runs its target's code with its own storage, and
    /// either can change while the pinned hash of the delegation stays the same.
    /// No contract's code can begin with 0xef (EIP-3541).
    function _plain(address account) private view returns (bool plain) {
        assembly ("memory-safe") {
            if extcodesize(account) {
                extcodecopy(account, 0, 0, 1)
                plain := iszero(eq(byte(0, mload(0)), 0xef))
            }
        }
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
