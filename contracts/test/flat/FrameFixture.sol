// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {IFlatVerifier} from "../../src/flat/Profiles.sol";

/// Local stand-in for an EIP-8141 proof followed by an ordinary Safe call.
/// The real protocol supplies the claim set. Only verify() belongs in a
/// future adapter, with the tuple lookup replaced by the finalized opcode.
contract FrameFixture is IFlatVerifier {
    address private immutable verifier;
    bytes32 private transient claim;

    constructor(address reviewedLeanSphincsF) {
        verifier = reviewedLeanSphincsF;
    }

    function proveAndCall(bytes32 key, bytes32 digest, bytes calldata signature, address safe, bytes calldata execution)
        external
        returns (bool)
    {
        require(claim == 0 && key != 0 && digest != 0 && verifier.code.length != 0);
        // This raw verifier reverts on invalid inputs. A proof frame uses
        // success alone, so a verifier returning false would be unsuitable.
        (bool valid,) = verifier.staticcall(abi.encodePacked(key, digest, signature));
        require(valid);
        claim = keccak256(abi.encode(verifier, key, digest));
        (bool ok, bytes memory result) = safe.call(execution);
        claim = 0;
        return ok && abi.decode(result, (bool));
    }

    function verify(
        address dependency,
        bytes32 parameters,
        bytes32 key,
        bytes32 digest,
        uint64 index,
        uint8 height,
        bytes calldata proof
    ) external view returns (bool) {
        if (dependency != verifier || parameters != 0 || height != 0 || index != 0) return false;
        // Ordinary signatures still work, including management and possession.
        if (proof.length == 4660) {
            (bool ok, bytes memory result) = dependency.staticcall(abi.encodePacked(key, digest, proof));
            return ok && result.length == 32 && abi.decode(result, (uint256)) == 1;
        }
        // The current verifier ABI carries no purpose. Reconstruct the
        // transaction-only statement before consulting the stand-in claim.
        return isTransaction(digest, proof) && claim != 0 && claim == keccak256(abi.encode(dependency, key, digest));
    }

    function isTransaction(bytes32 digest, bytes calldata proof) private view returns (bool) {
        if (proof.length != 192) return false;
        (bytes32 plan, uint128 row, bytes32 stamp, address account, bytes32 safeHash, uint256 nonce) =
            abi.decode(proof, (bytes32, uint128, bytes32, address, bytes32, uint256));
        bytes32 domain = keccak256(abi.encode(keccak256("Winterlock.flat.v1"), block.chainid, msg.sender, plan));
        bytes32 body = keccak256(abi.encode(FlatOwner.Vote(row, account, safeHash, false, nonce, 0)));
        return digest == keccak256(abi.encode(domain, FlatOwner.Op.Approve, row, stamp, body));
    }
}
