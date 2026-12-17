// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {Create2Deployment as Create2} from "../../script/Create2Deployment.sol";
import {FlatOwnerDeployment as Deployment} from "../../script/DeployFlatOwner.s.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {FlatMember} from "../../src/flat/FlatMember.sol";
import {Profiles} from "../../src/flat/Profiles.sol";

/// Members of the shared implementation, with the three built-in profiles at their
/// manifest addresses. Every member's genesis manager holds a leanSPHINCS-f key.
/// Tests that are not about cryptography sign for such keys with a stand-in.
abstract contract MemberFixture is Test {
    address implementation;

    function deployShared() internal {
        vm.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
        implementation = Deployment.deployShared();
    }

    function newMember(bytes32 material) internal returns (FlatSafeOwner) {
        return FlatSafeOwner(address(new FlatMember(implementation, material)));
    }

    /// The 45-byte ERC-1167 proxy that begins the code of every member of `target`.
    function proxyOf(address target) internal pure returns (bytes memory) {
        return abi.encodePacked(hex"363d3d373d3d3d363d73", target, hex"5af43d82803e903d91602b57fd5bf3");
    }

    /// The real leanSPHINCS-f adapter passes key || digest || proof to the verifier.
    /// The verifier answers 1 for exactly these bytes. Every other input still reaches
    /// the real verifier, so a stand-in for one statement proves nothing else.
    function standIn(bytes32 key, bytes32 digest) internal returns (bytes memory proof) {
        proof = new bytes(4660);
        bytes32 tag = keccak256(abi.encode("Winterlock.test.stand-in", key, digest));
        assembly ("memory-safe") {
            mstore(add(proof, 32), tag)
        }
        vm.mockCall(Profiles.leanSphincsF().dependency, bytes.concat(key, digest, proof), abi.encode(uint256(1)));
    }
}
