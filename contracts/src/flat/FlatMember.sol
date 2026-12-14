// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatOwner} from "./FlatOwner.sol";
import {FlatSafeOwner} from "./FlatSafeOwner.sol";
import {Profile} from "./Profiles.sol";

/// Optional deployment form. The same constructor sets up the member's own
/// storage and emits bootstrap evidence at its address. No initializer or
/// upgrade function. Interact with the resulting address via FlatSafeOwner.
contract FlatMember is FlatOwner {
    constructor(address implementation, Profile memory first, bytes32 material) FlatOwner(first, material) {
        if (implementation.codehash != keccak256(type(FlatSafeOwner).runtimeCode)) revert InvalidKey();
        bytes memory proxy =
            abi.encodePacked(hex"363d3d373d3d3d363d73", implementation, hex"5af43d82803e903d91602b57fd5bf3");
        assembly ("memory-safe") {
            return(add(proxy, 32), mload(proxy))
        }
    }
}
