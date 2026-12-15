// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatOwner} from "./FlatOwner.sol";
import {Profile} from "./Profiles.sol";

// keccak256 of FlatSafeOwner's runtime, so a member's creation code need not
// carry that runtime. FlatBuiltin.t.sol checks it against the build.
bytes32 constant FLAT_SAFE_OWNER_RUNTIME = 0xbb4e87e67faee8c838ee674ed702f3a8f84ff23e855f551e0779789f72f48343;

/// Optional deployment form. The same constructor sets up the member's own
/// storage and emits bootstrap evidence at its address. No initializer or
/// upgrade function. Interact with the resulting address via FlatSafeOwner.
contract FlatMember is FlatOwner {
    constructor(address implementation, Profile memory first, bytes32 material) FlatOwner(first, material) {
        if (implementation.codehash != FLAT_SAFE_OWNER_RUNTIME) revert InvalidKey();
        bytes memory proxy =
            abi.encodePacked(hex"363d3d373d3d3d363d73", implementation, hex"5af43d82803e903d91602b57fd5bf3");
        assembly ("memory-safe") {
            return(add(proxy, 32), mload(proxy))
        }
    }
}
