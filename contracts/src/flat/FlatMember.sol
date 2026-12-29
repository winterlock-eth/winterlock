// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatOwner} from "./FlatOwner.sol";
import {Profiles} from "./Profiles.sol";

// keccak256 of FlatSafeOwner's runtime, so a member's creation code need not
// carry that runtime. FlatBuiltin.t.sol checks it against the build.
bytes32 constant FLAT_SAFE_OWNER_RUNTIME = 0xe8f027d2f7d9887b2b6a6a4872011507244d2025298d1a41838333d67ea73878;

/// The deployment form. The constructor stores the creation time and a count of one row, emits the
/// bootstrap evidence at the member's address and returns an ERC-1167 proxy
/// followed by the genesis key, which the implementation reads from this code.
/// No initializer or upgrade function. Interact with the result via FlatSafeOwner.
contract FlatMember is FlatOwner {
    constructor(address implementation, bytes32 material) {
        if (implementation.codehash != FLAT_SAFE_OWNER_RUNTIME) revert InvalidKey();
        _announce(Profiles.leanSphincsF(), material);
        bytes memory runtime =
            abi.encodePacked(hex"363d3d373d3d3d363d73", implementation, hex"5af43d82803e903d91602b57fd5bf3", material);
        assembly ("memory-safe") {
            return(add(runtime, 32), mload(runtime))
        }
    }

    /// Only the constructor runs here. The proxy's reads use the implementation's.
    function _genesisMaterial() internal pure override returns (bytes32) {
        return 0;
    }
}
