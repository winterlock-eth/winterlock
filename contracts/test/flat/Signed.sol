// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatOwner} from "../../src/flat/FlatOwner.sol";

// Tests that are not about deadlines sign management statements that never expire.
uint64 constant DEADLINE = type(uint64).max;

function signed(bytes memory proof) pure returns (FlatOwner.Signed memory) {
    return FlatOwner.Signed(DEADLINE, proof);
}
