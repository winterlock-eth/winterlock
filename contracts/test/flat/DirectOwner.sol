// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {Profile, Profiles} from "../../src/flat/Profiles.sol";

/// Test-only owner with a genesis of its own, for any profile including the
/// symbolic test oracle. Members read their genesis key from their code instead.
/// The two words below follow FlatOwner's storage and change nothing it reads.
contract DirectOwner is FlatSafeOwner {
    using Profiles for Profile;

    bytes32 private genesisProfile;
    bytes32 private genesisMaterial;

    constructor(Profile memory first, bytes32 material) {
        genesisProfile = first.id();
        genesisMaterial = material;
        _announce(first, material);
    }

    function _genesisMaterial() internal view override returns (bytes32) {
        return genesisMaterial;
    }

    function _genesisProfile() internal view override returns (bytes32) {
        return genesisProfile;
    }
}
