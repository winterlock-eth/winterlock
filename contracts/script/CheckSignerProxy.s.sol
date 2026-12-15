// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {VerifierDeployment as Verifiers} from "./VerifierDeployment.sol";
import {AdminOwnerDeployment} from "./DeployAdminOwner.s.sol";

/// Evaluated locally by check-proofs.py. Distinct bytes and a leading zero exercise both field order and width.
contract CheckSignerProxy {
    function run() external pure returns (bytes memory creation) {
        return AdminOwnerDeployment.initCode(
            AdminOwnerDeployment.predictCode(),
            Verifiers.predictKeyVerifierF(),
            0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f
        );
    }
}
