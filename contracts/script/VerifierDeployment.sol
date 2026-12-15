// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Create2Deployment} from "./Create2Deployment.sol";
import {WotsVerifierD6} from "../src/WotsVerifierD6.sol";
import {LeanSphincsFVerifier} from "../src/LeanSphincsFVerifier.sol";

/// CREATE2 inputs for the two verifiers checked against the Lean runtime images.
/// Preserve the original salts and compiler settings across owner implementations.
library VerifierDeployment {
    bytes32 internal constant WOTS_D6_SALT = keccak256("Winterlock.wots-verifier-d6.v3");
    bytes32 internal constant KEY_VERIFIER_F_SALT = keccak256("Winterlock.leansphincs-f-verifier.v1");

    function predictWotsVerifierD6() internal pure returns (address) {
        return Create2Deployment._create2(WOTS_D6_SALT, type(WotsVerifierD6).creationCode);
    }

    function wotsVerifierD6RuntimeHash() internal pure returns (bytes32) {
        return keccak256(type(WotsVerifierD6).runtimeCode);
    }

    function deployWotsVerifierD6() internal returns (address) {
        return Create2Deployment._deploy(WOTS_D6_SALT, type(WotsVerifierD6).creationCode);
    }

    function predictKeyVerifierF() internal pure returns (address) {
        return Create2Deployment._create2(KEY_VERIFIER_F_SALT, type(LeanSphincsFVerifier).creationCode);
    }

    function keyVerifierFRuntimeHash() internal pure returns (bytes32) {
        return keccak256(type(LeanSphincsFVerifier).runtimeCode);
    }

    function deployKeyVerifierF() internal returns (address) {
        return Create2Deployment._deploy(KEY_VERIFIER_F_SALT, type(LeanSphincsFVerifier).creationCode);
    }
}
