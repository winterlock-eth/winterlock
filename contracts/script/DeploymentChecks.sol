// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Vm} from "forge-std/Vm.sol";
import {Create2Deployment} from "./Create2Deployment.sol";
import {VerifierDeployment as Verifiers} from "./VerifierDeployment.sol";
import {FlatOwnerDeployment} from "./DeployFlatOwner.s.sol";

/// Read-only checks for CREATE2 deployments and the two proved verifier runtimes.
abstract contract DeploymentChecks {
    Vm internal constant VM = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// The three production targets and the staging testnets.
    function _chain(uint256 expected) internal view {
        require(
            expected == 1 || expected == 8453 || expected == 42161 || FlatOwnerDeployment.testnet(expected),
            "unknown chain"
        );
        require(block.chainid == expected, "wrong chain");
    }

    /// Preflight permits a missing deployment, but never a different one.
    function _checkBuild(string memory release, string memory name, address predicted, bytes32 built, bool required)
        internal
        view
    {
        string memory path = string.concat(".contracts.", name);
        require(
            VM.parseJsonAddress(release, string.concat(path, ".address")) == predicted,
            string.concat(name, " CREATE2 address")
        );
        require(
            VM.parseJsonBytes32(release, string.concat(path, ".runtimeKeccak256")) == built,
            string.concat(name, " build")
        );
        if (required || predicted.code.length != 0) {
            require(predicted.codehash == built, string.concat(name, " deployed code"));
        } else {
            // CREATE2 also fails on an empty account with a nonzero nonce.
            require(VM.getNonce(predicted) == 0, string.concat(name, " occupied"));
        }
    }

    function _check(
        string memory release,
        string memory name,
        address predicted,
        bytes32 built,
        string memory proof,
        bool required
    ) internal view {
        _checkBuild(release, name, predicted, built, required);
        bytes memory proved = VM.parseBytes(string.concat("0x", VM.trim(VM.readFile(proof))));
        require(keccak256(proved) == built, string.concat(name, " proof bytes"));
    }

    function _checkVerifiers(string memory release, bool required) internal view {
        Create2Deployment.checkProxy();
        _check(
            release,
            "WotsVerifierD6",
            Verifiers.predictWotsVerifierD6(),
            Verifiers.wotsVerifierD6RuntimeHash(),
            "../formal/wots/test/WotsVerifierD6.runtime.hex",
            required
        );
        _check(
            release,
            "LeanSphincsFVerifier",
            Verifiers.predictKeyVerifierF(),
            Verifiers.keyVerifierFRuntimeHash(),
            "../formal/lsf/LeanSphincsFVerifier.runtime.hex",
            required
        );
    }
}
