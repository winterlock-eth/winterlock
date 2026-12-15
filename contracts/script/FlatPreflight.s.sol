// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {ProductionChecks} from "./Production.s.sol";
import {Create2Deployment as Create2} from "./Create2Deployment.sol";
import {AdminOwnerDeployment as Verifiers} from "./DeployAdminOwner.s.sol";
import {FlatOwnerDeployment as Deployment} from "./DeployFlatOwner.s.sol";
import {Profile, Profiles} from "../src/flat/Profiles.sol";

/// Read-only rehearsal for the entire local candidate. No release approval,
/// account creation or broadcast entry point. Production still uses AdminOwner.
contract FlatPreflight is ProductionChecks {
    using Profiles for Profile;

    /// Missing shared deployments are allowed, conflicting deployments are not.
    function preflight(uint256 expected) external view {
        _inspect(expected, false);
    }

    /// Requires every shared runtime. The example member is a prediction only.
    function verifyShared(uint256 expected) external view {
        _inspect(expected, true);
    }

    function _inspect(uint256 expected, bool required) private view {
        _chain(expected);
        // Both manifests must agree with the same two proved verifier builds.
        _checkShared(_release(), required);
        _candidate(VM.readFile("flat-owner.json"), required);
    }

    function _pin(string memory json, string memory path, bytes32 value) private pure {
        require(VM.parseJsonBytes32(json, path) == value, path);
    }

    function _contract(
        string memory json,
        string memory name,
        address expected,
        bytes32 salt,
        bytes32 runtime,
        bool required
    ) private view {
        _pin(json, string.concat(".contracts.", name, ".salt"), salt);
        _checkBuild(json, name, expected, runtime, required);
        // An empty runtime alone does not mean CREATE2 can create the account.
        if (expected.code.length == 0) require(VM.getNonce(expected) == 0, string.concat(name, " occupied"));
    }

    function _profile(string memory json, string memory path, Profile memory p) private pure {
        require(
            VM.parseJsonBytes32(json, string.concat(path, ".id")) == p.id()
                && VM.parseJsonAddress(json, string.concat(path, ".adapter")) == p.adapter
                && VM.parseJsonBytes32(json, string.concat(path, ".runtime")) == p.runtime
                && VM.parseJsonAddress(json, string.concat(path, ".dependency")) == p.dependency
                && VM.parseJsonBytes32(json, string.concat(path, ".dependencyRuntime")) == p.dependencyRuntime
                && VM.parseJsonBytes32(json, string.concat(path, ".parameters")) == p.parameters
                && VM.parseJsonBool(json, string.concat(path, ".oneTime")) == p.oneTime,
            string.concat(path, " descriptor")
        );
    }

    function _blocked(string memory json) private pure {
        require(keccak256(bytes(VM.parseJsonString(json, ".status"))) == keccak256("local-only"), "candidate status");
        uint256[3] memory ids = [uint256(1), 10, 42161];
        for (uint256 i; i < ids.length; ++i) {
            string memory path = string.concat(".chains.", VM.toString(ids[i]));
            require(
                !VM.parseJsonBool(json, string.concat(path, ".deploy"))
                    && !VM.parseJsonBool(json, string.concat(path, ".verified")),
                "unexpected candidate approval"
            );
        }
    }

    function _candidate(string memory json, bool required) internal view {
        _blocked(json);
        require(VM.parseJsonAddress(json, ".deployer") == Create2.DEPLOYER, "deployer");
        _pin(json, ".deployerRuntimeKeccak256", keccak256(Create2.DEPLOYER_CODE));
        _pin(json, ".implementationMaterial", Deployment.PLACEHOLDER);
        Profile memory first = Deployment.initialProfile();
        Profile memory original = Deployment.originalProfile();
        Profile memory tree = Deployment.treeProfile();
        _profile(json, ".profiles.leanSphincsF", first);
        _profile(json, ".profiles.leanSphincsOriginal", original);
        _profile(json, ".profiles.d6", tree);
        _contract(json, "LeanSphincsProfile", first.adapter, Deployment.LEAN_SALT, first.runtime, required);
        _contract(
            json, "LeanSphincsOriginalProfile", original.adapter, Deployment.ORIGINAL_SALT, original.runtime, required
        );
        _contract(json, "D6Profile", tree.adapter, Deployment.D6_SALT, tree.runtime, required);
        _contract(
            json,
            "LeanSphincsFVerifier",
            first.dependency,
            Verifiers.KEY_VERIFIER_F_SALT,
            first.dependencyRuntime,
            required
        );
        _contract(
            json,
            "LeanSphincsAsm",
            original.dependency,
            Deployment.ORIGINAL_VERIFIER_SALT,
            original.dependencyRuntime,
            required
        );
        _contract(json, "WotsVerifierD6", tree.dependency, Verifiers.WOTS_D6_SALT, tree.dependencyRuntime, required);
        _contract(
            json, "FlatSafeOwner", Deployment.predictCode(), Deployment.CODE_SALT, Deployment.runtimeHash(), required
        );
        _member(json);
    }

    function _member(string memory json) private view {
        _pin(json, ".member.salt", Deployment.SALT);
        _pin(json, ".member.runtimeKeccak256", keccak256(Deployment.memberRuntime()));
        require(
            keccak256(VM.parseJsonBytes(json, ".member.initCodePrefix")) == keccak256(Deployment.initCodePrefix()),
            "member prefix"
        );
        bytes32 example = VM.parseJsonBytes32(json, ".member.example.material");
        require(
            VM.parseJsonAddress(json, ".member.example.address") == Deployment.predict(example), "member prediction"
        );
    }
}
