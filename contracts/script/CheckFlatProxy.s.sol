// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatOwnerDeployment as Deployment} from "./DeployFlatOwner.s.sol";
import {Create2Deployment as Create2} from "./Create2Deployment.sol";
import {FlatSafeOwner} from "../src/flat/FlatSafeOwner.sol";
import {Profile, Profiles} from "../src/flat/Profiles.sol";

interface ProxyCheckVm {
    function etch(address account, bytes calldata code) external;
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonAddress(string calldata json, string calldata key) external pure returns (address);
    function parseJsonBytes32(string calldata json, string calldata key) external pure returns (bytes32);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
}

/// Local evaluation only. Exercise the real constructor because its assembly
/// returns different bytes from the compiler's generic deployedBytecode field.
contract CheckFlatProxy {
    ProxyCheckVm private constant VM = ProxyCheckVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function run()
        external
        returns (
            bytes memory runtime,
            address implementation,
            bytes32 implementationHash,
            uint256 implementationSize,
            address example,
            bytes32 memberHash,
            bytes memory implementationRuntime,
            bytes memory adapterRuntime,
            bytes memory verifierRuntime,
            bytes memory d6Runtime,
            bytes memory wotsRuntime
        )
    {
        string memory manifest = VM.readFile("flat-owner.json");
        require(VM.parseJsonAddress(manifest, ".deployer") == Create2.DEPLOYER, "wrong deployer");
        require(
            VM.parseJsonBytes32(manifest, ".deployerRuntimeKeccak256") == keccak256(Create2.DEPLOYER_CODE),
            "wrong deployer image"
        );
        require(VM.parseJsonBytes32(manifest, ".member.salt") == Deployment.SALT, "wrong member salt");
        require(
            VM.parseJsonBytes32(manifest, ".contracts.FlatSafeOwner.salt") == Deployment.CODE_SALT,
            "wrong implementation salt"
        );
        require(
            VM.parseJsonBytes32(manifest, ".implementationMaterial") == Deployment.PLACEHOLDER,
            "wrong implementation initializer"
        );
        bytes32 key = VM.parseJsonBytes32(manifest, ".member.example.material");
        require(
            keccak256(VM.parseJsonBytes(manifest, ".member.initCodePrefix")) == keccak256(Deployment.initCodePrefix()),
            "member prefix drift"
        );
        VM.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
        implementation = Deployment.deployShared();
        implementationHash = implementation.codehash;
        implementationSize = implementation.code.length;
        implementationRuntime = implementation.code;
        FlatSafeOwner member = Deployment.deploy(key);
        require(member.rowAt(0).key.material == key && member.era() == 1, "wrong initial state");
        example = address(member);
        runtime = example.code;
        memberHash = example.codehash;
        (adapterRuntime, verifierRuntime) = checkedProfile(manifest);
        (d6Runtime, wotsRuntime) = checkedTree(manifest);
    }

    function checkedTree(string memory manifest) private view returns (bytes memory, bytes memory) {
        Profile memory p = Deployment.treeProfile();
        require(VM.parseJsonBytes32(manifest, ".profiles.d6.id") == Profiles.id(p), "wrong tree profile");
        require(
            VM.parseJsonAddress(manifest, ".contracts.D6Profile.address") == p.adapter
                && VM.parseJsonBytes32(manifest, ".contracts.D6Profile.runtimeKeccak256") == p.adapter.codehash,
            "wrong D6 adapter"
        );
        require(
            VM.parseJsonAddress(manifest, ".contracts.WotsVerifierD6.address") == p.dependency
                && VM.parseJsonBytes32(manifest, ".contracts.WotsVerifierD6.runtimeKeccak256") == p.dependency.codehash,
            "wrong D6 dependency"
        );
        return (p.adapter.code, p.dependency.code);
    }

    function checkedProfile(string memory manifest) private view returns (bytes memory, bytes memory) {
        Profile memory p = Deployment.initialProfile();
        require(VM.parseJsonBytes32(manifest, ".profiles.leanSphincsF.id") == Profiles.id(p), "wrong initial profile");
        require(
            VM.parseJsonAddress(manifest, ".contracts.LeanSphincsProfile.address") == p.adapter
                && VM.parseJsonBytes32(manifest, ".contracts.LeanSphincsProfile.runtimeKeccak256")
                    == p.adapter.codehash,
            "wrong adapter"
        );
        require(
            VM.parseJsonAddress(manifest, ".contracts.LeanSphincsFVerifier.address") == p.dependency
                && VM.parseJsonBytes32(manifest, ".contracts.LeanSphincsFVerifier.runtimeKeccak256")
                    == p.dependency.codehash,
            "wrong dependency"
        );
        return (p.adapter.code, p.dependency.code);
    }
}
