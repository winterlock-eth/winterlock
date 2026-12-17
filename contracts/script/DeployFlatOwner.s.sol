// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Create2Deployment as Create2} from "./Create2Deployment.sol";
import {VerifierDeployment as Verifiers} from "./VerifierDeployment.sol";
import {FlatSafeOwner} from "../src/flat/FlatSafeOwner.sol";
import {FlatMember} from "../src/flat/FlatMember.sol";
import {Profile, Profiles, LeanSphincsProfile, LeanSphincsOriginalProfile, D6Profile} from "../src/flat/Profiles.sol";

// Keep the proof job independent of Foundry's test submodules.
interface FlatDeploymentVm {
    function getCode(string calldata artifactPath) external view returns (bytes memory);
    function getDeployedCode(string calldata artifactPath) external view returns (bytes memory);
    function startBroadcast() external;
    function stopBroadcast() external;
}

/// Forge helpers for the v1 candidate. The member constructor returns a 45-byte proxy
/// followed by the member's 32-byte genesis key.
library FlatOwnerDeployment {
    FlatDeploymentVm private constant VM = FlatDeploymentVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    bytes32 internal constant LEAN_SALT = keccak256("Winterlock.flat.lean-sphincs-f.v1");
    bytes32 internal constant ORIGINAL_SALT = keccak256("Winterlock.flat.lean-sphincs-original.v1");
    bytes32 internal constant ORIGINAL_VERIFIER_SALT = keccak256("Winterlock.leansphincs-original-verifier.v1");
    // Read the vendored verifier from its separate via-IR build.
    string private constant ORIGINAL_VERIFIER = "LeanSphincsAsm.sol:LeanSphincsAsm";
    bytes32 internal constant D6_SALT = keccak256("Winterlock.flat.d6.v1");
    bytes32 internal constant CODE_SALT = keccak256("Winterlock.flat.implementation.v1");
    bytes32 internal constant SALT = keccak256("Winterlock.flat.member.v1");

    /// Public testnets for staging (owner's decision of 2026-12-15): Sepolia, Arbitrum Sepolia, Base Sepolia.
    /// They grant no mainnet approval. flat-testnets.json records the deployments.
    function testnet(uint256 id) internal pure returns (bool) {
        return id == 11155111 || id == 421614 || id == 84532;
    }

    function initialProfile() internal pure returns (Profile memory) {
        return Profile(
            Create2._create2(LEAN_SALT, type(LeanSphincsProfile).creationCode),
            keccak256(type(LeanSphincsProfile).runtimeCode),
            Verifiers.predictKeyVerifierF(),
            Verifiers.keyVerifierFRuntimeHash(),
            0,
            false
        );
    }

    function originalProfile() internal view returns (Profile memory) {
        return Profile(
            Create2._create2(ORIGINAL_SALT, type(LeanSphincsOriginalProfile).creationCode),
            keccak256(type(LeanSphincsOriginalProfile).runtimeCode),
            Create2._create2(ORIGINAL_VERIFIER_SALT, VM.getCode(ORIGINAL_VERIFIER)),
            keccak256(VM.getDeployedCode(ORIGINAL_VERIFIER)),
            0,
            false
        );
    }

    function treeProfile() internal pure returns (Profile memory) {
        return Profile(
            Create2._create2(D6_SALT, type(D6Profile).creationCode),
            keccak256(type(D6Profile).runtimeCode),
            Verifiers.predictWotsVerifierD6(),
            Verifiers.wotsVerifierD6RuntimeHash(),
            0,
            true
        );
    }

    /// The implementation takes no constructor arguments and has no genesis of its own.
    function codeInit() internal view returns (bytes memory) {
        return VM.getCode("FlatSafeOwner.sol:FlatSafeOwner");
    }

    function predictCode() internal view returns (address) {
        return Create2._create2(CODE_SALT, codeInit());
    }

    function runtimeHash() internal view returns (bytes32) {
        return keccak256(VM.getDeployedCode("FlatSafeOwner.sol:FlatSafeOwner"));
    }

    function initCodePrefix() internal view returns (bytes memory) {
        return bytes.concat(VM.getCode("FlatMember.sol:FlatMember"), abi.encode(predictCode()));
    }

    function initCode(bytes32 material) internal view returns (bytes memory) {
        require(material != 0, "missing manager key");
        return bytes.concat(initCodePrefix(), material);
    }

    function predict(bytes32 material) internal view returns (address) {
        return Create2._create2(SALT, initCode(material));
    }

    /// Every member's runtime begins with this proxy.
    function memberProxy() internal view returns (bytes memory) {
        return abi.encodePacked(hex"363d3d373d3d3d363d73", predictCode(), hex"5af43d82803e903d91602b57fd5bf3");
    }

    function memberRuntime(bytes32 material) internal view returns (bytes memory) {
        return bytes.concat(memberProxy(), material);
    }

    function deployShared() internal returns (address implementation) {
        Create2.checkProxy();
        Verifiers.deployKeyVerifierF();
        Create2._deploy(ORIGINAL_VERIFIER_SALT, VM.getCode(ORIGINAL_VERIFIER));
        Verifiers.deployWotsVerifierD6();
        Create2._deploy(LEAN_SALT, type(LeanSphincsProfile).creationCode);
        Create2._deploy(ORIGINAL_SALT, type(LeanSphincsOriginalProfile).creationCode);
        Create2._deploy(D6_SALT, type(D6Profile).creationCode);
        require(
            Profiles.present(initialProfile()) && Profiles.present(originalProfile())
                && Profiles.present(treeProfile()),
            "wrong verifier or adapter"
        );
        implementation = Create2._deploy(CODE_SALT, codeInit());
        require(implementation.codehash == runtimeHash(), "wrong implementation");
    }

    /// Requires the shared implementation and first profile. Existing members
    /// may have changed manager, enabled new profiles or retired the first one.
    function deploy(bytes32 material) internal returns (FlatSafeOwner member) {
        Create2.checkProxy();
        require(predictCode().codehash == runtimeHash(), "wrong implementation");
        address deployed = Create2._deploy(SALT, initCode(material));
        require(deployed.codehash == keccak256(memberRuntime(material)), "wrong member runtime");
        member = FlatSafeOwner(deployed);
    }
}

/// Local Anvil chains and the staging testnets only. Mainnets stay refused. The FlatMember
/// forwarding proof leaves its initialization, FlatSafeOwner and the adapters outside its scope.
contract DeployFlatOwner {
    FlatDeploymentVm private constant VM = FlatDeploymentVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function run() external {
        require(
            block.chainid == 31337 || block.chainid == 31338 || FlatOwnerDeployment.testnet(block.chainid),
            "local or testnet only"
        );
        VM.startBroadcast();
        FlatOwnerDeployment.deployShared();
        VM.stopBroadcast();
    }
}
