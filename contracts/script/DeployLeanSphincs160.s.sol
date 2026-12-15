// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Vm} from "forge-std/Vm.sol";
import {Create2Deployment as Create2} from "./Create2Deployment.sol";
import {LeanSphincs160Profile} from "../src/flat/LeanSphincs160Profile.sol";
import {Profile, Profiles} from "../src/flat/Profiles.sol";

/// Experimental. Deterministic deployment of LeanSphincs160Profile and of Ethereum's leanSPHINCS reference
/// verifier for the 20-byte set (vendor/lean-sphincs). Both are tested, not proved, and upstream is under
/// audit. flat-leansphincs-160.json lists them. A listing approves no deployment.
///
/// Nothing here reads FlatOwner, its deployment script or flat-owner.json. Each address follows from the
/// deterministic deployment proxy, a salt and the creation code alone.
library LeanSphincs160Deployment {
    Vm private constant VM = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    string internal constant UPSTREAM_COMMIT = "27c690a43fef4df2077002ab50bbbd0fd5c79f49";

    bytes32 internal constant VERIFIER_SALT = keccak256("Winterlock.leansphincs-160-verifier.v1");
    bytes32 internal constant ADAPTER_SALT = keccak256("Winterlock.flat.lean-sphincs-160.v1");

    /// The verifier, built by setup.sh with upstream's own foundry.toml: solc 0.8.39, via-IR, 1,000,000 optimizer
    /// runs, EVM version cancun, metadata hash included.
    string internal constant VERIFIER_ARTIFACT = "vendor/lean-sphincs/evm/out/LeanSphincs.sol/LeanSphincs.json";
    bytes32 internal constant VERIFIER_CREATION = 0xf866db6f45c2e689bb02e6d6b110081a9ff04a5a794d0db72daf5bdc9f4eeba5;
    bytes32 internal constant VERIFIER_RUNTIME = 0x5fa3df472a4ef0f93e961f7171c66cd6d125d10c54b6ab915d5fff524642cb40;
    /// The adapter, of this project's default build (foundry.toml).
    bytes32 internal constant ADAPTER_CREATION = 0x09f9e97875385de06b2e29abfaaf80edd33fa18e63a1b5c7e6b5799f237039b5;
    bytes32 internal constant ADAPTER_RUNTIME = 0x538cb7e4aa48f48cb373203ebcae69c795afd1abf04e216f642280bba532462e;

    function local(uint256 id) internal pure returns (bool) {
        return id == 31337 || id == 31338;
    }

    /// Sepolia, Arbitrum Sepolia and Base Sepolia. That the scripts accept a chain is no approval to deploy there.
    function testnet(uint256 id) internal pure returns (bool) {
        return id == 11155111 || id == 421614 || id == 84532;
    }

    function _predict(bytes32 salt, bytes32 creation) private pure returns (address) {
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), Create2.DEPLOYER, salt, creation)))));
    }

    function predictVerifier() internal pure returns (address) {
        return _predict(VERIFIER_SALT, VERIFIER_CREATION);
    }

    function predictAdapter() internal pure returns (address) {
        return _predict(ADAPTER_SALT, ADAPTER_CREATION);
    }

    /// The creation code that is sent. Any other build is refused before anything is sent.
    function verifierCode() internal view returns (bytes memory code) {
        require(VM.exists(VERIFIER_ARTIFACT), "run contracts/setup.sh: it builds vendor/lean-sphincs");
        code = VM.getCode(VERIFIER_ARTIFACT);
        require(keccak256(code) == VERIFIER_CREATION, "wrong verifier build");
    }

    function adapterCode() internal pure returns (bytes memory code) {
        code = type(LeanSphincs160Profile).creationCode;
        require(keccak256(code) == ADAPTER_CREATION, "wrong adapter build");
    }

    /// The stored profile a manager admits with `configure`: reusable keys, no parameters.
    function profile() internal pure returns (Profile memory) {
        return Profile(predictAdapter(), ADAPTER_RUNTIME, predictVerifier(), VERIFIER_RUNTIME, 0, false);
    }

    /// Deploys what is missing and checks both runtimes either way.
    function deploy() internal returns (Profile memory) {
        Create2.checkProxy();
        bytes memory verifier = verifierCode();
        bytes memory adapter = adapterCode();
        address v = Create2._deploy(VERIFIER_SALT, verifier);
        address a = Create2._deploy(ADAPTER_SALT, adapter);
        require(v.codehash == VERIFIER_RUNTIME && a.codehash == ADAPTER_RUNTIME, "wrong verifier or adapter");
        return profile();
    }
}

/// Experimental. Local Anvil chains and the three staging testnets only: every other chain is refused, the
/// mainnets included. DeployFlatOwner never deploys these two contracts. Only this script does.
contract DeployLeanSphincs160 {
    Vm private constant VM = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function run() external {
        require(
            LeanSphincs160Deployment.local(block.chainid) || LeanSphincs160Deployment.testnet(block.chainid),
            "local or testnet only"
        );
        VM.startBroadcast();
        LeanSphincs160Deployment.deploy();
        VM.stopBroadcast();
    }
}

/// Read-only checks of flat-leansphincs-160.json against the build and against a chain. It has no broadcast
/// entry point and no approval to read: the listing must say "experimental" and nothing more.
contract LeanSphincs160Preflight {
    using Profiles for Profile;

    Vm internal constant VM = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// A missing deployment is allowed. Other code or an occupied address is not.
    function preflight(uint256 expected) external view {
        _inspect(expected, false);
    }

    /// Requires both runtimes on the chain.
    function verifyDeployed(uint256 expected) external view {
        _inspect(expected, true);
    }

    function _inspect(uint256 expected, bool required) private view {
        _chain(expected);
        _listing(VM.readFile("flat-leansphincs-160.json"), required);
    }

    function _chain(uint256 expected) internal view {
        require(LeanSphincs160Deployment.local(expected) || LeanSphincs160Deployment.testnet(expected), "unknown chain");
        require(block.chainid == expected, "wrong chain");
    }

    function _pin(string memory json, string memory path, bytes32 value) private pure {
        require(VM.parseJsonBytes32(json, path) == value, path);
    }

    /// The listing carries exactly these entries, so it has no place for a deployment or verification flag.
    function _experimental(string memory json) private view {
        string[7] memory entries =
            ["status", "note", "upstream", "deployer", "deployerRuntimeKeccak256", "contracts", "profile"];
        require(VM.parseJsonKeys(json, "$").length == entries.length, "listing entries");
        for (uint256 i; i < entries.length; ++i) {
            require(VM.keyExistsJson(json, string.concat(".", entries[i])), "listing entries");
        }
        require(keccak256(bytes(VM.parseJsonString(json, ".status"))) == keccak256("experimental"), "listing status");
        require(VM.parseJsonKeys(json, ".contracts").length == 2, "listing contracts");
    }

    function _contract(
        string memory json,
        string memory name,
        address predicted,
        bytes32 salt,
        bytes32 creation,
        bytes32 runtime,
        bool required
    ) private view {
        string memory path = string.concat(".contracts.", name);
        _pin(json, string.concat(path, ".salt"), salt);
        require(
            keccak256(bytes(VM.parseJsonString(json, string.concat(path, ".saltLabel")))) == salt,
            string.concat(name, " salt label")
        );
        require(
            VM.parseJsonAddress(json, string.concat(path, ".address")) == predicted,
            string.concat(name, " CREATE2 address")
        );
        require(
            VM.parseJsonBytes32(json, string.concat(path, ".creationCodeKeccak256")) == creation,
            string.concat(name, " creation code")
        );
        require(
            VM.parseJsonBytes32(json, string.concat(path, ".runtimeKeccak256")) == runtime,
            string.concat(name, " build")
        );
        if (required || predicted.code.length != 0) {
            require(predicted.codehash == runtime, string.concat(name, " deployed code"));
        } else {
            // CREATE2 also fails on an empty account with a nonzero nonce.
            require(VM.getNonce(predicted) == 0, string.concat(name, " occupied"));
        }
    }

    function _profile(string memory json, Profile memory p) private pure {
        require(
            VM.parseJsonBytes32(json, ".profile.id") == p.id()
                && VM.parseJsonAddress(json, ".profile.adapter") == p.adapter
                && VM.parseJsonBytes32(json, ".profile.runtime") == p.runtime
                && VM.parseJsonAddress(json, ".profile.dependency") == p.dependency
                && VM.parseJsonBytes32(json, ".profile.dependencyRuntime") == p.dependencyRuntime
                && VM.parseJsonBytes32(json, ".profile.parameters") == p.parameters
                && VM.parseJsonBool(json, ".profile.oneTime") == p.oneTime,
            ".profile descriptor"
        );
    }

    function _listing(string memory json, bool required) internal view {
        _experimental(json);
        Create2.checkProxy();
        require(VM.parseJsonAddress(json, ".deployer") == Create2.DEPLOYER, "deployer");
        _pin(json, ".deployerRuntimeKeccak256", keccak256(Create2.DEPLOYER_CODE));
        require(
            keccak256(bytes(VM.parseJsonString(json, ".upstream.commit")))
                == keccak256(bytes(LeanSphincs160Deployment.UPSTREAM_COMMIT)),
            "upstream commit"
        );
        // The builds behind the pins: both creation codes and both runtimes.
        LeanSphincs160Deployment.verifierCode();
        LeanSphincs160Deployment.adapterCode();
        require(
            keccak256(VM.getDeployedCode(LeanSphincs160Deployment.VERIFIER_ARTIFACT))
                == LeanSphincs160Deployment.VERIFIER_RUNTIME,
            "wrong verifier build"
        );
        require(
            keccak256(type(LeanSphincs160Profile).runtimeCode) == LeanSphincs160Deployment.ADAPTER_RUNTIME,
            "wrong adapter build"
        );
        _contract(
            json,
            "LeanSphincs",
            LeanSphincs160Deployment.predictVerifier(),
            LeanSphincs160Deployment.VERIFIER_SALT,
            LeanSphincs160Deployment.VERIFIER_CREATION,
            LeanSphincs160Deployment.VERIFIER_RUNTIME,
            required
        );
        _contract(
            json,
            "LeanSphincs160Profile",
            LeanSphincs160Deployment.predictAdapter(),
            LeanSphincs160Deployment.ADAPTER_SALT,
            LeanSphincs160Deployment.ADAPTER_CREATION,
            LeanSphincs160Deployment.ADAPTER_RUNTIME,
            required
        );
        _profile(json, LeanSphincs160Deployment.profile());
    }
}
