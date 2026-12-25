// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Vm} from "forge-std/Vm.sol";
import {Create2Deployment as Create2} from "./Create2Deployment.sol";
import {LeanSphincs160Profile} from "../src/flat/LeanSphincs160Profile.sol";
import {Profile, Profiles} from "../src/flat/Profiles.sol";
import {LeanSphincs} from "../vendor/lean-sphincs/evm/src/LeanSphincs.sol";

/// Experimental. Deterministic deployment of LeanSphincs160Profile and of Ethereum's standalone leanSPHINCS
/// verifier for the 20-byte set (vendor/lean-sphincs). Both are tested, not proved, and upstream is under
/// audit and may change. flat-leansphincs-160.json lists them. A listing approves no deployment.
///
/// Nothing here reads FlatOwner, its deployment script or flat-owner.json. Each address follows from the
/// deterministic deployment proxy, a salt and the creation code alone.
library LeanSphincs160Deployment {
    Vm private constant VM = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    string internal constant UPSTREAM_TAG = "v0.2";
    string internal constant UPSTREAM_COMMIT = "395169fc92c7c378aa7f39ef9c06af38a2ace67c";

    /// The verifier: upstream's creation bytecode as upstream assembled it, sent unchanged with the zero salt.
    /// Two other projects deploy the same bytes through the same proxy, so on every chain all three name one
    /// verifier instance: kassandraoftroy/lean-account (script/Deploy.s.sol and
    /// DefaultAuthenticators.LEAN_SPHINCS_EVM at its commit c437b9a) and Safe (src/deploy/deploy_signers.ts of
    /// safe-fndn/safe-smart-account at commit beb51a4d, for its LeanSphincsSigner). Where the instance exists,
    /// `deploy` keeps it. Where it is missing, anyone can create it with the same call.
    string internal constant VERIFIER_INITCODE = "vendor/lean-sphincs/evm/bytecode/leansphincs_initcode.hex";
    string internal constant VERIFIER_BYTECODE = "vendor/lean-sphincs/evm/bytecode/leansphincs.hex";
    bytes32 internal constant VERIFIER_SALT = bytes32(0);
    bytes32 internal constant VERIFIER_CREATION = 0x9fcb03c933fd8ac29bfe772c8a364251a62022f2e58598d7fc67d029854a058c;
    address internal constant VERIFIER = 0x65af858d458f0ddD3191473930570205fA8c065F;
    /// keccak256 of the verifier's 10,362-byte runtime: upstream's own pin.
    bytes32 internal constant VERIFIER_RUNTIME = LeanSphincs.RUNTIME_CODEHASH;

    /// The adapter, of this project's default build (foundry.toml).
    bytes32 internal constant ADAPTER_SALT = keccak256("Winterlock.flat.lean-sphincs-160.v1");
    bytes32 internal constant ADAPTER_CREATION = 0x54d0ca648863dc7a3212af674738838a0ca751dde40b65af76bc60fe3a197203;
    bytes32 internal constant ADAPTER_RUNTIME = 0x5f38a21cf53f059716b1062ae3fbc018ee860399deeb6a78e76ca0fc7aa059fe;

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

    /// The bytes of one of upstream's two files: hexadecimal digits without a prefix or a line end.
    function vendored(string memory path) internal view returns (bytes memory) {
        return VM.parseBytes(string.concat("0x", VM.readFile(path)));
    }

    /// The creation code that is sent. Any other bytes are refused before anything is sent.
    function verifierCode() internal view returns (bytes memory code) {
        code = vendored(VERIFIER_INITCODE);
        require(keccak256(code) == VERIFIER_CREATION, "wrong verifier creation code");
    }

    function adapterCode() internal pure returns (bytes memory code) {
        code = type(LeanSphincs160Profile).creationCode;
        require(keccak256(code) == ADAPTER_CREATION, "wrong adapter build");
    }

    /// The stored profile a manager admits with `configure`: reusable keys, no parameters.
    function profile() internal pure returns (Profile memory) {
        return Profile(predictAdapter(), ADAPTER_RUNTIME, predictVerifier(), VERIFIER_RUNTIME, 0, false);
    }

    /// No code, or exactly the pinned code.
    function _emptyOr(address target, bytes32 runtime) private view returns (bool) {
        return target.code.length == 0 || target.codehash == runtime;
    }

    /// Deploys what is missing and checks both runtimes either way. A verifier that another project already
    /// deployed at the shared address is kept, after its code hash is compared and before anything is sent.
    function deploy() internal returns (Profile memory) {
        Create2.checkProxy();
        require(predictVerifier() == VERIFIER, "wrong verifier address");
        bytes memory verifier = verifierCode();
        bytes memory adapter = adapterCode();
        require(
            _emptyOr(VERIFIER, VERIFIER_RUNTIME) && _emptyOr(predictAdapter(), ADAPTER_RUNTIME),
            "wrong verifier or adapter"
        );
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

/// Read-only checks of flat-leansphincs-160.json against the build, upstream's two files and a chain. It has
/// no broadcast entry point and no approval to read: the listing must say "experimental" and nothing more.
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

    function _text(string memory json, string memory path, string memory value, string memory reason) private pure {
        require(keccak256(bytes(VM.parseJsonString(json, path))) == keccak256(bytes(value)), reason);
    }

    /// The listing carries exactly these entries, so it has no place for a deployment or verification flag.
    function _experimental(string memory json) private view {
        string[7] memory entries =
            ["status", "note", "upstream", "deployer", "deployerRuntimeKeccak256", "contracts", "profile"];
        require(VM.parseJsonKeys(json, "$").length == entries.length, "listing entries");
        for (uint256 i; i < entries.length; ++i) {
            require(VM.keyExistsJson(json, string.concat(".", entries[i])), "listing entries");
        }
        _text(json, ".status", "experimental", "listing status");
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
        _text(json, ".upstream.tag", LeanSphincs160Deployment.UPSTREAM_TAG, "upstream tag");
        _text(json, ".upstream.commit", LeanSphincs160Deployment.UPSTREAM_COMMIT, "upstream commit");
        // The bytes behind the pins: upstream's two files, and this build of the adapter.
        LeanSphincs160Deployment.verifierCode();
        LeanSphincs160Deployment.adapterCode();
        require(
            keccak256(LeanSphincs160Deployment.vendored(LeanSphincs160Deployment.VERIFIER_BYTECODE))
                == LeanSphincs160Deployment.VERIFIER_RUNTIME,
            "wrong verifier runtime"
        );
        require(
            keccak256(type(LeanSphincs160Profile).runtimeCode) == LeanSphincs160Deployment.ADAPTER_RUNTIME,
            "wrong adapter build"
        );
        require(LeanSphincs160Deployment.predictVerifier() == LeanSphincs160Deployment.VERIFIER, "verifier address");
        _text(
            json,
            ".contracts.LeanSphincs.source",
            LeanSphincs160Deployment.VERIFIER_INITCODE,
            "LeanSphincs creation code source"
        );
        require(
            keccak256(bytes(VM.parseJsonString(json, ".contracts.LeanSphincs160Profile.saltLabel")))
                == LeanSphincs160Deployment.ADAPTER_SALT,
            "LeanSphincs160Profile salt label"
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
