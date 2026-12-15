// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {Create2Deployment as Create2} from "../script/Create2Deployment.sol";
import {DeployFlatOwner} from "../script/DeployFlatOwner.s.sol";
import {
    DeployLeanSphincs160,
    LeanSphincs160Deployment as Deployment,
    LeanSphincs160Preflight
} from "../script/DeployLeanSphincs160.s.sol";
import {LeanSphincs160Profile} from "../src/flat/LeanSphincs160Profile.sol";
import {Profile, Profiles} from "../src/flat/Profiles.sol";

contract LeanSphincs160PreflightHarness is LeanSphincs160Preflight {
    function listing(string memory json) external view {
        _listing(json, false);
    }

    function inspect(uint256 expected, string memory json, bool required) external view {
        _chain(expected);
        _listing(json, required);
    }
}

/// The listing of the experimental profile (flat-leansphincs-160.json), its deployment script and its preflight.
/// The adapter and the verifier are tested, not proved. Every deployment here is in Forge's own state.
contract LeanSphincs160DeploymentTest is Test {
    using Profiles for Profile;

    string constant LISTING = "flat-leansphincs-160.json";
    string constant VERIFIER = "LeanSphincs";
    string constant ADAPTER = "LeanSphincs160Profile";
    bytes32 constant ZERO = bytes32(0);

    LeanSphincs160PreflightHarness private script;

    function setUp() public {
        script = new LeanSphincs160PreflightHarness();
        vm.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
    }

    function field(string memory name, string memory key) private pure returns (string memory) {
        return string.concat(".contracts.", name, ".", key);
    }

    // External boundaries for checking failures inside library calls.
    function deploy() external {
        Deployment.deploy();
    }

    function check(bytes32 key, bytes32 digest, bytes calldata proof) external view returns (bool) {
        return Deployment.profile().check(key, digest, 0, 0, proof);
    }

    // --- the listing against the compiler output ---

    function test_listing_matches_compiler_and_predictions() public {
        script.preflight(31337);
        string memory json = vm.readFile(LISTING);
        bytes memory verifier = vm.getCode(Deployment.VERIFIER_ARTIFACT);
        bytes memory adapter = type(LeanSphincs160Profile).creationCode;

        assertEq(vm.parseJsonBytes32(json, field(VERIFIER, "creationCodeKeccak256")), keccak256(verifier));
        assertEq(
            vm.parseJsonBytes32(json, field(VERIFIER, "runtimeKeccak256")),
            keccak256(vm.getDeployedCode(Deployment.VERIFIER_ARTIFACT))
        );
        assertEq(vm.parseJsonBytes32(json, field(ADAPTER, "creationCodeKeccak256")), keccak256(adapter));
        assertEq(
            vm.parseJsonBytes32(json, field(ADAPTER, "runtimeKeccak256")),
            keccak256(type(LeanSphincs160Profile).runtimeCode)
        );

        // The same proxy, salt and creation code rule as for the candidate's contracts.
        address v = Create2._create2(vm.parseJsonBytes32(json, field(VERIFIER, "salt")), verifier);
        address a = Create2._create2(vm.parseJsonBytes32(json, field(ADAPTER, "salt")), adapter);
        assertEq(vm.parseJsonAddress(json, field(VERIFIER, "address")), v);
        assertEq(vm.parseJsonAddress(json, field(ADAPTER, "address")), a);
        assertEq(Deployment.predictVerifier(), v);
        assertEq(Deployment.predictAdapter(), a);
        assertEq(vm.parseJsonString(json, field(VERIFIER, "artifact")), Deployment.VERIFIER_ARTIFACT);

        // Deployed, both hold the compiler's runtime. The profile id depends on the two addresses, the two
        // runtime hashes, zero parameters and reusable keys, and on nothing else.
        Profile memory p = Deployment.profile();
        assertFalse(p.present());
        assertEq(abi.encode(Deployment.deploy()), abi.encode(p));
        assertEq(a.code, type(LeanSphincs160Profile).runtimeCode);
        assertEq(v.code, vm.getDeployedCode(Deployment.VERIFIER_ARTIFACT));
        bytes32 id =
            keccak256(abi.encode(keccak256("Winterlock.profile.v1"), a, a.codehash, v, v.codehash, bytes32(0), false));
        assertEq(p.id(), id);
        assertEq(vm.parseJsonBytes32(json, ".profile.id"), id);
        assertTrue(p.present());
        assertEq(p.parameters, bytes32(0));
        assertFalse(p.oneTime);
    }

    /// The verifier's build records its compiler settings, and its creation code ends in a hash of that record.
    /// The adapter's build has no such record: its settings are this project's foundry.toml.
    function test_listed_verifier_settings_match_its_build() public view {
        string memory json = vm.readFile(LISTING);
        string memory built = vm.readFile(Deployment.VERIFIER_ARTIFACT);
        string memory listed = field(VERIFIER, "compiler.");
        assertEq(
            vm.parseJsonString(json, string.concat(listed, "version")),
            vm.parseJsonString(built, ".metadata.compiler.version")
        );
        assertEq(
            vm.parseJsonUint(json, string.concat(listed, "optimizerRuns")),
            vm.parseJsonUint(built, ".metadata.settings.optimizer.runs")
        );
        assertTrue(vm.parseJsonBool(built, ".metadata.settings.optimizer.enabled"));
        assertEq(
            vm.parseJsonBool(json, string.concat(listed, "viaIR")), vm.parseJsonBool(built, ".metadata.settings.viaIR")
        );
        assertEq(
            vm.parseJsonString(json, string.concat(listed, "evmVersion")),
            vm.parseJsonString(built, ".metadata.settings.evmVersion")
        );
        assertEq(
            vm.parseJsonString(json, string.concat(listed, "bytecodeHash")),
            vm.parseJsonString(built, ".metadata.settings.metadata.bytecodeHash")
        );
        assertEq(vm.parseJsonString(json, ".upstream.commit"), Deployment.UPSTREAM_COMMIT);
    }

    // --- the deployment script ---

    function _listed() private view {
        string memory json = vm.readFile(LISTING);
        string[] memory names = vm.parseJsonKeys(json, ".contracts");
        assertEq(names.length, 2);
        for (uint256 i; i < names.length; ++i) {
            address target = vm.parseJsonAddress(json, field(names[i], "address"));
            assertEq(target.codehash, vm.parseJsonBytes32(json, field(names[i], "runtimeKeccak256")), names[i]);
        }
    }

    function test_deploys_both_and_repeat_sends_nothing() public {
        DeployLeanSphincs160 deployer = new DeployLeanSphincs160();
        uint256[5] memory ids = [uint256(31337), 31338, 11155111, 421614, 84532];
        for (uint256 i; i < ids.length; ++i) {
            uint256 snapshot = vm.snapshotState();
            vm.chainId(ids[i]);
            script.preflight(ids[i]);
            vm.expectRevert("LeanSphincs deployed code");
            script.verifyDeployed(ids[i]);
            uint256 before = vm.getNonce(Create2.DEPLOYER);
            deployer.run();
            assertEq(vm.getNonce(Create2.DEPLOYER) - before, 2);
            _listed();
            script.verifyDeployed(ids[i]);
            script.preflight(ids[i]);
            deployer.run();
            assertEq(vm.getNonce(Create2.DEPLOYER) - before, 2);
            assertTrue(vm.revertToStateAndDelete(snapshot));
        }
    }

    function test_partial_deployment_is_completed() public {
        Create2._deploy(Deployment.VERIFIER_SALT, vm.getCode(Deployment.VERIFIER_ARTIFACT));
        script.preflight(31337);
        vm.expectRevert("LeanSphincs160Profile deployed code");
        script.verifyDeployed(31337);
        uint256 before = vm.getNonce(Create2.DEPLOYER);
        new DeployLeanSphincs160().run();
        assertEq(vm.getNonce(Create2.DEPLOYER) - before, 1);
        script.verifyDeployed(31337);
    }

    function test_mainnets_and_other_chains_refused() public {
        DeployLeanSphincs160 deployer = new DeployLeanSphincs160();
        uint256[8] memory ids = [uint256(1), 8453, 42161, 10, 137, 11155420, 560048, 17000];
        uint256 before = vm.getNonce(Create2.DEPLOYER);
        for (uint256 i; i < ids.length; ++i) {
            vm.chainId(ids[i]);
            vm.expectRevert("local or testnet only");
            deployer.run();
            vm.expectRevert("unknown chain");
            script.preflight(ids[i]);
            vm.expectRevert("unknown chain");
            script.verifyDeployed(ids[i]);
        }
        assertEq(vm.getNonce(Create2.DEPLOYER), before);
        assertEq(Deployment.predictVerifier().code.length, 0);
        assertEq(Deployment.predictAdapter().code.length, 0);
    }

    /// Off by default: the candidate's own deployment script sends neither contract.
    function test_candidate_deployment_leaves_both_out() public {
        new DeployFlatOwner().run();
        assertEq(Deployment.predictVerifier().code.length, 0);
        assertEq(Deployment.predictAdapter().code.length, 0);
        assertFalse(Deployment.profile().present());
        script.preflight(31337);
        vm.expectRevert("LeanSphincs deployed code");
        script.verifyDeployed(31337);
    }

    /// The candidate's manifest lists neither contract. Its readers take every entry of `contracts` as a pin
    /// that a chain must hold.
    function test_candidate_manifest_lists_neither_contract() public view {
        string memory candidate = vm.readFile("flat-owner.json");
        string[] memory names = vm.parseJsonKeys(candidate, ".contracts");
        for (uint256 i; i < names.length; ++i) {
            assertNotEq(names[i], VERIFIER);
            assertNotEq(names[i], ADAPTER);
            address listed = vm.parseJsonAddress(candidate, field(names[i], "address"));
            assertNotEq(listed, Deployment.predictVerifier());
            assertNotEq(listed, Deployment.predictAdapter());
        }
    }

    // --- wrong code, occupied addresses, wrong chain, wrong proxy ---

    function _wrong(address target, bytes memory reason) private {
        vm.etch(target, hex"00");
        vm.expectRevert(reason);
        script.preflight(31337);
        vm.expectRevert("wrong verifier or adapter");
        this.deploy();
    }

    function test_wrong_code_at_either_address_fails() public {
        address[2] memory targets = [Deployment.predictVerifier(), Deployment.predictAdapter()];
        string[2] memory names = [VERIFIER, ADAPTER];
        // before anything is deployed
        for (uint256 i; i < targets.length; ++i) {
            uint256 snapshot = vm.snapshotState();
            _wrong(targets[i], bytes(string.concat(names[i], " deployed code")));
            assertTrue(vm.revertToStateAndDelete(snapshot));
        }
        // after both are deployed: other code, then no code
        Deployment.deploy();
        for (uint256 i; i < targets.length; ++i) {
            bytes memory code = targets[i].code;
            bytes memory reason = bytes(string.concat(names[i], " deployed code"));
            _wrong(targets[i], reason);
            vm.expectRevert(reason);
            script.verifyDeployed(31337);
            vm.etch(targets[i], "");
            vm.expectRevert(reason);
            script.verifyDeployed(31337);
            vm.etch(targets[i], code);
        }
        script.verifyDeployed(31337);
        script.preflight(31337);
    }

    function test_empty_account_with_nonzero_nonce_blocks_create2() public {
        vm.setNonce(Deployment.predictAdapter(), 1);
        vm.expectRevert("LeanSphincs160Profile occupied");
        script.preflight(31337);
        vm.expectRevert("deterministic deployment failed");
        this.deploy();
        vm.setNonce(Deployment.predictVerifier(), 1);
        vm.expectRevert("LeanSphincs occupied");
        script.preflight(31337);
    }

    function test_wrong_chain_or_proxy() public {
        vm.expectRevert("wrong chain");
        script.preflight(84532);
        vm.expectRevert("wrong chain");
        script.verifyDeployed(31338);
        vm.etch(Create2.DEPLOYER, hex"00");
        vm.expectRevert("wrong CREATE2 proxy");
        script.preflight(31337);
        vm.expectRevert("wrong CREATE2 proxy");
        this.deploy();
    }

    // --- the listing cannot say more than it does ---

    function _changed(string memory json, string memory from, string memory to) private returns (string memory) {
        assertTrue(vm.contains(json, from), from);
        return vm.replace(json, from, to);
    }

    function _reject(string memory json, string memory from, string memory to, string memory reason) private {
        string memory changed = _changed(json, from, to);
        vm.expectRevert(bytes(reason));
        script.listing(changed);
    }

    function test_listing_cannot_claim_approval() public {
        string memory json = vm.readFile(LISTING);
        script.listing(json);
        string memory status = '"status": "experimental"';
        _reject(json, status, '"status": "approved"', "listing status");
        _reject(json, status, '"status": "staging"', "listing status");
        _reject(json, status, '"status": "local-only"', "listing status");
        // No entry for a chain, a deployment flag or a verification flag can be added or put in another's place.
        _reject(
            json,
            status,
            string.concat(status, ', "chains": {"11155111": {"deploy": true, "verified": true}}'),
            "listing entries"
        );
        _reject(json, status, string.concat(status, ', "deploy": true'), "listing entries");
        _reject(json, '"note":', '"verified":', "listing entries");
        _reject(json, '"profile": {', '"approved": {', "listing entries");
        _reject(
            json,
            '"contracts": {',
            '"contracts": {"FlatSafeOwner": {"address": "0x0000000000000000000000000000000000000001"},',
            "listing contracts"
        );
    }

    function _zero(string memory json, string memory path, string memory reason) private {
        _reject(json, vm.parseJsonString(json, path), vm.toString(ZERO), reason);
    }

    function test_changed_pins() public {
        string memory json = vm.readFile(LISTING);
        string[2] memory names = [VERIFIER, ADAPTER];
        for (uint256 i; i < names.length; ++i) {
            _zero(json, field(names[i], "salt"), field(names[i], "salt"));
            _zero(json, field(names[i], "creationCodeKeccak256"), string.concat(names[i], " creation code"));
            _zero(json, field(names[i], "runtimeKeccak256"), string.concat(names[i], " build"));
            _reject(
                json,
                vm.parseJsonString(json, field(names[i], "saltLabel")),
                "another label",
                string.concat(names[i], " salt label")
            );
            _reject(
                json,
                vm.toString(vm.parseJsonAddress(json, field(names[i], "address"))),
                vm.toString(address(0)),
                string.concat(names[i], " CREATE2 address")
            );
        }
        _zero(json, ".deployerRuntimeKeccak256", ".deployerRuntimeKeccak256");
        _reject(json, vm.toString(Create2.DEPLOYER), vm.toString(address(1)), "deployer");
        _reject(json, Deployment.UPSTREAM_COMMIT, "e03316dff00781c6e11a9ddaba15d3f6b63a87d5", "upstream commit");
    }

    function test_changed_profile_descriptor() public {
        string memory json = vm.readFile(LISTING);
        Profile memory p = Deployment.profile();
        string memory reason = ".profile descriptor";
        string memory zero = string.concat('"', vm.toString(ZERO), '"');
        string memory none = string.concat('"', vm.toString(address(0)), '"');
        _zero(json, ".profile.id", reason);
        _reject(
            json, string.concat('"adapter": "', vm.toString(p.adapter), '"'), string.concat('"adapter": ', none), reason
        );
        _reject(
            json, string.concat('"runtime": "', vm.toString(p.runtime), '"'), string.concat('"runtime": ', zero), reason
        );
        _reject(
            json,
            string.concat('"dependency": "', vm.toString(p.dependency), '"'),
            string.concat('"dependency": ', none),
            reason
        );
        _reject(
            json,
            string.concat('"dependencyRuntime": "', vm.toString(p.dependencyRuntime), '"'),
            string.concat('"dependencyRuntime": ', zero),
            reason
        );
        _reject(
            json,
            string.concat('"parameters": ', zero),
            string.concat('"parameters": "', vm.toString(bytes32(uint256(1))), '"'),
            reason
        );
        _reject(json, '"oneTime": false', '"oneTime": true', reason);
    }

    // --- the listed profile checks a signature ---

    function test_listed_profile_checks_a_known_answer_and_both_runtimes() public {
        Profile memory p = Deployment.deploy();
        string memory json = vm.readFile("test/fixtures/leansphincs-160-adapter.json");
        assertEq(vm.parseJsonString(json, ".commit"), Deployment.UPSTREAM_COMMIT);
        bytes memory pk = vm.parseJsonBytes(json, ".vectors[0].pk");
        bytes32 digest = vm.parseJsonBytes32(json, ".vectors[0].digest");
        bytes memory proof = bytes.concat(pk, vm.parseJsonBytes(json, ".vectors[0].sig"));
        assertEq(proof.length, 6812);
        assertTrue(this.check(keccak256(pk), digest, proof));
        assertFalse(this.check(keccak256(pk), ~digest, proof));
        assertFalse(this.check(~keccak256(pk), digest, proof));

        address[2] memory targets = [p.dependency, p.adapter];
        for (uint256 i; i < targets.length; ++i) {
            bytes memory code = targets[i].code;
            vm.etch(targets[i], hex"00");
            assertFalse(this.check(keccak256(pk), digest, proof));
            vm.etch(targets[i], code);
        }
        assertTrue(this.check(keccak256(pk), digest, proof));
    }
}
