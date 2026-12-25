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
import {LeanSphincs} from "../vendor/lean-sphincs/evm/src/LeanSphincs.sol";

contract LeanSphincs160PreflightHarness is LeanSphincs160Preflight {
    function listing(string memory json) external view {
        _listing(json, false);
    }
}

/// The listing of the experimental profile (flat-leansphincs-160.json), its deployment script and its preflight.
/// The adapter and the verifier are tested, not proved, and upstream is under audit and may change. Every
/// deployment here is in Forge's own state.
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

    // --- the listing against upstream's files, the build and the predictions ---

    function test_listing_matches_files_build_and_predictions() public {
        script.preflight(31337);
        string memory json = vm.readFile(LISTING);
        bytes memory verifier = Deployment.vendored(Deployment.VERIFIER_INITCODE);
        bytes memory runtime = Deployment.vendored(Deployment.VERIFIER_BYTECODE);
        bytes memory adapter = type(LeanSphincs160Profile).creationCode;

        // Upstream's creation bytecode is its 18-byte constructor followed by its runtime, and nothing else.
        assertEq(verifier.length, 10380);
        assertEq(runtime.length, 10362);
        assertEq(verifier, bytes.concat(hex"34600e5761287a8060125f395ff35b5f5ffd", runtime));
        assertEq(keccak256(runtime), LeanSphincs.RUNTIME_CODEHASH);
        assertEq(vm.parseJsonString(json, field(VERIFIER, "source")), Deployment.VERIFIER_INITCODE);
        assertEq(vm.parseJsonString(json, field(VERIFIER, "runtime")), Deployment.VERIFIER_BYTECODE);
        assertEq(vm.parseJsonString(json, ".upstream.tag"), Deployment.UPSTREAM_TAG);
        assertEq(vm.parseJsonString(json, ".upstream.commit"), Deployment.UPSTREAM_COMMIT);

        assertEq(vm.parseJsonBytes32(json, field(VERIFIER, "creationCodeKeccak256")), keccak256(verifier));
        assertEq(vm.parseJsonBytes32(json, field(VERIFIER, "runtimeKeccak256")), keccak256(runtime));
        assertEq(vm.parseJsonBytes32(json, field(ADAPTER, "creationCodeKeccak256")), keccak256(adapter));
        assertEq(
            vm.parseJsonBytes32(json, field(ADAPTER, "runtimeKeccak256")),
            keccak256(type(LeanSphincs160Profile).runtimeCode)
        );
        assertEq(vm.parseJsonBytes32(json, field(VERIFIER, "salt")), ZERO, "the zero salt");
        assertEq(
            vm.parseJsonBytes32(json, field(ADAPTER, "salt")),
            keccak256(bytes(vm.parseJsonString(json, field(ADAPTER, "saltLabel"))))
        );

        // The same proxy, salt and creation code rule as for the candidate's contracts.
        address v = Create2._create2(vm.parseJsonBytes32(json, field(VERIFIER, "salt")), verifier);
        address a = Create2._create2(vm.parseJsonBytes32(json, field(ADAPTER, "salt")), adapter);
        assertEq(vm.parseJsonAddress(json, field(VERIFIER, "address")), v);
        assertEq(vm.parseJsonAddress(json, field(ADAPTER, "address")), a);
        assertEq(Deployment.predictVerifier(), v);
        assertEq(Deployment.predictAdapter(), a);
        // The address kassandraoftroy/lean-account names (DefaultAuthenticators.LEAN_SPHINCS_EVM, commit c437b9a).
        assertEq(v, 0x65af858d458f0ddD3191473930570205fA8c065F);
        assertEq(Deployment.VERIFIER, v);

        // Deployed, the verifier holds upstream's runtime and the adapter the compiler's. The profile id depends
        // on the two addresses, the two runtime hashes, zero parameters and reusable keys, and on nothing else.
        Profile memory p = Deployment.profile();
        assertFalse(p.present());
        assertEq(abi.encode(Deployment.deploy()), abi.encode(p));
        assertEq(a.code, type(LeanSphincs160Profile).runtimeCode);
        assertEq(v.code, runtime);
        assertTrue(LeanSphincs.isValidVerifier(v));
        bytes32 id =
            keccak256(abi.encode(keccak256("Winterlock.profile.v1"), a, a.codehash, v, v.codehash, bytes32(0), false));
        assertEq(p.id(), id);
        assertEq(vm.parseJsonBytes32(json, ".profile.id"), id);
        assertTrue(p.present());
        assertEq(p.parameters, bytes32(0));
        assertFalse(p.oneTime);
        // It is none of the three profiles FlatOwner builds in.
        assertNotEq(id, Profiles.LEAN_SPHINCS_F);
        assertNotEq(id, Profiles.LEAN_SPHINCS_ORIGINAL);
        assertNotEq(id, Profiles.D6);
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

    /// The verifier is already at the shared address, created by another sender with the plain call that Safe's
    /// and lean-account's deployments make: the proxy, the zero salt and upstream's creation bytecode. The script
    /// keeps it and sends the adapter alone.
    function test_existing_verifier_is_kept() public {
        bytes memory code = Deployment.vendored(Deployment.VERIFIER_INITCODE);
        vm.prank(makeAddr("another project"));
        (bool ok, bytes memory created) = Create2.DEPLOYER.call(bytes.concat(bytes32(0), code));
        assertTrue(ok);
        assertEq(address(bytes20(created)), 0x65af858d458f0ddD3191473930570205fA8c065F);
        assertEq(Deployment.VERIFIER, address(bytes20(created)));
        assertEq(
            Deployment.VERIFIER.codehash, bytes32(0x7f4f01064748f915da5d2761162d0899c90e50e4071630be24cde7e2200375ba)
        );
        assertEq(Deployment.VERIFIER.codehash, LeanSphincs.RUNTIME_CODEHASH);
        script.preflight(31337);
        vm.expectRevert("LeanSphincs160Profile deployed code");
        script.verifyDeployed(31337);
        uint256 before = vm.getNonce(Create2.DEPLOYER);
        new DeployLeanSphincs160().run();
        assertEq(vm.getNonce(Create2.DEPLOYER) - before, 1);
        script.verifyDeployed(31337);
        assertEq(Deployment.profile().dependency, address(bytes20(created)));
    }

    function test_existing_adapter_is_kept() public {
        Create2._deploy(Deployment.ADAPTER_SALT, type(LeanSphincs160Profile).creationCode);
        script.preflight(31337);
        vm.expectRevert("LeanSphincs deployed code");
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

    /// The candidate's manifest and the testnet record list neither contract. Their readers take every entry as
    /// a pin that a chain must hold.
    function test_candidate_manifest_lists_neither_contract() public {
        string memory candidate = vm.readFile("flat-owner.json");
        string[] memory names = vm.parseJsonKeys(candidate, ".contracts");
        for (uint256 i; i < names.length; ++i) {
            assertNotEq(names[i], VERIFIER);
            assertNotEq(names[i], ADAPTER);
            address listed = vm.parseJsonAddress(candidate, field(names[i], "address"));
            assertNotEq(listed, Deployment.predictVerifier());
            assertNotEq(listed, Deployment.predictAdapter());
        }
        string memory verifier = vm.toString(Deployment.predictVerifier());
        string memory adapter = vm.toString(Deployment.predictAdapter());
        string[2] memory files = ["flat-owner.json", "flat-testnets.json"];
        for (uint256 i; i < files.length; ++i) {
            string memory text = vm.toLowercase(vm.readFile(files[i]));
            assertFalse(vm.contains(text, vm.toLowercase(verifier)), files[i]);
            assertFalse(vm.contains(text, vm.toLowercase(adapter)), files[i]);
            assertFalse(vm.contains(text, "leansphincs160"), files[i]);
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

    function _changed(string memory json, string memory from, string memory to) private pure returns (string memory) {
        assertEq(vm.split(json, from).length, 2, from);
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

    function _quoted(string memory value) private pure returns (string memory) {
        return string.concat('"', value, '"');
    }

    /// One entry of the listing with another value.
    function _entry(string memory json, string memory key, string memory value, string memory other, string memory why)
        private
    {
        _reject(
            json,
            string.concat(_quoted(key), ": ", _quoted(value)),
            string.concat(_quoted(key), ": ", _quoted(other)),
            why
        );
    }

    function test_changed_pins() public {
        string memory json = vm.readFile(LISTING);
        string memory zero = vm.toString(ZERO);
        string memory one = vm.toString(bytes32(uint256(1)));
        string memory none = vm.toString(address(0));

        // the verifier: its salt is zero, its other pins are not
        _entry(json, "salt", zero, one, field(VERIFIER, "salt"));
        _entry(
            json, "creationCodeKeccak256", vm.toString(Deployment.VERIFIER_CREATION), zero, "LeanSphincs creation code"
        );
        _entry(json, "runtimeKeccak256", vm.toString(Deployment.VERIFIER_RUNTIME), zero, "LeanSphincs build");
        _entry(json, "address", vm.toString(Deployment.VERIFIER), none, "LeanSphincs CREATE2 address");
        _entry(
            json,
            "source",
            Deployment.VERIFIER_INITCODE,
            Deployment.VERIFIER_BYTECODE,
            "LeanSphincs creation code source"
        );

        // the adapter
        _entry(json, "salt", vm.toString(Deployment.ADAPTER_SALT), zero, field(ADAPTER, "salt"));
        _entry(
            json,
            "creationCodeKeccak256",
            vm.toString(Deployment.ADAPTER_CREATION),
            zero,
            "LeanSphincs160Profile creation code"
        );
        _entry(json, "runtimeKeccak256", vm.toString(Deployment.ADAPTER_RUNTIME), zero, "LeanSphincs160Profile build");
        _entry(json, "address", vm.toString(Deployment.predictAdapter()), none, "LeanSphincs160Profile CREATE2 address");
        _entry(
            json,
            "saltLabel",
            vm.parseJsonString(json, field(ADAPTER, "saltLabel")),
            "another label",
            "LeanSphincs160Profile salt label"
        );

        // the proxy and upstream's version
        _entry(
            json,
            "deployerRuntimeKeccak256",
            vm.toString(keccak256(Create2.DEPLOYER_CODE)),
            zero,
            ".deployerRuntimeKeccak256"
        );
        _entry(json, "deployer", vm.toString(Create2.DEPLOYER), vm.toString(address(1)), "deployer");
        _entry(
            json, "commit", Deployment.UPSTREAM_COMMIT, "e03316dff00781c6e11a9ddaba15d3f6b63a87d5", "upstream commit"
        );
        _entry(json, "tag", Deployment.UPSTREAM_TAG, "v0.1", "upstream tag");
    }

    function test_changed_profile_descriptor() public {
        string memory json = vm.readFile(LISTING);
        Profile memory p = Deployment.profile();
        string memory reason = ".profile descriptor";
        string memory zero = vm.toString(ZERO);
        _entry(json, "id", vm.toString(p.id()), zero, reason);
        _entry(json, "adapter", vm.toString(p.adapter), vm.toString(p.dependency), reason);
        _entry(json, "runtime", vm.toString(p.runtime), vm.toString(p.dependencyRuntime), reason);
        _entry(json, "dependency", vm.toString(p.dependency), vm.toString(p.adapter), reason);
        _entry(json, "dependencyRuntime", vm.toString(p.dependencyRuntime), vm.toString(p.runtime), reason);
        _entry(json, "parameters", zero, vm.toString(bytes32(uint256(1))), reason);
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
