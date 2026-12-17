// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {Create2Deployment as Create2} from "../script/Create2Deployment.sol";
import {VerifierDeployment as Verifiers} from "../script/VerifierDeployment.sol";
import {DeployFlatOwner, FlatOwnerDeployment as Deployment} from "../script/DeployFlatOwner.s.sol";
import {FlatPreflight} from "../script/FlatPreflight.s.sol";
import {FlatOwner} from "../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../src/flat/FlatSafeOwner.sol";
import {Profile, Profiles} from "../src/flat/Profiles.sol";

contract FlatDeploymentTest is Test {
    using Profiles for Profile;
    bytes32 constant KEY = keccak256("flat deployment test key");

    function setUp() public {
        vm.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
    }

    function test_manifest_matches_compiler_and_predictions() public {
        vm.chainId(1);
        new FlatPreflight().preflight(1);
    }

    function test_mainnets_and_other_chains_blocked() public {
        DeployFlatOwner script = new DeployFlatOwner();
        uint256[8] memory ids = [uint256(1), 8453, 42161, 10, 137, 11155420, 560048, 17000];
        for (uint256 i; i < ids.length; ++i) {
            vm.chainId(ids[i]);
            vm.expectRevert("local or testnet only");
            script.run();
        }
    }

    function _shared() private view {
        string memory json = vm.readFile("flat-owner.json");
        string[] memory names = vm.parseJsonKeys(json, ".contracts");
        assertEq(names.length, 7);
        for (uint256 i; i < names.length; ++i) {
            string memory path = string.concat(".contracts.", names[i]);
            address target = vm.parseJsonAddress(json, string.concat(path, ".address"));
            assertEq(target.codehash, vm.parseJsonBytes32(json, string.concat(path, ".runtimeKeccak256")), names[i]);
        }
    }

    /// Sepolia and Arbitrum Sepolia already hold both proved verifiers; Base Sepolia holds none.
    function test_testnets_accepted_and_repeat_sends_nothing() public {
        DeployFlatOwner script = new DeployFlatOwner();
        uint256[3] memory ids = [uint256(11155111), 421614, 84532];
        uint256[3] memory sent = [uint256(5), 5, 7];
        for (uint256 i; i < ids.length; ++i) {
            uint256 snapshot = vm.snapshotState();
            vm.chainId(ids[i]);
            if (sent[i] == 5) {
                Verifiers.deployKeyVerifierF();
                Verifiers.deployWotsVerifierD6();
            }
            uint256 before = vm.getNonce(Create2.DEPLOYER);
            script.run();
            assertEq(vm.getNonce(Create2.DEPLOYER) - before, sent[i]);
            _shared();
            new FlatPreflight().verifyShared(ids[i]);
            script.run();
            assertEq(vm.getNonce(Create2.DEPLOYER) - before, sent[i]);
            assertTrue(vm.revertToStateAndDelete(snapshot));
        }
    }

    // A failed run leaves its broadcast open, so each case runs once.
    function test_testnet_conflicting_code_fails() public {
        vm.chainId(84532);
        vm.etch(Deployment.treeProfile().adapter, hex"00");
        DeployFlatOwner script = new DeployFlatOwner();
        vm.expectRevert("wrong verifier or adapter");
        script.run();
    }

    function test_testnet_occupied_address_fails() public {
        vm.chainId(11155111);
        vm.setNonce(Deployment.predictCode(), 1);
        DeployFlatOwner script = new DeployFlatOwner();
        vm.expectRevert("deterministic deployment failed");
        script.run();
    }

    function test_testnet_wrong_proxy_fails() public {
        vm.chainId(421614);
        vm.etch(Create2.DEPLOYER, hex"00");
        DeployFlatOwner script = new DeployFlatOwner();
        vm.expectRevert("wrong CREATE2 proxy");
        script.run();
    }

    function test_testnet_record_names_the_candidate() public view {
        string memory record = vm.readFile("flat-testnets.json");
        string memory manifest = vm.readFile("flat-owner.json");
        string[] memory names = vm.parseJsonKeys(manifest, ".contracts");
        uint256[3] memory ids = [uint256(11155111), 421614, 84532];
        assertEq(vm.parseJsonKeys(record, ".chains").length, ids.length);
        for (uint256 i; i < ids.length; ++i) {
            string memory chain = string.concat(".chains.", vm.toString(ids[i]));
            assertEq(vm.parseJsonUint(record, string.concat(chain, ".chainId")), ids[i]);
            assertEq(vm.parseJsonKeys(record, string.concat(chain, ".contracts")).length, names.length);
            for (uint256 j; j < names.length; ++j) {
                address recorded =
                    vm.parseJsonAddress(record, string.concat(chain, ".contracts.", names[j], ".address"));
                assertEq(recorded, vm.parseJsonAddress(manifest, string.concat(".contracts.", names[j], ".address")));
            }
        }
        assertEq(vm.parseJsonAddress(record, ".chains.84532.contracts.FlatSafeOwner.address"), Deployment.predictCode());
    }

    function _install() private returns (bytes32) {
        address implementation = Deployment.deployShared();
        assertEq(implementation, Deployment.predictCode());
        assertEq(implementation.codehash, Deployment.runtimeHash());
        // The implementation has no genesis: no manager, no stamp, no history.
        FlatOwner.Row memory inert = FlatSafeOwner(implementation).rowAt(0);
        assertEq(inert.key.material, 0);
        assertEq(inert.stamp, 0);
        assertEq(FlatSafeOwner(implementation).historyRoot(0), 0);
        assertEq(vm.load(implementation, 0), 0);
        assertTrue(Deployment.initialProfile().present());
        assertTrue(Deployment.originalProfile().present());
        assertTrue(Deployment.treeProfile().present());
        FlatSafeOwner member = Deployment.deploy(KEY);
        assertEq(address(member), Deployment.predict(KEY));
        assertNotEq(address(member), Deployment.predict(bytes32(uint256(1))));
        assertEq(address(member).code, Deployment.memberRuntime(KEY));
        assertEq(address(member).code.length, 77);
        assertEq(member.era(), 1);
        assertTrue(member.active(Deployment.initialProfile().id()));
        assertFalse(member.active(Deployment.originalProfile().id()));
        assertFalse(member.active(Deployment.treeProfile().id()));
        FlatOwner.Row memory manager = member.rowAt(0);
        assertEq(manager.key.material, KEY);
        assertEq(manager.key.profile, Deployment.initialProfile().id());
        assertEq(manager.key.rights, member.MANAGE() | member.ROTATE());
        assertNotEq(manager.stamp, 0);
        assertEq(Deployment.deployShared(), implementation);
        assertEq(Deployment.deploy(KEY).rowAt(0).stamp, manager.stamp);
        return manager.stamp;
    }

    function test_same_member_address_and_distinct_stamps_on_independent_chains() public {
        uint256 snapshot = vm.snapshotState();
        vm.chainId(31337);
        bytes32 first = _install();
        assertTrue(vm.revertToStateAndDelete(snapshot));
        vm.chainId(31338);
        assertNotEq(_install(), first);
    }

    // External boundaries for checking failures inside library calls.
    function shared() external {
        Deployment.deployShared();
    }

    function deploy(bytes32 key) external {
        Deployment.deploy(key);
    }

    function test_member_with_identical_implementation_code_at_wrong_target_is_rejected() public {
        address implementation = Deployment.deployShared();
        address impostor = address(0x123456);
        vm.etch(impostor, implementation.code);
        assertEq(impostor.codehash, implementation.codehash);
        bytes memory wrong =
            abi.encodePacked(hex"363d3d373d3d3d363d73", impostor, hex"5af43d82803e903d91602b57fd5bf3", KEY);
        assertEq(wrong.length, 77);
        assertNotEq(keccak256(wrong), keccak256(Deployment.memberRuntime(KEY)));
        vm.etch(Deployment.predict(KEY), wrong);
        vm.expectRevert("wrong member runtime");
        this.deploy(KEY);
    }

    function checkOriginal(bytes32 key, bytes32 digest, bytes calldata proof) external view returns (bool) {
        return Deployment.originalProfile().check(key, digest, 0, 0, proof);
    }

    function test_original_profile_verifies_known_answer_and_checks_both_runtimes() public {
        Deployment.deployShared();
        Profile memory p = Deployment.originalProfile();
        string memory json = vm.readFile("test/fixtures/leansphincs-keccak-kat.json");
        bytes32 root = vm.parseJsonBytes32(json, ".vectors[0].pkRoot");
        bytes32 seed = vm.parseJsonBytes32(json, ".vectors[0].pkSeed");
        bytes32 key = root | (seed >> 128);
        bytes32 digest = vm.parseJsonBytes32(json, ".vectors[0].message");
        bytes memory proof = vm.parseJsonBytes(json, ".vectors[0].sig");
        assertTrue(this.checkOriginal(key, digest, proof));
        assertFalse(this.checkOriginal(key, ~digest, proof));
        bytes memory code = p.dependency.code;
        vm.etch(p.dependency, hex"00");
        vm.expectRevert("wrong verifier or adapter");
        this.shared();
        vm.etch(p.dependency, code);
        vm.etch(p.adapter, hex"00");
        vm.expectRevert("wrong verifier or adapter");
        this.shared();
    }

    function test_missing_and_unexpected_runtimes_fail_closed() public {
        vm.expectRevert("wrong implementation");
        this.deploy(KEY);
        Deployment.deployShared();
        vm.expectRevert("missing manager key");
        this.deploy(0);
        vm.etch(Deployment.predict(KEY), hex"00");
        vm.expectRevert("wrong member runtime");
        this.deploy(KEY);
        vm.etch(Deployment.predictCode(), hex"00");
        vm.expectRevert("wrong implementation");
        this.shared();
        vm.etch(Deployment.initialProfile().adapter, hex"00");
        vm.expectRevert("wrong verifier or adapter");
        this.shared();
        vm.etch(Create2.DEPLOYER, hex"00");
        vm.expectRevert("wrong CREATE2 proxy");
        this.shared();
    }
}
