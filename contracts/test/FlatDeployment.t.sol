// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {Create2Deployment as Create2} from "../script/Create2Deployment.sol";
import {AdminOwnerDeployment as Verifiers} from "../script/DeployAdminOwner.s.sol";
import {DeployFlatOwner, FlatOwnerDeployment as Deployment} from "../script/DeployFlatOwner.s.sol";
import {FlatOwner} from "../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../src/flat/FlatSafeOwner.sol";
import {Profile, Profiles} from "../src/flat/Profiles.sol";

contract FlatDeploymentTest is Test {
    using Profiles for Profile;
    bytes32 constant KEY = keccak256("flat deployment test key");

    function setUp() public {
        vm.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
    }

    function _contract(string memory json, string memory name, address expected, bytes32 salt, bytes32 runtime)
        private
        pure
    {
        string memory path = string.concat(".contracts.", name);
        assertEq(vm.parseJsonAddress(json, string.concat(path, ".address")), expected);
        assertEq(vm.parseJsonBytes32(json, string.concat(path, ".salt")), salt);
        assertEq(vm.parseJsonBytes32(json, string.concat(path, ".runtimeKeccak256")), runtime);
    }

    function _profile(string memory json, string memory path, Profile memory profile) private pure {
        assertEq(vm.parseJsonBytes32(json, string.concat(path, ".id")), profile.id());
        assertEq(vm.parseJsonAddress(json, string.concat(path, ".adapter")), profile.adapter);
        assertEq(vm.parseJsonBytes32(json, string.concat(path, ".runtime")), profile.runtime);
        assertEq(vm.parseJsonAddress(json, string.concat(path, ".dependency")), profile.dependency);
        assertEq(vm.parseJsonBytes32(json, string.concat(path, ".dependencyRuntime")), profile.dependencyRuntime);
        assertEq(vm.parseJsonBytes32(json, string.concat(path, ".parameters")), profile.parameters);
        assertEq(vm.parseJsonBool(json, string.concat(path, ".oneTime")), profile.oneTime);
    }

    function test_manifest_matches_compiler_and_predictions() public view {
        string memory json = vm.readFile("flat-owner.json");
        assertEq(vm.parseJsonAddress(json, ".deployer"), Create2.DEPLOYER);
        assertEq(vm.parseJsonBytes32(json, ".deployerRuntimeKeccak256"), keccak256(Create2.DEPLOYER_CODE));
        assertEq(vm.parseJsonBytes32(json, ".implementationMaterial"), Deployment.PLACEHOLDER);
        Profile memory first = Deployment.initialProfile();
        Profile memory original = Deployment.originalProfile();
        Profile memory tree = Deployment.treeProfile();
        _profile(json, ".profiles.leanSphincsF", first);
        _profile(json, ".profiles.leanSphincsOriginal", original);
        _profile(json, ".profiles.d6", tree);
        _contract(json, "LeanSphincsProfile", first.adapter, Deployment.LEAN_SALT, first.runtime);
        _contract(json, "LeanSphincsOriginalProfile", original.adapter, Deployment.ORIGINAL_SALT, original.runtime);
        _contract(json, "D6Profile", tree.adapter, Deployment.D6_SALT, tree.runtime);
        _contract(
            json, "LeanSphincsFVerifier", first.dependency, Verifiers.KEY_VERIFIER_F_SALT, first.dependencyRuntime
        );
        _contract(
            json, "LeanSphincsAsm", original.dependency, Deployment.ORIGINAL_VERIFIER_SALT, original.dependencyRuntime
        );
        _contract(json, "WotsVerifierD6", tree.dependency, Verifiers.WOTS_D6_SALT, tree.dependencyRuntime);
        _contract(json, "FlatSafeOwner", Deployment.predictCode(), Deployment.CODE_SALT, Deployment.runtimeHash());
        assertEq(vm.parseJsonBytes32(json, ".member.salt"), Deployment.SALT);
        assertEq(vm.parseJsonBytes32(json, ".member.runtimeKeccak256"), keccak256(Deployment.memberRuntime()));
        assertEq(vm.parseJsonBytes(json, ".member.initCodePrefix"), Deployment.initCodePrefix());
        bytes32 example = vm.parseJsonBytes32(json, ".member.example.material");
        assertEq(vm.parseJsonAddress(json, ".member.example.address"), Deployment.predict(example));
    }

    function test_real_chains_blocked() public {
        string memory json = vm.readFile("flat-owner.json");
        assertEq(vm.parseJsonString(json, ".status"), "local-only");
        DeployFlatOwner script = new DeployFlatOwner();
        uint256[4] memory ids = [uint256(1), 10, 42161, 11155111];
        for (uint256 i; i < ids.length; ++i) {
            if (i < 3) {
                string memory path = string.concat(".chains.", vm.toString(ids[i]));
                assertFalse(vm.parseJsonBool(json, string.concat(path, ".deploy")));
                assertFalse(vm.parseJsonBool(json, string.concat(path, ".verified")));
            }
            vm.chainId(ids[i]);
            vm.expectRevert("local rehearsal only");
            script.run();
        }
    }

    function _install() private returns (bytes32) {
        address implementation = Deployment.deployShared();
        assertEq(implementation, Deployment.predictCode());
        assertEq(implementation.codehash, Deployment.runtimeHash());
        assertEq(FlatSafeOwner(implementation).rowAt(0).key.material, Deployment.PLACEHOLDER);
        assertTrue(Deployment.initialProfile().present());
        assertTrue(Deployment.originalProfile().present());
        assertTrue(Deployment.treeProfile().present());
        FlatSafeOwner member = Deployment.deploy(KEY);
        assertEq(address(member), Deployment.predict(KEY));
        assertNotEq(address(member), Deployment.predict(bytes32(uint256(1))));
        assertEq(address(member).code, Deployment.memberRuntime());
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
        bytes memory wrong = abi.encodePacked(hex"363d3d373d3d3d363d73", impostor, hex"5af43d82803e903d91602b57fd5bf3");
        assertEq(wrong.length, 45);
        assertNotEq(keccak256(wrong), keccak256(Deployment.memberRuntime()));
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
