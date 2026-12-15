// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test, Vm} from "forge-std/Test.sol";
import {Profile, Profiles, LeanSphincsProfile} from "../../src/flat/Profiles.sol";
import {LeanSphincsFVerifier} from "../../src/LeanSphincsFVerifier.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {FlatMember, FLAT_SAFE_OWNER_RUNTIME} from "../../src/flat/FlatMember.sol";
import {FlatOwnerDeployment as Deployment} from "../../script/DeployFlatOwner.s.sol";

/// The leanSPHINCS-f profile is served from code, and a member's creation code
/// names the implementation's runtime by its hash.
contract FlatBuiltinTest is Test {
    using Profiles for Profile;

    function placeBuiltin() internal returns (Profile memory b) {
        b = Profiles.leanSphincsF();
        vm.etch(b.adapter, address(new LeanSphincsProfile()).code);
        vm.etch(b.dependency, address(new LeanSphincsFVerifier()).code);
        assertTrue(b.present());
    }

    function test_constants_match_the_build_and_the_manifest() public view {
        Profile memory b = Profiles.leanSphincsF();
        assertEq(Profiles.LEAN_SPHINCS_F, b.id());
        assertEq(keccak256(abi.encode(b)), keccak256(abi.encode(Deployment.initialProfile())));
        string memory manifest = vm.readFile("flat-owner.json");
        assertEq(Profiles.LEAN_SPHINCS_F, vm.parseJsonBytes32(manifest, ".profiles.leanSphincsF.id"));
        assertEq(b.adapter, vm.parseJsonAddress(manifest, ".profiles.leanSphincsF.adapter"));
        assertEq(b.runtime, vm.parseJsonBytes32(manifest, ".profiles.leanSphincsF.runtime"));
        assertEq(b.dependency, vm.parseJsonAddress(manifest, ".profiles.leanSphincsF.dependency"));
        assertEq(b.dependencyRuntime, vm.parseJsonBytes32(manifest, ".profiles.leanSphincsF.dependencyRuntime"));
        assertEq(b.parameters, vm.parseJsonBytes32(manifest, ".profiles.leanSphincsF.parameters"));
        assertEq(b.oneTime, vm.parseJsonBool(manifest, ".profiles.leanSphincsF.oneTime"));
        assertEq(b.runtime, keccak256(type(LeanSphincsProfile).runtimeCode));
        assertEq(b.dependencyRuntime, keccak256(type(LeanSphincsFVerifier).runtimeCode));
        assertEq(FLAT_SAFE_OWNER_RUNTIME, keccak256(type(FlatSafeOwner).runtimeCode));
        assertEq(FLAT_SAFE_OWNER_RUNTIME, vm.parseJsonBytes32(manifest, ".contracts.FlatSafeOwner.runtimeKeccak256"));
    }

    function written(address account) internal returns (uint256 count) {
        (, bytes32[] memory writes) = vm.accesses(account);
        for (uint256 i; i < writes.length; ++i) {
            bool seen;
            for (uint256 j; j < i; ++j) {
                if (writes[j] == writes[i]) seen = true;
            }
            if (!seen && vm.load(account, writes[i]) != 0) count++;
        }
    }

    function test_member_does_not_store_the_builtin_profile() public {
        Profile memory b = placeBuiltin();
        address implementation = address(new FlatSafeOwner(b, "placeholder"));
        assertEq(implementation.codehash, FLAT_SAFE_OWNER_RUNTIME);

        vm.record();
        FlatSafeOwner member = FlatSafeOwner(address(new FlatMember(implementation, b, "manager")));
        uint256 builtin = written(address(member));

        // The same adapter and verifier at other addresses form an ordinary profile.
        address adapter = address(new LeanSphincsProfile());
        address verifier = address(new LeanSphincsFVerifier());
        Profile memory copy = Profile(adapter, b.runtime, verifier, b.dependencyRuntime, 0, false);
        vm.record();
        FlatSafeOwner other = FlatSafeOwner(address(new FlatMember(implementation, copy, "manager")));
        uint256 stored = written(address(other));

        assertEq(stored, builtin + 4, "adapter, runtime, dependency and its runtime");
        assertEq(builtin, 11);
        assertTrue(member.active(Profiles.LEAN_SPHINCS_F));
        assertEq(keccak256(abi.encode(member.profileOf(Profiles.LEAN_SPHINCS_F))), keccak256(abi.encode(b)));
        assertEq(keccak256(abi.encode(other.profileOf(copy.id()))), keccak256(abi.encode(copy)));
    }

    function test_builtin_is_inactive_when_its_code_is_missing() public {
        Profile memory b = placeBuiltin();
        FlatSafeOwner owner = new FlatSafeOwner(b, "manager");
        assertTrue(owner.active(Profiles.LEAN_SPHINCS_F));
        vm.etch(b.dependency, hex"00");
        assertFalse(owner.active(Profiles.LEAN_SPHINCS_F));
    }

    function test_member_refuses_another_implementation() public {
        Profile memory b = placeBuiltin();
        vm.expectRevert();
        new FlatMember(b.adapter, b, "manager");
    }

    function test_member_creation_code_is_small() public pure {
        bytes memory init =
            bytes.concat(type(FlatMember).creationCode, abi.encode(address(1), Profiles.leanSphincsF(), bytes32("m")));
        assertLt(init.length, 3_600);
    }
}
