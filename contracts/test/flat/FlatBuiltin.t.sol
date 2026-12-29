// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {
    Profile,
    Profiles,
    LeanSphincsProfile,
    LeanSphincsOriginalProfile,
    D6Profile
} from "../../src/flat/Profiles.sol";
import {LeanSphincsFVerifier} from "../../src/LeanSphincsFVerifier.sol";
import {WotsVerifierD6} from "../../src/WotsVerifierD6.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {FlatMember, FLAT_SAFE_OWNER_RUNTIME} from "../../src/flat/FlatMember.sol";
import {FlatOwnerDeployment as Deployment} from "../../script/DeployFlatOwner.s.sol";
import {LeanSphincs160Profile} from "../../src/flat/LeanSphincs160Profile.sol";
import {LeanSphincs160Deployment} from "../../script/DeployLeanSphincs160.s.sol";
import {DirectOwner} from "./DirectOwner.sol";

/// The four built-in profiles are served from code, and a member's creation code
/// names the implementation's runtime by its hash.
contract FlatBuiltinTest is Test {
    using Profiles for Profile;

    function placeBuiltin() internal returns (Profile memory b) {
        b = Profiles.leanSphincsF();
        vm.etch(b.adapter, address(new LeanSphincsProfile()).code);
        vm.etch(b.dependency, address(new LeanSphincsFVerifier()).code);
        assertTrue(b.present());
    }

    function matchManifest(string memory manifest, string memory name, Profile memory b, bytes32 id) internal pure {
        string memory path = string.concat(".profiles.", name);
        assertEq(id, b.id());
        assertEq(id, vm.parseJsonBytes32(manifest, string.concat(path, ".id")));
        assertEq(b.adapter, vm.parseJsonAddress(manifest, string.concat(path, ".adapter")));
        assertEq(b.runtime, vm.parseJsonBytes32(manifest, string.concat(path, ".runtime")));
        assertEq(b.dependency, vm.parseJsonAddress(manifest, string.concat(path, ".dependency")));
        assertEq(b.dependencyRuntime, vm.parseJsonBytes32(manifest, string.concat(path, ".dependencyRuntime")));
        assertEq(b.parameters, vm.parseJsonBytes32(manifest, string.concat(path, ".parameters")));
        assertEq(b.oneTime, vm.parseJsonBool(manifest, string.concat(path, ".oneTime")));
    }

    /// The adapter and the verifier are the manifest's contracts of these names.
    function matchContracts(string memory manifest, Profile memory b, string memory adapter, string memory verifier)
        internal
        pure
    {
        string memory a = string.concat(".contracts.", adapter);
        string memory v = string.concat(".contracts.", verifier);
        assertEq(b.adapter, vm.parseJsonAddress(manifest, string.concat(a, ".address")));
        assertEq(b.runtime, vm.parseJsonBytes32(manifest, string.concat(a, ".runtimeKeccak256")));
        assertEq(b.dependency, vm.parseJsonAddress(manifest, string.concat(v, ".address")));
        assertEq(b.dependencyRuntime, vm.parseJsonBytes32(manifest, string.concat(v, ".runtimeKeccak256")));
    }

    function test_constants_match_the_build_and_the_manifest() public view {
        string memory manifest = vm.readFile("flat-owner.json");
        Profile memory f = Profiles.leanSphincsF();
        Profile memory original = Profiles.leanSphincsOriginal();
        Profile memory d6 = Profiles.d6();
        matchManifest(manifest, "leanSphincsF", f, Profiles.LEAN_SPHINCS_F);
        matchManifest(manifest, "leanSphincsOriginal", original, Profiles.LEAN_SPHINCS_ORIGINAL);
        matchManifest(manifest, "d6", d6, Profiles.D6);
        matchContracts(manifest, f, "LeanSphincsProfile", "LeanSphincsFVerifier");
        matchContracts(manifest, original, "LeanSphincsOriginalProfile", "LeanSphincsAsm");
        matchContracts(manifest, d6, "D6Profile", "WotsVerifierD6");
        assertEq(keccak256(abi.encode(f)), keccak256(abi.encode(Deployment.initialProfile())));
        assertEq(keccak256(abi.encode(original)), keccak256(abi.encode(Deployment.originalProfile())));
        assertEq(keccak256(abi.encode(d6)), keccak256(abi.encode(Deployment.treeProfile())));
        // The experimental type has a listing of its own (LeanSphincs160Deployment.t.sol checks it).
        Profile memory l160 = Profiles.leanSphincs160();
        string memory listing = vm.readFile("flat-leansphincs-160.json");
        assertEq(l160.id(), Profiles.LEAN_SPHINCS_160);
        assertEq(vm.parseJsonBytes32(listing, ".profile.id"), Profiles.LEAN_SPHINCS_160);
        assertEq(keccak256(abi.encode(l160)), keccak256(abi.encode(LeanSphincs160Deployment.profile())));
        assertEq(l160.runtime, keccak256(type(LeanSphincs160Profile).runtimeCode));
        assertEq(f.runtime, keccak256(type(LeanSphincsProfile).runtimeCode));
        assertEq(f.dependencyRuntime, keccak256(type(LeanSphincsFVerifier).runtimeCode));
        assertEq(original.runtime, keccak256(type(LeanSphincsOriginalProfile).runtimeCode));
        assertEq(original.dependencyRuntime, keccak256(vm.getDeployedCode("LeanSphincsAsm.sol:LeanSphincsAsm")));
        assertEq(d6.runtime, keccak256(type(D6Profile).runtimeCode));
        assertEq(d6.dependencyRuntime, keccak256(type(WotsVerifierD6).runtimeCode));
        assertEq(FLAT_SAFE_OWNER_RUNTIME, keccak256(type(FlatSafeOwner).runtimeCode));
        assertEq(FLAT_SAFE_OWNER_RUNTIME, vm.parseJsonBytes32(manifest, ".contracts.FlatSafeOwner.runtimeKeccak256"));
    }

    function test_builtin_codes_round_trip() public pure {
        bytes32[4] memory ids =
            [Profiles.LEAN_SPHINCS_F, Profiles.LEAN_SPHINCS_ORIGINAL, Profiles.D6, Profiles.LEAN_SPHINCS_160];
        for (uint8 code = 1; code <= 4; ++code) {
            bytes32 id = ids[code - 1];
            assertEq(Profiles.builtin(id), code);
            assertEq(Profiles.builtinId(code), id);
            assertEq(Profiles.builtinProfile(code).id(), id);
        }
        assertEq(Profiles.builtin(0), 0);
        assertEq(Profiles.builtin(keccak256("another profile")), 0);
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

    function test_member_creation_writes_one_slot() public {
        Profile memory b = placeBuiltin();
        address implementation = address(new FlatSafeOwner());
        assertEq(implementation.codehash, FLAT_SAFE_OWNER_RUNTIME);

        vm.record();
        FlatSafeOwner member = FlatSafeOwner(address(new FlatMember(implementation, "manager")));
        (, bytes32[] memory writes) = vm.accesses(address(member));
        assertEq(written(address(member)), 1);
        for (uint256 i; i < writes.length; ++i) {
            assertEq(writes[i], 0, "only the creation time");
        }
        assertEq(vm.load(address(member), 0), bytes32(uint256(block.timestamp) << 64));
        assertTrue(member.active(Profiles.LEAN_SPHINCS_F));
        assertEq(keccak256(abi.encode(member.profileOf(Profiles.LEAN_SPHINCS_F))), keccak256(abi.encode(b)));
    }

    /// A direct test owner can start with any profile. The same adapter and verifier at
    /// other addresses form an ordinary profile, which the owner keeps in storage.
    function test_direct_owner_does_not_store_the_builtin_profile() public {
        Profile memory b = placeBuiltin();
        vm.record();
        FlatSafeOwner owner = new DirectOwner(b, "manager");
        uint256 builtin = written(address(owner));

        address adapter = address(new LeanSphincsProfile());
        address verifier = address(new LeanSphincsFVerifier());
        Profile memory copy = Profile(adapter, b.runtime, verifier, b.dependencyRuntime, 0, false);
        vm.record();
        FlatSafeOwner other = new DirectOwner(copy, "manager");
        uint256 stored = written(address(other));

        assertEq(stored, builtin + 4, "adapter, runtime, dependency and its runtime");
        assertEq(builtin, 3, "creation time and the test owner's two genesis words");
        assertEq(keccak256(abi.encode(other.profileOf(copy.id()))), keccak256(abi.encode(copy)));
    }

    function test_builtin_is_inactive_when_its_code_is_missing() public {
        Profile memory b = placeBuiltin();
        FlatSafeOwner owner = FlatSafeOwner(address(new FlatMember(address(new FlatSafeOwner()), "manager")));
        assertTrue(owner.active(Profiles.LEAN_SPHINCS_F));
        vm.etch(b.dependency, hex"00");
        assertFalse(owner.active(Profiles.LEAN_SPHINCS_F));
    }

    /// An external call, so that each expected revert ends only this creation.
    /// After a revert expected of a plain `new`, Forge ends the whole test.
    function create(address implementation, bytes32 material) external returns (FlatSafeOwner) {
        return FlatSafeOwner(address(new FlatMember(implementation, material)));
    }

    function test_member_creation_requires_the_builtin_verifier_and_a_key() public {
        Profile memory b = placeBuiltin();
        address implementation = address(new FlatSafeOwner());
        vm.expectRevert(FlatOwner.InvalidKey.selector);
        this.create(implementation, 0);
        bytes memory verifier = b.dependency.code;
        vm.etch(b.dependency, hex"00");
        vm.expectRevert(FlatOwner.InvalidKey.selector);
        this.create(implementation, "manager");
        // Owners never call a built-in adapter, so a member does not need it.
        vm.etch(b.dependency, verifier);
        vm.etch(b.adapter, "");
        assertTrue(this.create(implementation, "manager").active(Profiles.LEAN_SPHINCS_F));
    }

    function test_member_refuses_another_implementation() public {
        Profile memory b = placeBuiltin();
        vm.expectRevert(FlatOwner.InvalidKey.selector);
        this.create(b.adapter, "manager");
        // A direct owner's runtime is not the implementation's either.
        address direct = address(new DirectOwner(b, "manager"));
        vm.expectRevert(FlatOwner.InvalidKey.selector);
        this.create(direct, "manager");
        assertEq(address(this.create(address(new FlatSafeOwner()), "manager")).code.length, 77);
    }

    function test_member_creation_code_is_small() public pure {
        bytes memory init = bytes.concat(type(FlatMember).creationCode, abi.encode(address(1), bytes32("m")));
        assertLt(init.length, 3_600);
    }
}
