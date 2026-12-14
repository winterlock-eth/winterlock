// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test, stdError} from "forge-std/Test.sol";
import {TestProfile} from "./FlatOwner.t.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {FlatMember} from "../../src/flat/FlatMember.sol";
import {Profile, Profiles} from "../../src/flat/Profiles.sol";

/// Exercise the proved runtime pair with a symbolic profile. These tests
/// check storage and rollback, without assuming real cryptographic proofs.
contract FlatRetireTest is Test {
    using Profiles for Profile;
    FlatSafeOwner member;
    address implementation;
    Profile profile;

    function setUp() public {
        string memory manifest = vm.readFile("flat-owner.json");
        implementation = vm.parseJsonAddress(manifest, ".contracts.FlatSafeOwner.address");
        vm.etch(implementation, vm.getDeployedCode("FlatSafeOwner.sol:FlatSafeOwner"));
        assertEq(implementation.codehash, vm.parseJsonBytes32(manifest, ".contracts.FlatSafeOwner.runtimeKeccak256"));
        address adapter = address(new TestProfile());
        profile = Profile(adapter, adapter.codehash, address(0), 0, "test", false);
        member = FlatSafeOwner(address(new FlatMember(implementation, profile, "manager")));
        assertEq(address(member).codehash, vm.parseJsonBytes32(manifest, ".member.runtimeKeccak256"));
    }

    function sig(bytes32 key, bytes32 digest) private pure returns (bytes memory) {
        return abi.encode(keccak256(abi.encode(key, digest, uint64(0))));
    }

    function install(uint128 row) private {
        FlatOwner.Key memory k = FlatOwner.Key(profile.id(), "device", address(123), 0, 0, 8);
        bytes memory grant = sig("manager", member.editDigest(0, row, k, false));
        member.edit(0, row, k, grant, sig("device", member.editDigest(0, row, k, true)), 0);
    }

    function headSlot(uint64 group) private pure returns (bytes32) {
        return keccak256(abi.encode(group, keccak256(abi.encode(uint64(1), uint256(2)))));
    }

    function following(bytes32 slot) private pure returns (bytes32) {
        unchecked {
            return bytes32(uint256(slot) + 1);
        }
    }

    function testFuzz_retireHead(uint64 group, uint64 epoch, uint64 writes, uint128 padding, uint64 id) public {
        vm.assume(group != 0 && epoch != type(uint64).max);
        uint128 row = uint128(group) << 64 | id;
        bytes32 slot = headSlot(group);
        bytes32 packed = following(slot);
        // Exercise arbitrary prior epochs and high padding, including the last valid increment.
        vm.store(address(member), packed, bytes32(uint256(epoch)));
        install(row);
        vm.store(address(member), packed, bytes32(uint256(padding) << 128 | uint256(writes) << 64 | epoch));
        assertNotEq(member.rowAt(row).stamp, 0);
        bytes32 manager = member.rowAt(0).stamp;
        bytes32 tag = bytes32(uint256(keccak256(abi.encode(row, uint256(3)))) + 4);
        bytes32 beforeTag = vm.load(address(member), tag);
        retireAndCheckWrites(group, slot, packed);
        assertEq(vm.load(address(member), slot), 0);
        assertEq(vm.load(address(member), packed), bytes32(uint256(padding) << 128 | uint256(epoch + 1)));
        assertEq(vm.load(address(member), tag), beforeTag);
        assertEq(member.rowAt(row).stamp, 0);
        assertEq(member.rowAt(0).stamp, manager);
    }

    function retireAndCheckWrites(uint64 group, bytes32 slot, bytes32 packed) private {
        bytes memory proof = sig("manager", member.retireDigest(0, group));

        vm.record();
        member.retireGroup(0, group, proof, 0);
        (, bytes32[] memory touched) = vm.accesses(address(member));
        assertEq(touched.length, 3);
        assertEq(touched[0], packed);
        assertEq(touched[1], slot);
        assertEq(touched[2], packed);
        (, bytes32[] memory direct) = vm.accesses(implementation);
        assertEq(direct.length, 0);
    }

    function test_retireAtEpochLimit() public {
        bytes32 slot = following(headSlot(1));
        vm.store(address(member), slot, bytes32(uint256(type(uint64).max - 1)));
        member.retireGroup(0, 1, sig("manager", member.retireDigest(0, 1)), 0);
        bytes memory again = sig("manager", member.retireDigest(0, 1));
        vm.expectRevert(stdError.arithmeticError);
        member.retireGroup(0, 1, again, 0);
        assertEq(vm.load(address(member), slot), bytes32(uint256(type(uint64).max)));
    }

    function test_failedSurvivorRollsBackHead() public {
        uint128 row = 1 << 64;
        install(row);
        bytes32 stamp = member.rowAt(row).stamp;
        bytes32 slot = headSlot(1);
        bytes32 digest = vm.load(address(member), slot);
        bytes32 counters = vm.load(address(member), following(slot));
        bytes memory proof = sig("manager", member.retireDigest(0, 1));
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.retireGroup(0, 1, proof, row);
        assertEq(vm.load(address(member), slot), digest);
        assertEq(vm.load(address(member), following(slot)), counters);
        assertEq(member.rowAt(row).stamp, stamp);
        member.retireGroup(0, 1, proof, 0);
        assertEq(member.rowAt(row).stamp, 0);
    }
}
