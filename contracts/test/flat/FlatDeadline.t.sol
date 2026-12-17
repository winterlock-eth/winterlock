// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {Profile, Profiles} from "../../src/flat/Profiles.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {DirectOwner} from "./DirectOwner.sol";
import {TestProfile} from "./FlatOwner.t.sol";

/// Every management statement carries a signed deadline. A statement from a transaction
/// that reverted, was dropped or was withheld cannot land after that second.
contract FlatDeadlineTest is Test {
    using Profiles for Profile;

    FlatSafeOwner owner;
    Profile p;
    Profile q;
    uint128 constant DEVICE = 1 << 64;
    uint128 constant BACKUP = 2 << 64;
    address constant SAFE = address(567);
    uint64 constant HOUR = 3600;

    function setUp() public {
        vm.warp(1_800_000_000);
        address adapter = address(new TestProfile());
        p = Profile(adapter, adapter.codehash, address(0), 0, "A", false);
        q = Profile(adapter, adapter.codehash, address(0), 0, "B", false);
        owner = new DirectOwner(p, "manager");
    }

    function sig(bytes32 material, bytes32 digest) internal pure returns (bytes memory) {
        return abi.encode(keccak256(abi.encode(material, digest, uint64(0))));
    }

    function soon() internal view returns (uint64) {
        return uint64(block.timestamp) + HOUR;
    }

    function configure(Profile memory profile, bool enable, uint64 deadline) internal {
        bytes memory proof = sig("manager", owner.configureDigest(0, profile.id(), enable, deadline));
        owner.configure(0, profile, enable, FlatOwner.Signed(deadline, proof), 0);
    }

    function grant(uint128 target, FlatOwner.Key memory next, uint64 deadline)
        internal
        view
        returns (FlatOwner.Signed memory s, bytes memory possession)
    {
        s = FlatOwner.Signed(deadline, sig("manager", owner.editDigest(0, target, next, false, deadline)));
        possession = sig(next.material, owner.editDigest(0, target, next, true, deadline));
    }

    function device(bytes32 material) internal view returns (FlatOwner.Key memory) {
        return FlatOwner.Key(p.id(), material, SAFE, 0, 0, 2 | 4 | 8 | 16);
    }

    function test_deadline_is_inclusive_and_then_expires() public {
        uint64 deadline = soon();
        bytes memory proof = sig("manager", owner.configureDigest(0, q.id(), true, deadline));
        uint256 snap = vm.snapshotState();
        vm.warp(deadline);
        owner.configure(0, q, true, FlatOwner.Signed(deadline, proof), 0);
        assertTrue(owner.active(q.id()));
        vm.revertToState(snap);
        vm.warp(uint256(deadline) + 1);
        vm.expectRevert(FlatOwner.Expired.selector);
        owner.configure(0, q, true, FlatOwner.Signed(deadline, proof), 0);
    }

    function test_deadline_is_signed() public {
        uint64 deadline = soon();
        bytes memory proof = sig("manager", owner.configureDigest(0, q.id(), true, deadline));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.configure(0, q, true, FlatOwner.Signed(deadline + 1, proof), 0);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.configure(0, q, true, FlatOwner.Signed(deadline - 1, proof), 0);
    }

    function test_edit_expires_and_possession_signs_the_same_deadline() public {
        FlatOwner.Key memory next = device("phone");
        uint64 deadline = soon();
        (FlatOwner.Signed memory s, bytes memory possession) = grant(DEVICE, next, deadline);
        bytes memory other = sig(next.material, owner.editDigest(0, DEVICE, next, true, deadline + 1));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, DEVICE, next, s, other, 0);
        uint256 snap = vm.snapshotState();
        owner.edit(0, DEVICE, next, s, possession, 0);
        assertEq(owner.rowAt(DEVICE).key.material, bytes32("phone"));
        vm.revertToState(snap);
        vm.warp(uint256(deadline) + 1);
        vm.expectRevert(FlatOwner.Expired.selector);
        owner.edit(0, DEVICE, next, s, possession, 0);
    }

    function test_group_retirement_expires() public {
        (FlatOwner.Signed memory s, bytes memory possession) = grant(DEVICE, device("phone"), soon());
        owner.edit(0, DEVICE, device("phone"), s, possession, 0);
        uint64 deadline = soon();
        bytes memory proof = sig("manager", owner.retireDigest(0, 1, deadline));
        vm.warp(uint256(deadline) + 1);
        vm.expectRevert(FlatOwner.Expired.selector);
        owner.retireGroup(0, 1, FlatOwner.Signed(deadline, proof), 0);
        assertEq(owner.rowAt(DEVICE).key.material, bytes32("phone"));
    }

    /// A release signed in advance stays valid while the successor's consent expires.
    function test_release_and_acceptance_expire_separately() public {
        FlatOwner.Plan memory next = FlatOwner.Plan(2, 0, p.id(), "successor");
        uint64 far = type(uint64).max;
        FlatOwner.Signed memory release = FlatOwner.Signed(far, sig("manager", owner.resetDigest(0, next, false, far)));
        uint64 deadline = soon();
        FlatOwner.Signed memory acceptance =
            FlatOwner.Signed(deadline, sig("successor", owner.resetDigest(0, next, true, deadline)));
        vm.warp(uint256(deadline) + 1);
        vm.expectRevert(FlatOwner.Expired.selector);
        owner.reset(0, next, release, acceptance);
        assertEq(owner.era(), 1);
        deadline = soon();
        acceptance = FlatOwner.Signed(deadline, sig("successor", owner.resetDigest(0, next, true, deadline)));
        owner.reset(0, next, release, acceptance);
        assertEq(owner.era(), 2);
        assertEq(owner.rowAt(0).key.material, bytes32("successor"));
    }

    function test_expired_release_blocks_reset() public {
        FlatOwner.Plan memory next = FlatOwner.Plan(2, 0, p.id(), "successor");
        uint64 deadline = soon();
        FlatOwner.Signed memory release =
            FlatOwner.Signed(deadline, sig("manager", owner.resetDigest(0, next, false, deadline)));
        FlatOwner.Signed memory acceptance =
            FlatOwner.Signed(type(uint64).max, sig("successor", owner.resetDigest(0, next, true, type(uint64).max)));
        vm.warp(uint256(deadline) + 1);
        vm.expectRevert(FlatOwner.Expired.selector);
        owner.reset(0, next, release, acceptance);
    }

    /// The case from the audit (O1): a retirement of the manager's own profile reverts
    /// because no manager would survive. Once a backup manager exists, the same statement
    /// could land, but only until its deadline.
    function test_reverted_retirement_cannot_land_after_its_deadline() public {
        uint64 deadline = soon();
        bytes memory proof = sig("manager", owner.configureDigest(0, p.id(), false, deadline));
        vm.expectRevert(FlatOwner.NoManager.selector);
        owner.configure(0, p, false, FlatOwner.Signed(deadline, proof), 0);

        configure(q, true, soon());
        FlatOwner.Key memory backup = FlatOwner.Key(q.id(), "backup", address(0), 0, 0, 1 | 2);
        (FlatOwner.Signed memory s, bytes memory possession) = grant(BACKUP, backup, soon());
        owner.edit(0, BACKUP, backup, s, possession, 0);

        uint256 snap = vm.snapshotState();
        owner.configure(0, p, false, FlatOwner.Signed(deadline, proof), BACKUP);
        assertTrue(owner.retired(p.id()));
        vm.revertToState(snap);

        vm.warp(uint256(deadline) + 1);
        vm.expectRevert(FlatOwner.Expired.selector);
        owner.configure(0, p, false, FlatOwner.Signed(deadline, proof), BACKUP);
        assertFalse(owner.retired(p.id()));
    }

    function testFuzz_expired_statements_never_land(uint64 deadline, uint64 late) public {
        deadline = uint64(bound(deadline, block.timestamp, type(uint64).max - 1));
        late = uint64(bound(late, uint256(deadline) + 1, type(uint64).max));
        bytes memory proof = sig("manager", owner.configureDigest(0, q.id(), true, deadline));
        vm.warp(late);
        vm.expectRevert(FlatOwner.Expired.selector);
        owner.configure(0, q, true, FlatOwner.Signed(deadline, proof), 0);
    }
}
