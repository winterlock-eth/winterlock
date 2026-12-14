// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;
import {RecoveryBase, FlatOwner, Profiles, Profile, console} from "./Quorum.sol";

contract NoticeTest is RecoveryBase {
    using Profiles for Profile;

    function setUp() public override {
        super.setUp();
        owner.protect(0, G, normal.id(), sign(0, owner.protectDigest(0, G, normal.id())));
        console.log("protect gas", vm.lastCallGas().gasTotalUsed);
    }

    function request() private returns (bytes memory finish) {
        bytes memory begin = sign(0, owner.removalDigest(0));
        owner.removeProtection(0, begin);
        assertEq(owner.removableAt(), block.timestamp + 7 days);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.removeProtection(0, begin);
        return sign(0, owner.removalDigest(0));
    }

    function test_manager_cannot_disable_the_route() public {
        FlatOwner.Key memory blank;
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.edit(0, G, blank, "", "", 0);
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.edit(0, G + 1, blank, "", "", 0);
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.retireGroup(0, 1, "", 0);
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.reset(0, next, "", "");
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.protect(0, G, next.profile, "");
        bytes memory ban = sign(0, owner.configureDigest(0, recovery.id(), false));
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.configure(0, recovery, false, ban, 0);
        ban = sign(0, owner.configureDigest(0, normal.id(), false));
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.configure(0, normal, false, ban, 0);
        FlatOwner.Plan memory other = next;
        other.profile = recovery.id();
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.reset(G, other, "", "");
    }

    function test_another_recovery_group_cannot_displace_guardians() public {
        uint128 other = 2 << 64;
        FlatOwner.Key memory k = FlatOwner.Key(normal.id(), next.material, address(0), 0, 0, owner.RECOVER());
        owner.edit(
            0, other, k, sign(0, owner.editDigest(0, other, k, false)), sign(4, owner.editDigest(0, other, k, true)), 0
        );
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.reset(other, next, "", "");
    }

    function test_presigned_recovery_survives_management_and_notice() public {
        (bytes memory release, bytes memory accept) = recoveryProofs();
        bytes memory finish = request();
        FlatOwner.Key memory device = FlatOwner.Key(normal.id(), next.material, address(0), 0, 0, 8);
        owner.edit(
            0,
            1,
            device,
            sign(0, owner.editDigest(0, 1, device, false)),
            sign(4, owner.editDigest(0, 1, device, true)),
            0
        );
        // Management and therefore spending authority continue throughout notice.
        assertEq(owner.rowAt(1).key.rights, 8);
        vm.warp(owner.removableAt() - 1);
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.removeProtection(0, finish);
        owner.reset(G, next, release, accept);
        assertEq(owner.destination(), 0);
        assertEq(owner.removableAt(), 0);
        assertEq(owner.rowAt(1).stamp, 0);
        assertEq(owner.rowAt(0).key.material, next.material);
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.removeProtection(0, finish);
    }

    function test_lost_guardians_can_be_removed_at_deadline() public {
        (bytes memory release, bytes memory accept) = recoveryProofs();
        bytes memory finish = request();
        vm.warp(owner.removableAt());
        owner.removeProtection(0, finish);
        assertEq(owner.destination(), 0);
        assertEq(owner.rowAt(G).stamp, 0);
        vm.expectRevert(FlatOwner.NoManager.selector);
        owner.reset(G, next, release, accept);
    }

    function test_expired_notice_requires_new_wait() public {
        bytes memory finish = request();
        vm.warp(uint256(owner.removableAt()) + owner.WINDOW());
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.removeProtection(0, finish);
        request();
        assertEq(owner.destination(), normal.id());
    }

    function test_notice_blocks_urgent_retirement_even_after_migration() public {
        migrateManager();
        bytes memory ban = sign(5, owner.configureDigest(0, normal.id(), false));
        vm.expectRevert(FlatOwner.Protected.selector);
        owner.configure(0, normal, false, ban, 0);
        owner.removeProtection(0, sign(5, owner.removalDigest(0)));
        vm.warp(owner.removableAt());
        owner.removeProtection(0, sign(5, owner.removalDigest(0)));
        owner.configure(0, normal, false, ban, 0);
        assertTrue(owner.retired(normal.id()));
    }
}
