// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;
import {RecoveryBase, FlatOwner, Profiles, Profile} from "./Quorum.sol";

contract FlatRecoveryTest is RecoveryBase {
    using Profiles for Profile;

    function test_quorum_does_not_count_as_surviving_manager() public {
        bytes memory proof = sign(0, owner.configureDigest(0, normal.id(), false));
        vm.expectRevert(FlatOwner.NoManager.selector);
        owner.configure(0, normal, false, proof, G);
        assertTrue(owner.active(normal.id()));
    }

    function test_manager_can_still_destroy_recovery() public {
        FlatOwner.Key memory blank;
        owner.edit(0, G, blank, sign(0, owner.editDigest(0, G, blank, false)), "", 0);
        assertEq(owner.rowAt(G).stamp, 0);
    }

    function test_sibling_write_invalidates_existing_release() public {
        (bytes memory release, bytes memory accept) = recoveryProofs();
        FlatOwner.Key memory sibling = FlatOwner.Key(normal.id(), next.material, address(0), 0, 0, 8);
        owner.edit(
            0,
            G + 1,
            sibling,
            sign(0, owner.editDigest(0, G + 1, sibling, false)),
            sign(4, owner.editDigest(0, G + 1, sibling, true)),
            0
        );
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.reset(G, next, release, accept);
    }

    function test_quorum_can_switch_to_replacement_after_retirement() public {
        bytes32 replacement = migrateManager();
        owner.configure(0, normal, false, sign(5, owner.configureDigest(0, normal.id(), false)), 0);
        next.profile = replacement;
        (bytes memory release, bytes memory accept) = recoveryProofs();
        owner.reset(G, next, release, accept);
        assertEq(owner.rowAt(0).key.profile, replacement);
        assertTrue(owner.retired(normal.id()));
    }
}
