// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {PERMISSIONS} from "./PermissionVectors.sol";
import {Test} from "forge-std/Test.sol";
import {Profile, Profiles, IFlatVerifier} from "../../src/flat/Profiles.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {DirectOwner} from "./DirectOwner.sol";
import {Registration, Role, Link} from "../../src/flat/Registration.sol";
import {DEADLINE, signed} from "./Signed.sol";

/// Deterministic symbolic oracle. No secrets. Real verifier tests live separately.
contract TestProfile is IFlatVerifier {
    function verify(address, bytes32, bytes32 key, bytes32 digest, uint64 index, uint8, bytes calldata proof)
        external
        pure
        returns (bool)
    {
        return proof.length == 32 && bytes32(proof) == keccak256(abi.encode(key, digest, index));
    }
}

contract FlatOwnerTest is Test {
    using Profiles for Profile;
    FlatSafeOwner owner;
    Profile p;
    Profile q;
    Profile tree;
    uint128 constant DEVICE = 1 << 64;
    uint128 constant TREE = DEVICE + 1;
    address constant SAFE = address(567);

    function setUp() public {
        address adapter = address(new TestProfile());
        p = Profile(adapter, adapter.codehash, address(0), 0, "A", false);
        q = Profile(adapter, adapter.codehash, address(0), 0, "B", false);
        tree = Profile(adapter, adapter.codehash, address(0), 0, "C", true);
        owner = new DirectOwner(p, "manager");
    }

    function sig(bytes32 material, bytes32 digest) internal pure returns (bytes memory) {
        return abi.encode(keccak256(abi.encode(material, digest, uint64(0))));
    }

    function configure(Profile memory profile, bool enable) internal {
        bytes memory proof = sig(owner.rowAt(0).key.material, owner.configureDigest(0, profile.id(), enable, DEADLINE));
        owner.configure(0, profile, enable, signed(proof), 0);
    }

    function key(bytes32 material) internal view returns (FlatOwner.Key memory) {
        return FlatOwner.Key(p.id(), material, SAFE, 0, 0, 2 | 4 | 8 | 16);
    }

    function issue() internal view returns (FlatOwner.Key memory) {
        return FlatOwner.Key(tree.id(), "tree", SAFE, 1, 3, 8);
    }

    function proofs(uint128 signer, uint128 target, FlatOwner.Key memory next)
        internal
        view
        returns (bytes memory grant, bytes memory accept)
    {
        grant = sig(owner.rowAt(signer).key.material, owner.editDigest(signer, target, next, false, DEADLINE));
        if (next.height == 0 && next.profile != 0) {
            accept = sig(next.material, owner.editDigest(signer, target, next, true, DEADLINE));
        }
    }

    function edit(uint128 signer, uint128 target, FlatOwner.Key memory next) internal {
        (bytes memory grant, bytes memory accept) = proofs(signer, target, next);
        owner.edit(signer, target, next, signed(grant), accept, 0);
    }

    function denied(uint128 signer, uint128 target, FlatOwner.Key memory next) internal {
        (bytes memory grant, bytes memory accept) = proofs(signer, target, next);
        vm.expectRevert();
        owner.edit(signer, target, next, signed(grant), accept, 0);
    }

    function testFuzz_self_rotation_preserves_rights(uint8 rights, address scope) public {
        edit(0, DEVICE, key("old"));
        FlatOwner.Key memory next = key("new");
        next.rights = rights;
        next.scope = scope;
        if (rights == 30 && scope == SAFE) edit(DEVICE, DEVICE, next);
        else denied(DEVICE, DEVICE, next);
    }

    function test_tree_delegation_and_group_retirement() public {
        configure(tree, true);
        edit(0, DEVICE, key("old"));
        FlatOwner.Key memory t = issue();
        denied(DEVICE, DEVICE + 1, key("other"));
        denied(DEVICE, 0, t);
        denied(DEVICE, 2 << 64, t);
        t.scope = address(4);
        denied(DEVICE, TREE, t);
        t.scope = SAFE;
        t.rights |= 16;
        denied(0, TREE, t);
        t.rights = 8;
        edit(DEVICE, TREE, t);
        denied(DEVICE, TREE, t);
        bytes32 stamp = owner.rowAt(TREE).stamp;
        edit(DEVICE, DEVICE, key("new"));
        assertEq(owner.rowAt(TREE).stamp, stamp);
        bytes memory revoke = sig("manager", owner.retireDigest(0, 1, DEADLINE));
        edit(0, DEVICE + 2, key("sibling"));
        owner.retireGroup(0, 1, signed(revoke), 0);
        assertEq(owner.rowAt(DEVICE).stamp, 0);
        assertEq(owner.rowAt(TREE).stamp, 0);
        assertEq(owner.rowAt(DEVICE + 2).stamp, 0);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.retireGroup(0, 1, signed(revoke), 0);
    }

    function test_issuer_rotation_and_reinstall_end_old_consent() public {
        FlatOwner.Key memory old = key("old");
        edit(0, DEVICE, old);
        bytes32 stamp = owner.rowAt(DEVICE).stamp;
        FlatOwner.Key memory next = key("next");
        (bytes memory grant, bytes memory accept) = proofs(DEVICE, DEVICE, next);
        owner.edit(DEVICE, DEVICE, next, signed(grant), accept, 0);
        edit(DEVICE, DEVICE, old);
        assertNotEq(owner.rowAt(DEVICE).stamp, stamp);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(DEVICE, DEVICE, next, signed(grant), accept, 0);
        FlatOwner.Key memory blank;
        edit(0, DEVICE, blank);
        assertEq(owner.rowAt(DEVICE).stamp, 0);
        denied(0, DEVICE, blank);
    }

    function test_possession_chain_domain_and_state_pinning() public {
        FlatOwner.Key memory next = key("next");
        (bytes memory grant, bytes memory accept) = proofs(0, DEVICE, next);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, DEVICE, next, signed(grant), grant, 0);
        uint256 chain = block.chainid;
        vm.chainId(chain + 1);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, DEVICE, next, signed(grant), accept, 0);
        vm.chainId(chain);
        edit(0, DEVICE + 1, key("sibling"));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, DEVICE, next, signed(grant), accept, 0);
        (grant, accept) = proofs(0, DEVICE, next);
        edit(0, 2 << 64, key("unrelated"));
        owner.edit(0, DEVICE, next, signed(grant), accept, 0);
    }

    function test_last_manager_and_verifier_runtime() public {
        bytes memory ban = sig("manager", owner.configureDigest(0, p.id(), false, DEADLINE));
        vm.expectRevert(FlatOwner.NoManager.selector);
        owner.configure(0, p, false, signed(ban), 0);
        assertTrue(owner.active(p.id()));
        FlatOwner.Key memory next = key("next");
        (bytes memory grant, bytes memory accept) = proofs(0, DEVICE, next);
        vm.expectRevert(FlatOwner.NoManager.selector);
        owner.edit(0, DEVICE, next, signed(grant), accept, DEVICE);
        assertEq(owner.rowAt(DEVICE).stamp, 0);
        vm.etch(p.adapter, hex"00");
        assertFalse(owner.active(p.id()));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, DEVICE, next, signed(grant), accept, 0);
    }

    function test_rotate_algorithm_reset_and_permanent_ban() public {
        configure(q, true);
        configure(tree, true);
        edit(0, DEVICE, key("legacy"));
        FlatOwner.Key memory next = FlatOwner.Key(q.id(), "manager2", address(0), 0, 0, 3);
        edit(0, 0, next);
        configure(p, false);
        assertTrue(owner.retired(p.id()));
        assertFalse(owner.active(p.id()));
        FlatOwner.Plan memory plan = FlatOwner.Plan(7, TREE, q.id(), "fresh");
        bytes memory release = sig("manager2", owner.resetDigest(0, plan, false, DEADLINE));
        bytes memory accept = sig("fresh", owner.resetDigest(0, plan, true, DEADLINE));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.reset(0, plan, signed(release), signed(release));
        bytes32 prior = owner.rowAt(0).stamp;
        owner.reset(0, plan, signed(release), signed(accept));
        assertEq(owner.era(), 7);
        assertEq(owner.rowAt(DEVICE).stamp, 0);
        assertEq(owner.rowAt(0).stamp, 0);
        assertFalse(owner.active(tree.id()));
        assertTrue(owner.active(q.id()));
        bytes memory restore = sig("fresh", owner.configureDigest(TREE, p.id(), true, DEADLINE));
        vm.expectRevert(FlatOwner.Inactive.selector);
        owner.configure(TREE, p, true, signed(restore), TREE);
        bytes32 domain = keccak256(
            abi.encode(keccak256("Winterlock.flat.v1"), block.chainid, address(owner), keccak256(abi.encode(plan)))
        );
        Link memory step = Link(
            keccak256(abi.encode(domain, TREE, owner.head(1))),
            Registration.fact(Role.Release, q.id()),
            Registration.fact(Role.Acceptance, q.id())
        );
        assertEq(owner.rowAt(TREE).stamp, Registration.bind(prior, step));
    }

    function resetTo(FlatSafeOwner member, uint64 dest, bytes32 material, bool reject) private {
        FlatOwner.Plan memory plan = FlatOwner.Plan(dest, 0, p.id(), material);
        bytes memory release = sig(member.rowAt(0).key.material, member.resetDigest(0, plan, false, DEADLINE));
        bytes memory accept = sig(material, member.resetDigest(0, plan, true, DEADLINE));
        if (reject) vm.expectRevert(FlatOwner.InvalidKey.selector);
        member.reset(0, plan, signed(release), signed(accept));
    }

    function test_reset_era_step_bound() public {
        uint64 limit = 1 << 32;
        resetTo(owner, 1, "same", true);
        resetTo(owner, 0, "backwards", true);
        resetTo(owner, type(uint64).max, "last", true);
        resetTo(owner, 2 + limit, "too far", true);
        assertEq(owner.era(), 1);
        resetTo(owner, 1 + limit, "next", false);
        assertEq(owner.era(), 1 + limit);
        resetTo(owner, 2 + 2 * limit, "still too far", true);
        resetTo(owner, 2 + limit, "ordinary", false);
        assertEq(owner.era(), 2 + limit);
    }

    function test_reset_unequal_eras_can_meet_at_one_plan() public {
        FlatSafeOwner lagging = new DirectOwner(p, "manager");
        uint64 limit = 1 << 32;
        resetTo(owner, limit, "ahead", false);
        resetTo(owner, limit + 1, "joint", false);
        resetTo(lagging, limit + 1, "joint", false);
        assertEq(owner.planHash(), lagging.planHash());
        assertEq(owner.era(), lagging.era());
        assertEq(owner.rowAt(0).key.material, lagging.rowAt(0).key.material);
    }

    function test_recovery_rejects_all_combined_masks_and_tree_profiles() public {
        FlatOwner.Key memory k = FlatOwner.Key(p.id(), "recovery", address(0), 0, 0, 0);
        for (uint8 mask = 1; mask < owner.RECOVER(); ++mask) {
            k.rights = owner.RECOVER() | mask;
            denied(0, DEVICE, k);
        }
        configure(tree, true);
        k = issue();
        k.rights = owner.RECOVER();
        denied(0, DEVICE, k);
        k.scope = address(0);
        denied(0, DEVICE, k);
    }

    function test_only_managers_or_recovery_can_release() public {
        FlatOwner.Plan memory plan = FlatOwner.Plan(2, 0, p.id(), "successor");
        FlatOwner.Key memory k = FlatOwner.Key(p.id(), "actor", address(0), 0, 0, 0);
        for (uint8 mask = 1; mask <= owner.RECOVER(); ++mask) {
            k.rights = mask;
            edit(0, DEVICE, k);
            bytes memory release = sig(k.material, owner.resetDigest(DEVICE, plan, false, DEADLINE));
            bytes memory accept = sig(plan.material, owner.resetDigest(DEVICE, plan, true, DEADLINE));
            uint256 beforeCall = vm.snapshotState();
            if (mask != owner.RECOVER() && mask & owner.MANAGE() == 0) {
                vm.expectRevert(FlatOwner.NoManager.selector);
            }
            owner.reset(DEVICE, plan, signed(release), signed(accept));
            assertTrue(vm.revertToStateAndDelete(beforeCall));
        }
    }

    function test_recovery_binds_chain_successor_and_registration() public {
        FlatOwner.Key memory k = FlatOwner.Key(p.id(), "recovery", address(0), 0, 0, owner.RECOVER());
        edit(0, DEVICE, k);
        FlatOwner.Plan memory plan = FlatOwner.Plan(2, 0, p.id(), "successor");
        bytes memory release = sig(k.material, owner.resetDigest(DEVICE, plan, false, DEADLINE));
        bytes memory accept = sig(plan.material, owner.resetDigest(DEVICE, plan, true, DEADLINE));
        uint256 chain = block.chainid;
        vm.chainId(chain + 1);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.reset(DEVICE, plan, signed(release), signed(accept));
        vm.chainId(chain);
        plan.material = "other";
        bytes memory other = sig(plan.material, owner.resetDigest(DEVICE, plan, true, DEADLINE));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.reset(DEVICE, plan, signed(release), signed(other));
        plan.material = "successor";
        FlatOwner.Key memory blank;
        edit(0, DEVICE, blank);
        edit(0, DEVICE, k);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.reset(DEVICE, plan, signed(release), signed(accept));
    }

    function test_reset_pins_only_releasing_group() public {
        FlatOwner.Plan memory plan = FlatOwner.Plan(3, 0, p.id(), "successor");
        bytes memory release = sig("manager", owner.resetDigest(0, plan, false, DEADLINE));
        bytes memory accept = sig("successor", owner.resetDigest(0, plan, true, DEADLINE));
        edit(0, 1, key("sibling"));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.reset(0, plan, signed(release), signed(accept));
        release = sig("manager", owner.resetDigest(0, plan, false, DEADLINE));
        accept = sig("successor", owner.resetDigest(0, plan, true, DEADLINE));
        edit(0, DEVICE, key("remote"));
        owner.reset(0, plan, signed(release), signed(accept));
        assertEq(owner.rowAt(DEVICE).stamp, 0);
        assertEq(owner.rowAt(0).key.material, bytes32("successor"));
    }

    function probe(uint128 target, FlatOwner.Key memory next) private returns (bool) {
        (bytes memory grant, bytes memory accept) = proofs(DEVICE, target, next);
        uint256 beforeCall = vm.snapshotState();
        (bool ok,) = address(owner).call(abi.encodeCall(owner.edit, (DEVICE, target, next, signed(grant), accept, 0)));
        assertTrue(vm.revertToStateAndDelete(beforeCall));
        return ok;
    }

    function compare(uint8 rights, address scope) private returns (uint8 mask) {
        FlatOwner.Key memory device = FlatOwner.Key(p.id(), "actor", scope, 0, 0, rights);
        edit(0, DEVICE, device);
        device.material = "rotated";
        edit(0, DEVICE + 2, device);
        if (probe(DEVICE, device)) mask |= 1;
        device.rights ^= 16;
        if (probe(DEVICE, device)) mask |= 2;
        device.rights ^= 16;
        if (probe(TREE, device)) mask |= 4;
        FlatOwner.Key memory t = issue();
        if (probe(TREE, t)) mask |= 8;
        t.scope = address(4);
        if (probe(TREE, t)) mask |= 16;
        t.scope = SAFE;
        if (probe(DEVICE + 2, t)) mask |= 32;
        if (probe((2 << 64) + 1, t)) mask |= 64;
        FlatOwner.Key memory blank;
        if (probe(DEVICE + 2, blank)) mask |= 128;
    }

    function test_differential_376_Lean_permission_decisions() public {
        configure(tree, true);
        uint256 i = 0;
        for (uint8 rights = 1; rights <= owner.RECOVER(); ++rights) {
            assertEq(compare(rights, address(0)), uint8(PERMISSIONS[i++]));
        }
        for (uint8 rights = 2; rights <= 30; rights += 2) {
            assertEq(compare(rights, SAFE), uint8(PERMISSIONS[i++]));
        }
        assertEq(i, PERMISSIONS.length);
    }

    function test_same_address_divergent_chains_reset_to_common_plan() public {
        uint256 branch = vm.snapshotState();
        uint256 chain = block.chainid;
        FlatOwner.Plan memory plan = FlatOwner.Plan(10, 0, p.id(), "successor");
        configure(q, false);
        edit(0, DEVICE, key("laptop A"));
        bytes memory release = sig("manager", owner.resetDigest(0, plan, false, DEADLINE));
        bytes memory accept = sig("successor", owner.resetDigest(0, plan, true, DEADLINE));
        owner.reset(0, plan, signed(release), signed(accept));
        bytes32 planA = owner.planHash();
        bytes32 stampA = owner.rowAt(0).stamp;
        assertTrue(owner.retired(q.id()));
        assertTrue(vm.revertToStateAndDelete(branch));
        vm.chainId(chain + 1);
        edit(0, DEVICE, key("laptop B"));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.reset(0, plan, signed(release), signed(accept));
        owner.reset(
            0,
            plan,
            signed(sig("manager", owner.resetDigest(0, plan, false, DEADLINE))),
            signed(sig("successor", owner.resetDigest(0, plan, true, DEADLINE)))
        );
        assertEq(owner.planHash(), planA);
        assertEq(owner.rowAt(0).key.material, plan.material);
        assertNotEq(owner.rowAt(0).stamp, stampA);
        assertEq(owner.rowAt(DEVICE).stamp, 0);
        assertFalse(owner.retired(q.id()));
        configure(q, false);
        assertTrue(owner.retired(q.id()));
    }
}
