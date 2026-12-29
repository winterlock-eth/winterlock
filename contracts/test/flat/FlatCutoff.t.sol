// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Vm} from "forge-std/Vm.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {IGuardManager} from "safe-v1.5.0/interfaces/IGuardManager.sol";
import {SafeHarness, SafeTx, OwnerSignature} from "../utils/SafeHarness.sol";
import {TestProfile} from "./FlatOwner.t.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {FlatTransactionGuard} from "../../src/flat/FlatTransactionGuard.sol";
import {Profiles, Profile} from "../../src/flat/Profiles.sol";
import {Registration, Role} from "../../src/flat/Registration.sol";
import {DEADLINE, signed} from "./Signed.sol";
import {MemberFixture} from "./Members.sol";

/// Exercise the cutoff against real Safe releases and a member. The legacy profile is
/// the member's built-in leanSPHINCS-f, signed with the stand-in. The other two use
/// the same symbolic verifier. FlatSafe.t.sol separately exercises real signatures.
abstract contract FlatCutoffTest is MemberFixture {
    using Profiles for Profile;
    using SafeHarness for ISafe;

    ISafe safe;
    FlatSafeOwner owner;
    FlatTransactionGuard guard;
    Profile legacy;
    Profile modern;
    Profile tree;
    bytes bootstrap;
    uint256 constant CUTOFF = 100;
    uint128 constant TREE = 3;
    address constant RECIPIENT = address(6677);

    function version() internal pure virtual returns (string memory);

    function setUp() public {
        vm.warp(10);
        deployShared();
        address adapter = address(new TestProfile());
        legacy = Profiles.leanSphincsF();
        modern = Profile(adapter, adapter.codehash, address(0), 0, "test PQ", false);
        tree = Profile(adapter, adapter.codehash, address(0), 0, "test WOTS", true);

        vm.recordLogs();
        owner = newMember("old");
        bootstrap = installation();
        configure(modern);
        configure(tree);
        address[] memory members = new address[](1);
        members[0] = address(owner);
        safe = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 1, 1);
        vm.deal(address(safe), 1 ether);

        bytes32[] memory allowed = new bytes32[](8);
        allowed[0] = Registration.fact(Role.Bootstrap, legacy.id());
        allowed[1] = Registration.fact(Role.Grant, legacy.id());
        allowed[2] = Registration.fact(Role.Possession, legacy.id());
        allowed[3] = Registration.fact(Role.Possession, modern.id());
        allowed[4] = Registration.fact(Role.Release, legacy.id());
        allowed[5] = Registration.fact(Role.Acceptance, modern.id());
        allowed[6] = Registration.fact(Role.Grant, modern.id());
        allowed[7] = Registration.fact(Role.Transaction, tree.id());
        guard = new FlatTransactionGuard(address(safe), keccak256(proxyOf(implementation)), 4, allowed);

        // Sign the two setup transactions with a separate legacy row. Its
        // profile cannot authorize a payment once the guard is installed.
        grant(1, FlatOwner.Key(legacy.id(), "setup", address(safe), 0, 0, owner.TX()), 11);
        SafeTx memory t = SafeHarness.call(address(guard), abi.encodeCall(guard.setCutoff, (allowed[1], CUTOFF)), 0);
        assertTrue(safe.exec(t, bundle(1, t, "")));
        t = SafeHarness.call(address(safe), abi.encodeCall(IGuardManager.setGuard, (address(guard))), 1);
        assertTrue(safe.exec(t, bundle(1, t, "")));
    }

    function installation() private returns (bytes memory) {
        Vm.Log[] memory logs = vm.getRecordedLogs();
        for (uint256 i; i < logs.length; ++i) {
            if (logs[i].emitter == address(owner) && logs[i].topics[0] == FlatOwner.Installed.selector) {
                assertEq(logs[i].data.length, 128);
                return logs[i].data;
            }
        }
        revert("missing installation");
    }

    function symbolic(bytes32 key, bytes32 digest) private pure returns (bytes memory) {
        return abi.encode(keccak256(abi.encode(key, digest, uint64(0))));
    }

    function sign(FlatOwner.Key memory k, bytes32 digest) private returns (bytes memory) {
        return k.profile == legacy.id() ? standIn(k.material, digest) : symbolic(k.material, digest);
    }

    function configure(Profile memory profile) private {
        bytes memory proof = sign(owner.rowAt(0).key, owner.configureDigest(0, profile.id(), true, DEADLINE));
        owner.configure(0, profile, true, signed(proof), 0);
    }

    function grant(uint128 row, FlatOwner.Key memory k, uint256 time) private returns (bytes memory) {
        bytes memory auth = sign(owner.rowAt(0).key, owner.editDigest(0, row, k, false, DEADLINE));
        bytes memory possession;
        if (k.height == 0) possession = sign(k, owner.editDigest(0, row, k, true, DEADLINE));
        // Proofs prepared before inclusion must still use the actual installation time.
        vm.warp(time);
        vm.recordLogs();
        owner.edit(0, row, k, signed(auth), possession, 0);
        return installation();
    }

    function enroll(uint128 row) private returns (bytes memory) {
        return grant(row, FlatOwner.Key(tree.id(), bytes32(uint256(row)), address(safe), 2, 2, owner.TX()), 123);
    }

    function migrate(uint256 time) private returns (bytes memory) {
        bytes memory rotation = grant(0, FlatOwner.Key(modern.id(), "new", address(0), 0, 0, 3), time);
        return bytes.concat(bootstrap, rotation, enroll(TREE));
    }

    function recover(uint256 time) private returns (bytes memory) {
        bytes memory guardian = grant(2, FlatOwner.Key(legacy.id(), "guardian", address(0), 0, 0, owner.RECOVER()), 77);
        FlatOwner.Plan memory plan = FlatOwner.Plan(2, 0, modern.id(), "new");
        bytes memory release = sign(owner.rowAt(2).key, owner.resetDigest(2, plan, false, DEADLINE));
        bytes memory acceptance = symbolic("new", owner.resetDigest(2, plan, true, DEADLINE));
        vm.warp(time);
        vm.recordLogs();
        owner.reset(2, plan, signed(release), signed(acceptance));
        bytes memory transition = installation();
        configure(tree);
        return bytes.concat(bootstrap, guardian, transition, enroll(TREE));
    }

    function bundle(uint128 row, SafeTx memory t, bytes memory evidence) private returns (bytes memory) {
        FlatOwner.Vote memory vote = FlatOwner.Vote(row, address(safe), safe.hash(t), false, t.nonce, 0);
        bytes memory proof = sign(owner.rowAt(row).key, owner.approvalDigest(vote));
        OwnerSignature[] memory sigs = new OwnerSignature[](1);
        bytes memory envelope = bytes.concat(
            abi.encode(row, uint8(0), address(safe)), SafeHarness.words(t), abi.encode(proof.length), proof, evidence
        );
        sigs[0] = SafeHarness.contractSig(address(owner), envelope);
        return SafeHarness.pack(sigs);
    }

    function payment(bytes memory path, bool permitted) private {
        assertEq(guard.preview(tree.id(), owner.historyRoot(TREE), path), permitted);
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 2);
        bytes memory signatures = bundle(TREE, t, path);
        if (permitted) {
            assertTrue(safe.exec(t, signatures));
        } else {
            vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
            safe.exec(t, signatures);
        }
        assertEq(safe.nonce(), permitted ? 3 : 2);
        assertEq(RECIPIENT.balance, permitted ? 1 : 0);
    }

    function cutoff(Role role, Profile memory profile, uint256 time) private {
        bytes32 fact = Registration.fact(role, profile.id());
        vm.prank(address(safe));
        guard.setCutoff(fact, time);
    }

    function test_before_cutoff_then_later_approved_grant() public {
        payment(migrate(CUTOFF - 1), true);
    }

    function test_grant_at_cutoff() public {
        payment(migrate(CUTOFF), false);
    }

    function test_signed_before_but_mined_after_cutoff() public {
        payment(migrate(CUTOFF + 1), false);
    }

    function test_possession_and_bootstrap_have_independent_limits() public {
        bytes memory path = migrate(99);
        cutoff(Role.Possession, modern, 99);
        payment(path, false);
        cutoff(Role.Possession, modern, 100);
        cutoff(Role.Bootstrap, legacy, 10);
        payment(path, false);
        cutoff(Role.Bootstrap, legacy, 11);
        payment(path, true);
    }

    function test_earlier_path_release_and_acceptance_survive_reset() public {
        bytes memory path = recover(100);
        cutoff(Role.Grant, legacy, 77);
        payment(path, false);
        cutoff(Role.Grant, legacy, 78);
        cutoff(Role.Release, legacy, 100);
        payment(path, false);
        cutoff(Role.Release, legacy, 101);
        cutoff(Role.Acceptance, modern, 100);
        payment(path, false);
        cutoff(Role.Acceptance, modern, 101);
        payment(path, true);
    }

    function test_only_safe_sets_cutoff_and_today_is_checked_separately() public {
        bytes memory path = migrate(99);
        bytes32 fact = Registration.fact(Role.Transaction, tree.id());
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        guard.setCutoff(fact, 1);
        cutoff(Role.Transaction, tree, 1);
        vm.prank(address(safe));
        guard.setAllowed(fact, false);
        payment(path, false);
        vm.prank(address(safe));
        guard.setAllowed(fact, true);
        payment(path, true);
    }

    function test_reorg_invalidates_old_opening_even_when_same_plan_is_replayed() public {
        uint256 beforeMigration = vm.snapshotState();
        bytes memory stale = migrate(99);
        bytes32 stamp = owner.rowAt(TREE).stamp;
        bytes32 root = owner.historyRoot(TREE);
        payment(stale, true);
        assertTrue(vm.revertToStateAndDelete(beforeMigration));
        bytes memory canonical = migrate(100);
        assertEq(owner.rowAt(TREE).stamp, stamp);
        assertNotEq(owner.historyRoot(TREE), root);
        payment(stale, false);
        payment(canonical, false);
        cutoff(Role.Grant, legacy, 0);
        payment(stale, false);
        payment(canonical, true);
    }

    function test_reject_undated_evidence_even_when_length_is_a_multiple_of_128() public {
        bytes memory path = recover(99);
        // Strip all four times. The remaining 384 bytes could be misread as three dated links.
        bytes memory undated = new bytes(4 * 96);
        for (uint256 i; i < undated.length; ++i) {
            undated[i] = path[i + (i / 96) * 32];
        }
        payment(undated, false);
        payment(path, true);
    }

    function test_other_row_chain_missing_link_and_forged_time() public {
        uint256 beforeMigration = vm.snapshotState();
        uint256 chain = block.chainid;
        vm.chainId(chain + 1);
        bytes memory foreign = migrate(99);
        assertTrue(vm.revertToStateAndDelete(beforeMigration));
        vm.chainId(chain);
        bytes memory rotation = grant(0, FlatOwner.Key(modern.id(), "new", address(0), 0, 0, 3), 99);
        bytes memory last = enroll(TREE);
        bytes memory path = bytes.concat(bootstrap, rotation, last);
        payment(foreign, false);
        bytes memory other = bytes.concat(bootstrap, rotation, enroll(TREE + 1));
        assertTrue(guard.preview(tree.id(), owner.historyRoot(TREE + 1), other));
        payment(other, false);
        payment(bytes.concat(bootstrap, last), false);
        payment(bytes.concat(path, hex"00"), false);
        bytes memory changed = bytes.concat(path);
        changed[255] ^= 0x01;
        payment(changed, false);
        payment(path, true);
    }
}

contract FlatCutoff141Test is FlatCutoffTest {
    function version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract FlatCutoff150Test is FlatCutoffTest {
    function version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
