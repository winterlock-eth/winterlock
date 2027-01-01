// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FrameFixture} from "./FrameFixture.sol";
import {Test, console} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {IGuardManager} from "safe-v1.5.0/interfaces/IGuardManager.sol";
import {SafeHarness, SafeTx, OwnerSignature, IERC1271} from "../utils/SafeHarness.sol";
import {StatelessSignerF, StatelessKey, StatelessSigner} from "../utils/StatelessSignerF.sol";
import {WotsTree, WotsParams, WotsKey, WotsSigner} from "../utils/WotsSigner.sol";
import {LeanSphincsFVerifier} from "../../src/LeanSphincsFVerifier.sol";
import {WotsVerifierD6} from "../../src/WotsVerifierD6.sol";
import {
    Profile,
    Profiles,
    LeanSphincsProfile,
    LeanSphincsOriginalProfile,
    D6Profile
} from "../../src/flat/Profiles.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatMember, FLAT_SAFE_OWNER_RUNTIME} from "../../src/flat/FlatMember.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {Registration, Role, Link} from "../../src/flat/Registration.sol";
import {FlatTransactionGuard} from "../../src/flat/FlatTransactionGuard.sol";
import {DEADLINE, signed} from "./Signed.sol";

/// Shared Safe setup and migration assertions for members, created directly or through CREATE2.
abstract contract FlatMigrationFixture is Test {
    using SafeHarness for ISafe;
    using Profiles for Profile;
    FlatSafeOwner owner;
    ISafe safe;
    Profile reusable;
    Profile d6;
    bytes history;
    bytes32 capturedRoot;
    uint128 constant DEVICE = 1 << 64;
    uint128 constant TREE = DEVICE + 1;
    address constant RECIPIENT = address(6677);

    function version() internal pure virtual returns (string memory);

    function key(string memory label) internal pure returns (StatelessKey memory) {
        return StatelessSignerF.key(keccak256(abi.encode("flat.test.only", label)), 8);
    }

    function capture(bytes32 prior, uint128 row) internal {
        Vm.Log[] memory logs = vm.getRecordedLogs();
        for (uint256 i; i < logs.length; ++i) {
            Vm.Log memory entry = logs[i];
            if (entry.emitter == address(owner) && entry.topics[0] == FlatOwner.Installed.selector) {
                assertEq(entry.topics[2], prior);
                assertEq(entry.topics[1], owner.rowAt(row).stamp);
                (Link memory step, uint256 installedAt) = abi.decode(entry.data, (Link, uint256));
                assertEq(installedAt, block.timestamp);
                assertEq(Registration.bind(prior, step), entry.topics[1]);
                capturedRoot = Registration.date(capturedRoot, entry.topics[1], installedAt);
                assertEq(owner.historyRoot(row), capturedRoot);
                history = bytes.concat(history, entry.data);
                return;
            }
        }
        fail();
    }

    function joinSafe(StatelessKey memory manager) internal {
        capture(0, 0);
        address[] memory members = new address[](1);
        members[0] = address(owner);
        safe = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 1, 1);
        vm.deal(address(safe), 1 ether);
        owner.configure(
            0, d6, true, signed(StatelessSignerF.sign(manager, owner.configureDigest(0, d6.id(), true, DEADLINE))), 0
        );
        StatelessKey memory device = key("device");
        FlatOwner.Key memory next =
            FlatOwner.Key(reusable.id(), StatelessSigner.publicKey(device), address(safe), 0, 0, 30);
        bytes memory grant = StatelessSignerF.sign(manager, owner.editDigest(0, DEVICE, next, false, DEADLINE));
        bytes memory accept = StatelessSignerF.sign(device, owner.editDigest(0, DEVICE, next, true, DEADLINE));
        vm.recordLogs();
        owner.edit(0, DEVICE, next, signed(grant), accept, 0);
        console.log("device install gas", vm.lastCallGas().gasTotalUsed);
        capture(owner.rowAt(0).stamp, DEVICE);
    }

    function pack(bytes memory envelope) internal view returns (bytes memory) {
        OwnerSignature[] memory sigs = new OwnerSignature[](1);
        sigs[0] = SafeHarness.contractSig(address(owner), envelope);
        return SafeHarness.pack(sigs);
    }

    function deviceEnvelope(SafeTx memory t) internal view returns (bytes memory) {
        FlatOwner.Vote memory v = FlatOwner.Vote(DEVICE, address(safe), safe.hash(t), false, t.nonce, 0);
        bytes memory sig = StatelessSignerF.sign(key("device"), owner.approvalDigest(v));
        return
            bytes.concat(abi.encode(DEVICE, uint8(0), address(safe)), SafeHarness.words(t), abi.encode(sig.length), sig);
    }

    function migrateManager(StatelessKey memory manager, Profile memory next)
        internal
        returns (StatelessKey memory successor)
    {
        // Establish that exactly this old approval works before the profile switch.
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory stale = pack(deviceEnvelope(t));
        uint256 snapshot = vm.snapshotState();
        assertTrue(safe.exec(t, stale));
        assertTrue(vm.revertToStateAndDelete(snapshot));
        successor = rotateManager(manager, next);
        vm.expectRevert();
        safe.exec(t, stale);
        assertEq(safe.nonce(), 0);
        payAfterMigration(next, successor, t);
    }

    function rotateManager(StatelessKey memory manager, Profile memory next)
        private
        returns (StatelessKey memory successor)
    {
        bytes32 initialStamp = owner.rowAt(0).stamp;
        successor = StatelessSigner.keygen(keccak256("flat.original.successor"), 8);
        owner.configure(
            0,
            next,
            true,
            signed(StatelessSignerF.sign(manager, owner.configureDigest(0, next.id(), true, DEADLINE))),
            0
        );
        assertEq(owner.rowAt(0).stamp, initialStamp);
        assertTrue(owner.active(reusable.id()));
        assertTrue(owner.active(next.id()));
        FlatOwner.Key memory incoming =
            FlatOwner.Key(next.id(), StatelessSigner.publicKey(successor), address(0), 0, 0, 3);
        owner.edit(
            0,
            0,
            incoming,
            signed(StatelessSignerF.sign(manager, owner.editDigest(0, 0, incoming, false, DEADLINE))),
            StatelessSigner.sign(successor, owner.editDigest(0, 0, incoming, true, DEADLINE)),
            0
        );
        assertTrue(owner.active(reusable.id()));
        assertEq(owner.rowAt(0).key.material, incoming.material);
        assertEq(owner.rowAt(0).key.rights, owner.MANAGE() | owner.ROTATE());
        bytes32 rotated = owner.rowAt(0).stamp;
        assertNotEq(rotated, initialStamp);
        owner.configure(
            0,
            reusable,
            false,
            signed(StatelessSigner.sign(successor, owner.configureDigest(0, reusable.id(), false, DEADLINE))),
            0
        );
        assertFalse(owner.active(reusable.id()));
        assertTrue(owner.retired(reusable.id()));
        bytes memory retry = StatelessSigner.sign(successor, owner.configureDigest(0, reusable.id(), true, DEADLINE));
        vm.expectRevert(FlatOwner.Inactive.selector);
        owner.configure(0, reusable, true, signed(retry), 0);
        assertEq(owner.rowAt(0).stamp, rotated);
        assertTrue(owner.active(next.id()));
        assertEq(owner.rowAt(0).key.profile, next.id());
    }

    function payAfterMigration(Profile memory next, StatelessKey memory successor, SafeTx memory t) private {
        uint256 beforeBalance = RECIPIENT.balance;
        StatelessKey memory device = StatelessSigner.keygen(keccak256("flat.original.device"), 8);
        FlatOwner.Key memory incoming =
            FlatOwner.Key(next.id(), StatelessSigner.publicKey(device), address(safe), 0, 0, 8);
        owner.edit(
            0,
            DEVICE,
            incoming,
            signed(StatelessSigner.sign(successor, owner.editDigest(0, DEVICE, incoming, false, DEADLINE))),
            StatelessSigner.sign(device, owner.editDigest(0, DEVICE, incoming, true, DEADLINE)),
            0
        );
        FlatOwner.Vote memory v = FlatOwner.Vote(DEVICE, address(safe), safe.hash(t), false, t.nonce, 0);
        bytes memory sig = StatelessSigner.sign(device, owner.approvalDigest(v));
        bytes memory envelope = bytes.concat(
            abi.encode(DEVICE, uint8(0), address(safe)), SafeHarness.words(t), abi.encode(sig.length), sig
        );
        assertTrue(safe.exec(t, pack(envelope)));
        assertEq(RECIPIENT.balance, beforeBalance + 1);
        assertEq(safe.nonce(), 1);
        assertEq(safe.getOwners().length, 1);
        assertEq(safe.getOwners()[0], address(owner));
        assertEq(safe.getThreshold(), 1);
    }
}

abstract contract FlatSafeTest is FlatMigrationFixture {
    using SafeHarness for ISafe;
    using Profiles for Profile;
    address implementation;

    function descriptor(address adapter, address dependency, bool oneTime) private view returns (Profile memory) {
        return Profile(adapter, adapter.codehash, dependency, dependency.codehash, 0, oneTime);
    }

    function setUp() public {
        // The built-in profile at its deterministic addresses, so these signatures take the code path
        // that production members use. FlatOwner.t.sol covers profiles kept in storage.
        reusable = Profiles.leanSphincsF();
        vm.etch(reusable.adapter, address(new LeanSphincsProfile()).code);
        vm.etch(reusable.dependency, address(new LeanSphincsFVerifier()).code);
        assertTrue(reusable.present());
        d6 = descriptor(address(new D6Profile()), address(new WotsVerifierD6()), true);
        // An inert implementation: members delegate to it and keep their own state.
        implementation = address(new FlatSafeOwner());
        assertEq(implementation.codehash, FLAT_SAFE_OWNER_RUNTIME);
        StatelessKey memory manager = key("manager");
        vm.recordLogs();
        owner = member(StatelessSigner.publicKey(manager));
        joinSafe(manager);
    }

    function member(bytes32 material) internal returns (FlatSafeOwner) {
        return FlatSafeOwner(address(new FlatMember(implementation, material)));
    }

    function guardFor(uint256 cap) internal returns (FlatTransactionGuard guard) {
        bytes32[] memory allowed = new bytes32[](5);
        allowed[0] = Registration.fact(Role.Bootstrap, reusable.id());
        allowed[1] = Registration.fact(Role.Grant, reusable.id());
        allowed[2] = Registration.fact(Role.Possession, reusable.id());
        allowed[3] = Registration.fact(Role.Transaction, reusable.id());
        allowed[4] = Registration.fact(Role.Transaction, d6.id());
        bytes memory proxy =
            abi.encodePacked(hex"363d3d373d3d3d363d73", implementation, hex"5af43d82803e903d91602b57fd5bf3");
        assertEq(keccak256(address(owner).code), keccak256(bytes.concat(proxy, owner.rowAt(0).key.material)));
        guard = new FlatTransactionGuard(address(safe), keccak256(proxy), cap, allowed);
        SafeTx memory t = SafeHarness.call(address(safe), abi.encodeCall(IGuardManager.setGuard, (address(guard))), 0);
        assertTrue(safe.exec(t, pack(deviceEnvelope(t))));
        console.log("unguarded setGuard gas", vm.lastCallGas().gasTotalUsed);
    }

    function enroll(uint128 instance) internal returns (WotsKey memory tree) {
        // Independent, public test inputs. An actual device must generate a fresh instance.
        tree = WotsTree.create(WotsParams(24, 431, 4, 0), instance, keccak256(abi.encode("test.D6", instance)), 2, 2);
        bytes32 material = D6Profile(d6.adapter).keyOf(tree.root, tree.seed);
        FlatOwner.Key memory next = FlatOwner.Key(d6.id(), material, address(safe), 1, 2, 8);
        bytes memory grant = StatelessSignerF.sign(key("device"), owner.editDigest(DEVICE, TREE, next, false, DEADLINE));
        vm.recordLogs();
        owner.edit(DEVICE, TREE, next, signed(grant), "", 0);
        console.log("tree install gas", vm.lastCallGas().gasTotalUsed);
        capture(owner.rowAt(DEVICE).stamp, TREE);
    }

    function treeEnvelope(WotsKey memory tree, SafeTx memory t, uint8 which) internal view returns (bytes memory) {
        uint256 index = (t.nonce - 1) * 2 + which;
        FlatOwner.Vote memory v = FlatOwner.Vote(TREE, address(safe), safe.hash(t), false, t.nonce, which);
        bytes memory sig = WotsSigner.sign(tree.p, tree.seed, tree.skSeed, index, owner.approvalDigest(v));
        bytes memory proof = bytes.concat(abi.encode(tree.root, tree.seed), sig, WotsTree.path(tree, index));
        return
            bytes.concat(abi.encode(TREE, which, address(safe)), SafeHarness.words(t), abi.encode(proof.length), proof);
    }

    function switchToClaims() private returns (FrameFixture checker) {
        checker = new FrameFixture(reusable.dependency);
        Profile memory next = descriptor(address(checker), reusable.dependency, false);
        StatelessKey memory manager = key("manager");
        owner.configure(
            0,
            next,
            true,
            signed(StatelessSignerF.sign(manager, owner.configureDigest(0, next.id(), true, DEADLINE))),
            0
        );
        FlatOwner.Key memory incoming = owner.rowAt(DEVICE).key;
        incoming.profile = next.id();
        StatelessKey memory device = key("device");
        owner.edit(
            DEVICE,
            DEVICE,
            incoming,
            signed(StatelessSignerF.sign(device, owner.editDigest(DEVICE, DEVICE, incoming, false, DEADLINE))),
            StatelessSignerF.sign(device, owner.editDigest(DEVICE, DEVICE, incoming, true, DEADLINE)),
            0
        );
        assertEq(owner.rowAt(DEVICE).key.material, StatelessSigner.publicKey(device));
    }

    function test_frame_claim_migration_same_device_and_safe() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory stale = pack(deviceEnvelope(t));
        FrameFixture checker = switchToClaims();
        vm.expectRevert();
        safe.exec(t, stale);
        bytes32 txHash = safe.hash(t);
        FlatOwner.Row memory live = owner.rowAt(DEVICE);
        bytes memory marker = abi.encode(owner.planHash(), DEVICE, live.stamp, address(safe), txHash, t.nonce);
        bytes memory envelope = bytes.concat(
            abi.encode(DEVICE, uint8(0), address(safe)), SafeHarness.words(t), abi.encode(marker.length), marker
        );
        bytes memory bundle = pack(envelope);
        vm.expectRevert();
        safe.exec(t, bundle);
        bytes memory execution = SafeHarness.execCalldata(t, bundle);
        // A genuine proof over the bare Safe digest is insufficient.
        assertFalse(
            checker.proveAndCall(
                live.key.material, txHash, StatelessSignerF.sign(key("device"), txHash), address(safe), execution
            )
        );
        assertEq(safe.nonce(), 0);
        bytes32 digest = owner.approvalDigest(FlatOwner.Vote(DEVICE, address(safe), txHash, false, t.nonce, 0));
        bytes memory signature = StatelessSignerF.sign(key("device"), digest);
        assertTrue(checker.proveAndCall(live.key.material, digest, signature, address(safe), execution));
        assertEq(safe.nonce(), 1);
        assertEq(RECIPIENT.balance, 1);
        // Offline / ordinary verification still works with the same profile.
        t.nonce = 1;
        assertTrue(safe.exec(t, pack(deviceEnvelope(t))));
        assertEq(RECIPIENT.balance, 2);
        assertEq(safe.getOwners()[0], address(owner));
    }

    function test_reject_unrecognized_member_implementation() public {
        vm.expectRevert(FlatOwner.InvalidKey.selector);
        new FlatMember(reusable.adapter, bytes32("invalid"));
    }

    /// A second member of the same implementation keeps its own rows.
    function test_shared_implementation_strict_tree_payment() public {
        FlatSafeOwner first = owner;
        bytes32 original = first.rowAt(DEVICE).stamp;
        StatelessKey memory manager = key("member manager");
        bytes32 publicKey = StatelessSigner.publicKey(manager);
        delete history;
        delete capturedRoot;
        vm.recordLogs();
        owner = member(publicKey);
        assertEq(address(owner).code.length, 77);
        joinSafe(manager);
        guardFor(3);
        WotsKey memory tree = enroll(5);
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 1);
        assertTrue(safe.exec(t, pack(bytes.concat(treeEnvelope(tree, t, 0), history))));
        console.log("strict payment via member", vm.lastCallGas().gasTotalUsed);
        assertEq(RECIPIENT.balance, 1);
        assertEq(first.rowAt(DEVICE).stamp, original);
        assertEq(first.rowAt(TREE).stamp, 0);
        assertEq(FlatSafeOwner(implementation).rowAt(DEVICE).stamp, 0);
        assertEq(FlatSafeOwner(implementation).rowAt(TREE).stamp, 0);
    }

    function test_compare_identical_payment_with_three_guard_settings() public {
        WotsKey memory tree = enroll(4);
        SafeTx memory pay = SafeHarness.transfer(RECIPIENT, 1, 1);
        // Keep the exact same WOTS signature for all three simulated executions.
        bytes memory envelope = treeEnvelope(tree, pay, 0);
        uint256 beforeGuard = vm.snapshotState();
        SafeTx memory advance = SafeHarness.transfer(address(999), 0, 0);
        assertTrue(safe.exec(advance, pack(deviceEnvelope(advance))));
        assertTrue(safe.exec(pay, pack(envelope)));
        console.log("same payment unguarded", vm.lastCallGas().gasTotalUsed);
        assertTrue(vm.revertToStateAndDelete(beforeGuard));
        beforeGuard = vm.snapshotState();
        guardFor(0);
        assertTrue(safe.exec(pay, pack(envelope)));
        console.log("same payment current", vm.lastCallGas().gasTotalUsed);
        assertTrue(vm.revertToStateAndDelete(beforeGuard));
        guardFor(3);
        assertTrue(safe.exec(pay, pack(bytes.concat(envelope, history))));
        console.log("same payment strict", vm.lastCallGas().gasTotalUsed);
    }

    function test_tree_authorizes_member_replacement_then_successor_pays() public {
        StatelessKey memory manager = key("successor manager");
        FlatSafeOwner successor = member(StatelessSigner.publicKey(manager));
        FlatOwner.Key memory next =
            FlatOwner.Key(reusable.id(), StatelessSigner.publicKey(key("device")), address(safe), 0, 0, 8);
        successor.edit(
            0,
            DEVICE,
            next,
            signed(StatelessSignerF.sign(manager, successor.editDigest(0, DEVICE, next, false, DEADLINE))),
            StatelessSignerF.sign(key("device"), successor.editDigest(0, DEVICE, next, true, DEADLINE)),
            0
        );
        // The incumbent's D6 tree starts at nonce 1.
        WotsKey memory tree = enroll(6);
        SafeTx memory advance = SafeHarness.transfer(address(999), 0, 0);
        assertTrue(safe.exec(advance, pack(deviceEnvelope(advance))));
        bytes memory swap = abi.encodeCall(safe.swapOwner, (address(1), address(owner), address(successor)));
        SafeTx memory t = SafeHarness.call(address(safe), swap, 1);
        assertTrue(safe.exec(t, pack(treeEnvelope(tree, t, 0))));
        assertEq(safe.getOwners()[0], address(successor));
        assertEq(safe.getThreshold(), 1);

        t = SafeHarness.transfer(RECIPIENT, 1, 2);
        bytes memory previous = pack(deviceEnvelope(t));
        vm.expectRevert();
        safe.exec(t, previous);
        owner = successor;
        assertTrue(safe.exec(t, pack(deviceEnvelope(t))));
        assertEq(RECIPIENT.balance, 1);
    }

    function test_strict_tree_payment_and_exact_retry() public {
        FlatTransactionGuard guard = guardFor(3);
        WotsKey memory tree = enroll(1);
        assertTrue(guard.preview(d6.id(), owner.historyRoot(TREE), history));
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 1);
        bytes memory envelope = treeEnvelope(tree, t, 1);
        bytes memory missing = pack(envelope);
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        safe.exec(t, missing);
        assertEq(safe.nonce(), 1);
        bytes memory wrong = history;
        wrong[0] ^= 0x01;
        bytes memory forged = pack(bytes.concat(envelope, wrong));
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        safe.exec(t, forged);
        assertEq(safe.nonce(), 1);
        bytes memory full = pack(bytes.concat(envelope, history));
        assertTrue(safe.exec(t, full));
        console.log("strict WOTS Safe payment gas", vm.lastCallGas().gasTotalUsed);
        assertEq(RECIPIENT.balance, 1);
        vm.expectRevert();
        safe.exec(t, full);
        assertEq(safe.nonce(), 2);
        t.nonce = 2;
        assertTrue(safe.exec(t, pack(bytes.concat(treeEnvelope(tree, t, 0), history))));
        assertEq(RECIPIENT.balance, 2);
    }

    function test_message_only_for_reusable_and_changed_dependency_fails() public {
        bytes32 appHash = keccak256("application message");
        bytes32 message = SafeHarness.messageHash(appHash);
        bytes32 digest = safe.safeMessageHash(message);
        FlatOwner.Vote memory v = FlatOwner.Vote(DEVICE, address(safe), digest, true, 0, 0);
        bytes memory sig = StatelessSignerF.sign(key("device"), owner.approvalDigest(v));
        bytes memory packed = pack(bytes.concat(abi.encode(DEVICE, uint8(2), address(safe), message, sig.length), sig));
        assertEq(IERC1271(address(safe)).isValidSignature(appHash, packed), IERC1271.isValidSignature.selector);
        enroll(2);
        bytes memory attempt = abi.encode(TREE, uint8(2), address(safe), message, uint256(0));
        vm.prank(address(safe));
        vm.expectRevert(FlatOwner.Forbidden.selector);
        owner.isValidSignature(digest, attempt);
        vm.etch(reusable.dependency, hex"00");
        assertFalse(owner.active(reusable.id()));
        vm.expectRevert();
        IERC1271(address(safe)).isValidSignature(appHash, packed);
    }

    function test_real_algorithm_migration_without_changing_safe_owner() public {
        migrateManager(key("manager"));
    }

    /// A second member migrates. The first member of the same implementation is unaffected.
    function test_single_manager_migration_leaves_other_member() public {
        FlatSafeOwner first = owner;
        bytes32 initial = first.rowAt(0).stamp;
        StatelessKey memory manager = key("member manager");
        delete history;
        delete capturedRoot;
        vm.recordLogs();
        owner = member(StatelessSigner.publicKey(manager));
        joinSafe(manager);
        migrateManager(manager);
        assertEq(first.rowAt(0).stamp, initial);
        assertTrue(first.active(reusable.id()));
    }

    function migrateManager(StatelessKey memory manager) private {
        address dependency = deployCode("LeanSphincsAsm.sol:LeanSphincsAsm");
        Profile memory next = descriptor(address(new LeanSphincsOriginalProfile()), dependency, false);
        migrateManager(manager, next);
    }

    function test_current_policy_rechecked_at_execution() public {
        FlatTransactionGuard guard = guardFor(0);
        WotsKey memory tree = enroll(3);
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 2);
        bytes memory pending = pack(treeEnvelope(tree, t, 0));
        assertTrue(guard.preview(d6.id(), 0, ""));
        bytes memory disable = abi.encodeCall(guard.setAllowed, (Registration.fact(Role.Transaction, d6.id()), false));
        SafeTx memory change = SafeHarness.call(address(guard), disable, 1);
        assertTrue(safe.exec(change, pack(deviceEnvelope(change))));
        assertFalse(guard.preview(d6.id(), 0, ""));
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        safe.exec(t, pending);
        assertEq(safe.nonce(), 2);
        assertEq(RECIPIENT.balance, 0);
    }
}

contract FlatSafe141Test is FlatSafeTest {
    function version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract FlatSafe150Test is FlatSafeTest {
    function version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
