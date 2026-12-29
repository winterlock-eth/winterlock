// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {SafeHarness, SafeTx, OwnerSignature, IERC1271} from "../utils/SafeHarness.sol";
import {StatelessSignerF, StatelessKey, StatelessSigner} from "../utils/StatelessSignerF.sol";
import {LeanSphincsFVerifier} from "../../src/LeanSphincsFVerifier.sol";
import {Profiles, LeanSphincsProfile} from "../../src/flat/Profiles.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatMember} from "../../src/flat/FlatMember.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {FlatMigrationFixture} from "./FlatSafe.t.sol";
import {DEADLINE, signed} from "./Signed.sol";

/// A wallet with several paying devices, each with keys and rows of its own, on real Safes.
///
/// The rows are the wallet apps' rule, not the contract's, which only knows groups. Device i of 16 has the
/// block of rows at (1 << 64) + i * 2^32: first its key for the wallet's own Safe, then its one-time tree,
/// then its keys for shared Safes. The keys are leanSPHINCS-f keys, which Solidity can make. The rules
/// tested here don't read a key's type.
abstract contract FlatDevicesTest is FlatMigrationFixture {
    using SafeHarness for ISafe;
    using Profiles for *;

    uint128 constant BLOCK = 1 << 32;
    uint128 constant SECOND = DEVICE + BLOCK;
    uint128 constant THIRD = SECOND + BLOCK;
    uint128 constant FOURTH = THIRD + BLOCK;
    uint128 constant LAST = DEVICE + 15 * BLOCK;
    /// From a block's first row to its device's key for the first shared Safe.
    uint128 constant SHARED = 2;
    /// TX and MESSAGE, as the wallet grants a payment key for its own Safe.
    uint8 constant PAYS = 24;

    function setUp() public {
        reusable = Profiles.leanSphincsF();
        vm.etch(reusable.adapter, address(new LeanSphincsProfile()).code);
        vm.etch(reusable.dependency, address(new LeanSphincsFVerifier()).code);
        owner = FlatSafeOwner(
            address(new FlatMember(address(new FlatSafeOwner()), StatelessSigner.publicKey(key("manager"))))
        );
        safe = newSafe(1);
        add(DEVICE, "browser");
        add(SECOND, "phone");
        add(LAST, "board");
    }

    function newSafe(uint256 salt) private returns (ISafe made) {
        address[] memory members = new address[](1);
        members[0] = address(owner);
        made = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 1, salt);
        vm.deal(address(made), 1 ether);
    }

    function payer(string memory device, address scope, uint8 rights) private view returns (FlatOwner.Key memory) {
        return FlatOwner.Key(reusable.id(), StatelessSigner.publicKey(key(device)), scope, 0, 0, rights);
    }

    function grant(uint128 row, string memory device, FlatOwner.Key memory next)
        private
        view
        returns (bytes memory issued, bytes memory possession)
    {
        issued = StatelessSignerF.sign(key("manager"), owner.editDigest(0, row, next, false, DEADLINE));
        possession = StatelessSignerF.sign(key(device), owner.editDigest(0, row, next, true, DEADLINE));
    }

    function add(uint128 row, string memory device) private {
        add(row, device, address(safe), PAYS);
    }

    function add(uint128 row, string memory device, address scope, uint8 rights) private {
        FlatOwner.Key memory next = payer(device, scope, rights);
        (bytes memory issued, bytes memory possession) = grant(row, device, next);
        owner.edit(0, row, next, signed(issued), possession, 0);
        assertNotEq(owner.rowAt(row).stamp, 0);
    }

    function remove(uint128 row) private {
        remove(row, removal(row));
    }

    /// The manager's approval to remove the key at `row`, for the group's head as it is now.
    function removal(uint128 row) private view returns (bytes memory) {
        FlatOwner.Key memory none;
        return StatelessSignerF.sign(key("manager"), owner.editDigest(0, row, none, false, DEADLINE));
    }

    function remove(uint128 row, bytes memory proof) private {
        FlatOwner.Key memory none;
        owner.edit(0, row, none, signed(proof), "", 0);
        assertEq(owner.rowAt(row).stamp, 0);
    }

    /// `account`'s transaction, approved by the key that `device` holds at `row`.
    function approve(ISafe account, uint128 row, string memory device, SafeTx memory t)
        private
        view
        returns (bytes memory)
    {
        return pack(envelope(account, row, device, t));
    }

    /// The member's vote and the approval that the Safe's other owner, `other`, left on chain.
    function withApproved(OwnerSignature memory vote, address other) private pure returns (bytes memory) {
        return SafeHarness.pack(vote, OwnerSignature(other, false, abi.encodePacked(abi.encode(other, 0), uint8(1))));
    }

    function envelope(ISafe account, uint128 row, string memory device, SafeTx memory t)
        private
        view
        returns (bytes memory)
    {
        FlatOwner.Vote memory v = FlatOwner.Vote(row, address(account), account.hash(t), false, t.nonce, 0);
        bytes memory sig = StatelessSignerF.sign(key(device), owner.approvalDigest(v));
        return
            bytes.concat(abi.encode(row, uint8(0), address(account)), SafeHarness.words(t), abi.encode(sig.length), sig);
    }

    function pays(uint128 row, string memory device) private {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, safe.nonce());
        uint256 had = RECIPIENT.balance;
        assertTrue(safe.exec(t, approve(safe, row, device, t)));
        assertEq(RECIPIENT.balance, had + 1);
    }

    function refused(ISafe account, SafeTx memory t, bytes memory approval) private {
        uint256 nonce = account.nonce();
        uint256 had = RECIPIENT.balance;
        vm.expectRevert();
        account.exec(t, approval);
        assertEq(account.nonce(), nonce);
        assertEq(RECIPIENT.balance, had);
    }

    function signs(uint128 row, string memory device) private view returns (bytes memory packed) {
        bytes32 message = SafeHarness.messageHash(keccak256("application message"));
        FlatOwner.Vote memory v = FlatOwner.Vote(row, address(safe), safe.safeMessageHash(message), true, 0, 0);
        bytes memory sig = StatelessSignerF.sign(key(device), owner.approvalDigest(v));
        packed = pack(bytes.concat(abi.encode(row, uint8(2), address(safe), message, sig.length), sig));
    }

    function accepts(bytes memory packed) private view {
        assertEq(
            IERC1271(address(safe)).isValidSignature(keccak256("application message"), packed),
            IERC1271.isValidSignature.selector
        );
    }

    function test_every_device_pays_alone() public {
        pays(DEVICE, "browser");
        pays(SECOND, "phone");
        pays(LAST, "board");
        pays(DEVICE, "browser");
        assertEq(safe.nonce(), 4);
        assertEq(safe.getThreshold(), 1);
        assertEq(safe.getOwners().length, 1);
    }

    function test_every_device_signs_messages() public view {
        accepts(signs(DEVICE, "browser"));
        accepts(signs(SECOND, "phone"));
        accepts(signs(LAST, "board"));
    }

    /// A device's key pays at its own row only.
    function test_key_of_one_device_is_nothing_at_another_row() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        refused(safe, t, approve(safe, DEVICE, "phone", t));
        refused(safe, t, approve(safe, SECOND, "board", t));
        refused(safe, t, approve(safe, THIRD, "phone", t));
    }

    /// Two devices prepare different payments for one nonce. The Safe takes the first that arrives, and the
    /// other can't be sent later either.
    function test_one_payment_for_each_nonce() public {
        SafeTx memory one = SafeHarness.transfer(RECIPIENT, 1, 0);
        SafeTx memory two = SafeHarness.transfer(RECIPIENT, 2, 0);
        bytes memory browser = approve(safe, DEVICE, "browser", one);
        bytes memory phone = approve(safe, SECOND, "phone", two);
        assertTrue(safe.exec(two, phone));
        assertEq(RECIPIENT.balance, 2);
        refused(safe, one, browser);
        pays(DEVICE, "browser");
        refused(safe, one, browser);
    }

    /// Adding a device leaves the others' approvals valid, also those signed before.
    function test_adding_a_device_keeps_the_others() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory before = approve(safe, SECOND, "phone", t);
        add(THIRD, "tablet");
        assertTrue(safe.exec(t, before));
        pays(THIRD, "tablet");
        pays(DEVICE, "browser");
    }

    /// Removing one device ends its key, with everything it signed before. The others go on, also with what
    /// they signed before. No row is special: the first device can go too.
    function test_removing_one_device_keeps_the_others() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory lost = approve(safe, DEVICE, "browser", t);
        bytes memory kept = approve(safe, SECOND, "phone", t);
        bytes memory message = signs(DEVICE, "browser");
        accepts(message);
        remove(DEVICE);
        refused(safe, t, lost);
        vm.expectRevert();
        IERC1271(address(safe)).isValidSignature(keccak256("application message"), message);
        assertTrue(safe.exec(t, kept));
        pays(LAST, "board");
        remove(LAST);
        pays(SECOND, "phone");
    }

    /// A row can be used again. The old key stays dead there, and the same key granted once more gets a new
    /// registration, so what it signed before its removal stays dead too.
    function test_a_removed_devices_row_can_be_used_again() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory lost = approve(safe, SECOND, "phone", t);
        bytes32 stamp = owner.rowAt(SECOND).stamp;
        remove(SECOND);
        uint256 empty = vm.snapshotState();
        add(SECOND, "new phone");
        refused(safe, t, lost);
        pays(SECOND, "new phone");
        assertTrue(vm.revertToStateAndDelete(empty));
        add(SECOND, "phone");
        assertNotEq(owner.rowAt(SECOND).stamp, stamp);
        refused(safe, t, lost);
        pays(SECOND, "phone");
    }

    /// A paying device pays. It can't add, replace or remove a device, itself included, nor end them all.
    function test_a_device_cannot_change_the_devices() public {
        FlatOwner.Key memory next = payer("thief", address(safe), PAYS);
        FlatOwner.Key memory none;
        bytes memory accept = StatelessSignerF.sign(key("thief"), owner.editDigest(SECOND, THIRD, next, true, DEADLINE));
        FlatOwner.Signed memory issued =
            signed(StatelessSignerF.sign(key("phone"), owner.editDigest(SECOND, THIRD, next, false, DEADLINE)));
        vm.expectRevert(FlatOwner.Forbidden.selector);
        owner.edit(SECOND, THIRD, next, issued, accept, 0);

        uint128[3] memory rows = [DEVICE, SECOND, uint128(0)];
        for (uint256 i; i < rows.length; ++i) {
            issued =
                signed(StatelessSignerF.sign(key("phone"), owner.editDigest(SECOND, rows[i], none, false, DEADLINE)));
            vm.expectRevert(FlatOwner.Forbidden.selector);
            owner.edit(SECOND, rows[i], none, issued, "", 0);
        }
        issued = signed(StatelessSignerF.sign(key("phone"), owner.retireDigest(SECOND, 1, DEADLINE)));
        vm.expectRevert(FlatOwner.NoManager.selector);
        owner.retireGroup(SECOND, 1, issued, 0);
        pays(DEVICE, "browser");
    }

    /// Every grant names the group's head, so two that were signed for one head can't both land. The second
    /// is signed again for the new head.
    function test_two_additions_go_one_after_the_other() public {
        FlatOwner.Key memory tablet = payer("tablet", address(safe), PAYS);
        FlatOwner.Key memory laptop = payer("laptop", address(safe), PAYS);
        (bytes memory a, bytes memory aHeld) = grant(THIRD, "tablet", tablet);
        (bytes memory b, bytes memory bHeld) = grant(FOURTH, "laptop", laptop);
        owner.edit(0, THIRD, tablet, signed(a), aHeld, 0);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, FOURTH, laptop, signed(b), bHeld, 0);
        add(FOURTH, "laptop");
        pays(THIRD, "tablet");
        pays(FOURTH, "laptop");
    }

    /// Two devices of one wallet, each with a key for the same shared Safe. They are one owner there.
    function shareSafe() private returns (ISafe shared) {
        shared = newSafe(2);
        add(DEVICE + SHARED, "browser, shared", address(shared), 8);
        add(SECOND + SHARED, "phone, shared", address(shared), 8);
    }

    /// Removing only a lost device's first row leaves its keys for shared Safes. Its whole block has to go.
    function test_a_lost_device_ends_with_its_whole_block() public {
        ISafe shared = shareSafe();
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory own = approve(safe, SECOND, "phone", t);
        bytes memory lost = approve(shared, SECOND + SHARED, "phone, shared", t);
        remove(SECOND);
        refused(safe, t, own);
        uint256 half = vm.snapshotState();
        assertTrue(shared.exec(t, lost));
        assertTrue(vm.revertToStateAndDelete(half));
        remove(SECOND + SHARED);
        refused(shared, t, lost);
        assertTrue(shared.exec(t, approve(shared, DEVICE + SHARED, "browser, shared", t)));
        pays(DEVICE, "browser");
    }

    /// The manager can approve the removal of a whole block in one step: each following head is computed
    /// from the one before. Out of order they don't land.
    function test_a_block_removed_with_approvals_signed_in_advance() public {
        shareSafe();
        FlatOwner.Head memory head = owner.head(1);
        bytes memory first = removal(SECOND);
        uint256 start = vm.snapshotState();
        remove(SECOND, first);
        FlatOwner.Key memory none;
        head.digest =
            keccak256(abi.encode(keccak256("Winterlock.write.v1"), head.digest, head.epoch, head.writes, SECOND, none));
        head.writes++;
        assertEq(keccak256(abi.encode(owner.head(1))), keccak256(abi.encode(head)));
        bytes memory second = removal(SECOND + SHARED);
        assertTrue(vm.revertToStateAndDelete(start));

        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, SECOND + SHARED, none, signed(second), "", 0);
        remove(SECOND, first);
        remove(SECOND + SHARED, second);
        pays(DEVICE, "browser");
        pays(LAST, "board");
    }

    /// Two devices of one wallet can't make two votes in a shared Safe that wants two owners.
    function test_two_devices_are_one_vote_in_a_shared_safe() public {
        address[] memory members = new address[](2);
        members[0] = address(owner);
        members[1] = address(777);
        ISafe shared = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 2, 3);
        vm.deal(address(shared), 1 ether);
        add(DEVICE + SHARED, "browser, shared", address(shared), 8);
        add(SECOND + SHARED, "phone, shared", address(shared), 8);
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        OwnerSignature[] memory both = new OwnerSignature[](2);
        both[0] = SafeHarness.contractSig(address(owner), envelope(shared, DEVICE + SHARED, "browser, shared", t));
        both[1] = SafeHarness.contractSig(address(owner), envelope(shared, SECOND + SHARED, "phone, shared", t));
        refused(shared, t, SafeHarness.pack(both));
        // The same vote with the other owner's approval passes.
        bytes32 id = shared.hash(t);
        vm.prank(address(777));
        shared.approveHash(id);
        assertTrue(shared.exec(t, withApproved(both[1], address(777))));
    }

    /// Retiring the group ends every device, with every key for a shared Safe, at once.
    function test_retiring_the_group_ends_every_device() public {
        ISafe shared = shareSafe();
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory browser = approve(safe, DEVICE, "browser", t);
        bytes memory board = approve(safe, LAST, "board", t);
        bytes memory late = approve(shared, SECOND + SHARED, "phone, shared", t);
        owner.retireGroup(0, 1, signed(StatelessSignerF.sign(key("manager"), owner.retireDigest(0, 1, DEADLINE))), 0);
        refused(safe, t, browser);
        refused(safe, t, board);
        refused(shared, t, late);
        add(DEVICE, "new browser");
        pays(DEVICE, "new browser");
    }
}

contract FlatDevices141Test is FlatDevicesTest {
    function version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract FlatDevices150Test is FlatDevicesTest {
    function version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
