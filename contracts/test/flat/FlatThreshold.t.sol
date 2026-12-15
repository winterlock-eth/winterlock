// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {IGuardManager} from "safe-v1.5.0/interfaces/IGuardManager.sol";
import {SafeHarness, SafeTx, OwnerSignature} from "../utils/SafeHarness.sol";
import {TestProfile} from "./FlatOwner.t.sol";
import {Profile, Profiles} from "../../src/flat/Profiles.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {Registration, Role} from "../../src/flat/Registration.sol";
import {FlatTransactionGuard} from "../../src/flat/FlatTransactionGuard.sol";

/// Two real Safe members. A deterministic test profile isolates the parser
/// and per-vote policy conditions from the cost of generating signatures.
abstract contract FlatThresholdTest is Test {
    using SafeHarness for ISafe;
    using Profiles for Profile;
    FlatSafeOwner a;
    FlatSafeOwner b;
    ISafe safe;
    FlatTransactionGuard guard;
    Profile p;
    Profile q;

    function version() internal pure virtual returns (string memory);

    function proof(bytes32 key, bytes32 digest) private pure returns (bytes memory) {
        return abi.encode(keccak256(abi.encode(key, digest, uint64(0))));
    }

    function grant(FlatSafeOwner owner, uint128 row, bytes32 profile) private {
        FlatOwner.Key memory k = FlatOwner.Key(profile, "member", address(safe), 0, 0, 8);
        owner.edit(
            0,
            row,
            k,
            proof(owner.rowAt(0).key.material, owner.editDigest(0, row, k, false)),
            proof("member", owner.editDigest(0, row, k, true)),
            0
        );
    }

    function sign(FlatSafeOwner owner, uint128 row, SafeTx memory t) private view returns (OwnerSignature memory) {
        FlatOwner.Vote memory v = FlatOwner.Vote(row, address(safe), safe.hash(t), false, t.nonce, 0);
        bytes memory sig = proof("member", owner.approvalDigest(v));
        return SafeHarness.contractSig(
            address(owner), bytes.concat(abi.encode(row, uint8(0)), SafeHarness.words(t), abi.encode(sig.length), sig)
        );
    }

    function bundle(SafeTx memory t, uint128 first, uint128 second) private view returns (bytes memory) {
        return SafeHarness.pack(sign(a, first, t), sign(b, second, t));
    }

    function setUp() public {
        address adapter = address(new TestProfile());
        p = Profile(adapter, adapter.codehash, address(0), 0, "P", false);
        q = Profile(adapter, adapter.codehash, address(0), 0, "Q", false);
        a = new FlatSafeOwner(p, "admin");
        b = new FlatSafeOwner(p, "admin");
        address[] memory members = new address[](2);
        members[0] = address(a);
        members[1] = address(b);
        safe = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 2, 2);
        vm.deal(address(safe), 1 ether);
        for (uint256 i = 0; i < members.length; ++i) {
            FlatSafeOwner owner = FlatSafeOwner(members[i]);
            owner.configure(0, q, true, proof("admin", owner.configureDigest(0, q.id(), true)), 0);
            grant(owner, 1, p.id());
            grant(owner, 2, q.id());
        }
        bytes32[] memory allowed = new bytes32[](1);
        allowed[0] = Registration.fact(Role.Transaction, p.id());
        guard = new FlatTransactionGuard(address(safe), address(a).codehash, 0, allowed);
        SafeTx memory install =
            SafeHarness.call(address(safe), abi.encodeCall(IGuardManager.setGuard, (address(guard))), 0);
        assertTrue(safe.exec(install, bundle(install, 1, 1)));
    }

    function test_recovery_cannot_vote_and_successor_keeps_safe_seat() public {
        uint128 row = 1 << 64;
        FlatOwner.Key memory k = FlatOwner.Key(p.id(), "guardians", address(0), 0, 0, a.RECOVER());
        a.edit(
            0,
            row,
            k,
            proof("admin", a.editDigest(0, row, k, false)),
            proof(k.material, a.editDigest(0, row, k, true)),
            0
        );
        SafeTx memory t = SafeHarness.transfer(address(777), 1, 1);
        {
            FlatOwner.Vote memory v = FlatOwner.Vote(row, address(safe), safe.hash(t), false, t.nonce, 0);
            bytes memory sig = proof(k.material, a.approvalDigest(v));
            OwnerSignature memory vote = SafeHarness.contractSig(
                address(a), bytes.concat(abi.encode(row, uint8(0)), SafeHarness.words(t), abi.encode(sig.length), sig)
            );
            bytes memory both = SafeHarness.pack(vote, sign(b, 1, t));
            vm.expectRevert(FlatOwner.Forbidden.selector);
            safe.exec(t, both);
            assertEq(safe.nonce(), 1);
        }
        {
            bytes32 message = SafeHarness.messageHash(keccak256("message"));
            bytes32 digest = safe.safeMessageHash(message);
            FlatOwner.Vote memory v = FlatOwner.Vote(row, address(safe), digest, true, 0, 0);
            bytes memory sig = proof(k.material, a.approvalDigest(v));
            vm.prank(address(safe));
            vm.expectRevert(FlatOwner.Forbidden.selector);
            a.isValidSignature(digest, bytes.concat(abi.encode(row, uint8(2), message, sig.length), sig));
        }

        bytes memory oldVotes = bundle(t, 1, 1);
        FlatOwner.Plan memory next = FlatOwner.Plan(2, 0, p.id(), "successor");
        a.reset(
            row,
            next,
            proof(k.material, a.resetDigest(row, next, false)),
            proof(next.material, a.resetDigest(row, next, true))
        );
        assertTrue(safe.isOwner(address(a)));
        assertEq(safe.getThreshold(), 2);
        // Even reinstalling the same signer cannot revive the old votes.
        grant(a, 1, p.id());
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        safe.exec(t, oldVotes);
        assertTrue(safe.exec(t, bundle(t, 1, 1)));
        assertEq(address(777).balance, 1);
    }

    function test_both_counted_owners_must_comply() public {
        SafeTx memory t = SafeHarness.transfer(address(777), 1, 1);
        bytes memory first = bundle(t, 2, 1);
        bytes memory second = bundle(t, 1, 2);
        bytes memory valid = bundle(t, 1, 1);
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        safe.exec(t, first);
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        safe.exec(t, second);
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        safe.exec(t, bytes.concat(valid, hex"00"));
        assertEq(safe.nonce(), 1);
        assertTrue(safe.exec(t, valid));
        assertEq(address(777).balance, 1);
    }

    function test_unsupported_approved_hash_vote_rejected() public {
        SafeTx memory t = SafeHarness.transfer(address(777), 1, 1);
        OwnerSignature memory approved =
            OwnerSignature(address(b), false, abi.encodePacked(uint256(uint160(address(b))), uint256(0), uint8(1)));
        bytes memory mixed = SafeHarness.pack(sign(a, 1, t), approved);
        vm.prank(address(b));
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        safe.exec(t, mixed);
        assertEq(safe.nonce(), 1);
    }
}

contract FlatThreshold141Test is FlatThresholdTest {
    function version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract FlatThreshold150Test is FlatThresholdTest {
    function version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
