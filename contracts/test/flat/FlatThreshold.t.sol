// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Enum} from "safe-v1.5.0/libraries/Enum.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {IGuardManager} from "safe-v1.5.0/interfaces/IGuardManager.sol";
import {SafeHarness, SafeTx, OwnerSignature} from "../utils/SafeHarness.sol";
import {TestProfile} from "./FlatOwner.t.sol";
import {Profile, Profiles} from "../../src/flat/Profiles.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner, SafeEnvelope} from "../../src/flat/FlatSafeOwner.sol";
import {DirectOwner} from "./DirectOwner.sol";
import {MemberFixture} from "./Members.sol";
import {Registration, Role} from "../../src/flat/Registration.sol";
import {FlatTransactionGuard} from "../../src/flat/FlatTransactionGuard.sol";
import {DEADLINE, signed} from "./Signed.sol";

/// Two real Safe members with different genesis keys. A deterministic test profile
/// isolates the parser and per-vote policy conditions from the cost of generating
/// signatures. The genesis managers sign with the leanSPHINCS-f stand-in.
abstract contract FlatThresholdTest is MemberFixture {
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

    /// Row 0's signature, whether it is still the genesis manager or a successor.
    function manage(FlatSafeOwner owner, bytes32 digest) private returns (bytes memory) {
        FlatOwner.Key memory k = owner.rowAt(0).key;
        return k.profile == Profiles.LEAN_SPHINCS_F ? standIn(k.material, digest) : proof(k.material, digest);
    }

    function grant(FlatSafeOwner owner, uint128 row, bytes32 profile) private {
        FlatOwner.Key memory k = FlatOwner.Key(profile, "member", address(safe), 0, 0, 8);
        owner.edit(
            0,
            row,
            k,
            signed(manage(owner, owner.editDigest(0, row, k, false, DEADLINE))),
            proof("member", owner.editDigest(0, row, k, true, DEADLINE)),
            0
        );
    }

    function sign(FlatSafeOwner owner, uint128 row, SafeTx memory t) private view returns (OwnerSignature memory) {
        FlatOwner.Vote memory v = FlatOwner.Vote(row, address(safe), safe.hash(t), false, t.nonce, 0);
        bytes memory sig = proof("member", owner.approvalDigest(v));
        return SafeHarness.contractSig(
            address(owner),
            bytes.concat(abi.encode(row, uint8(0), address(safe)), SafeHarness.words(t), abi.encode(sig.length), sig)
        );
    }

    function bundle(SafeTx memory t, uint128 first, uint128 second) private view returns (bytes memory) {
        return SafeHarness.pack(sign(a, first, t), sign(b, second, t));
    }

    function setUp() public {
        deployShared();
        address adapter = address(new TestProfile());
        p = Profile(adapter, adapter.codehash, address(0), 0, "P", false);
        q = Profile(adapter, adapter.codehash, address(0), 0, "Q", false);
        a = newMember("admin a");
        b = newMember("admin b");
        join();
    }

    /// keccak256 of the first 45 bytes of an account's code.
    function proxyHash(address account) private view returns (bytes32 hash) {
        bytes memory code = account.code;
        assertGe(code.length, 45);
        assembly ("memory-safe") {
            hash := keccak256(add(code, 32), 45)
        }
    }

    function join() private {
        address[] memory members = new address[](2);
        members[0] = address(a);
        members[1] = address(b);
        safe = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 2, 2);
        vm.deal(address(safe), 1 ether);
        for (uint256 i = 0; i < members.length; ++i) {
            FlatSafeOwner owner = FlatSafeOwner(members[i]);
            // The test profiles are not the members' genesis profile: enable both.
            owner.configure(0, p, true, signed(manage(owner, owner.configureDigest(0, p.id(), true, DEADLINE))), 0);
            owner.configure(0, q, true, signed(manage(owner, owner.configureDigest(0, q.id(), true, DEADLINE))), 0);
            grant(owner, 1, p.id());
            grant(owner, 2, q.id());
        }
        bytes32[] memory allowed = new bytes32[](1);
        allowed[0] = Registration.fact(Role.Transaction, p.id());
        guard = new FlatTransactionGuard(address(safe), keccak256(proxyOf(implementation)), 0, allowed);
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
            signed(manage(a, a.editDigest(0, row, k, false, DEADLINE))),
            proof(k.material, a.editDigest(0, row, k, true, DEADLINE)),
            0
        );
        SafeTx memory t = SafeHarness.transfer(address(777), 1, 1);
        {
            FlatOwner.Vote memory v = FlatOwner.Vote(row, address(safe), safe.hash(t), false, t.nonce, 0);
            bytes memory sig = proof(k.material, a.approvalDigest(v));
            OwnerSignature memory vote = SafeHarness.contractSig(
                address(a),
                bytes.concat(
                    abi.encode(row, uint8(0), address(safe)), SafeHarness.words(t), abi.encode(sig.length), sig
                )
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
            a.isValidSignature(digest, bytes.concat(abi.encode(row, uint8(2), address(safe), message, sig.length), sig));
        }

        bytes memory oldVotes = bundle(t, 1, 1);
        FlatOwner.Plan memory next = FlatOwner.Plan(2, 0, p.id(), "successor");
        a.reset(
            row,
            next,
            signed(proof(k.material, a.resetDigest(row, next, false, DEADLINE))),
            signed(proof(next.material, a.resetDigest(row, next, true, DEADLINE)))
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

    function expectSignature(SafeTx memory t, OwnerSignature memory part) private {
        bytes memory input;
        if (keccak256(bytes(version())) == keccak256("v1.4.1")) {
            bytes32 body = keccak256(bytes.concat(SafeEnvelope.TX_TYPE, SafeHarness.words(t)));
            bytes memory data = bytes.concat(hex"1901", safe.domainSeparator(), body);
            assertEq(keccak256(data), safe.hash(t));
            input = abi.encodeWithSignature("isValidSignature(bytes,bytes)", data, part.data);
        } else {
            input = abi.encodeWithSignature("isValidSignature(bytes32,bytes)", safe.hash(t), part.data);
        }
        vm.expectCall(part.owner, input);
    }

    function test_counted_envelopes_and_bundle_reach_the_expected_calls() public {
        SafeTx memory t = SafeHarness.transfer(address(777), 1, 1);
        OwnerSignature memory first = sign(a, 1, t);
        OwnerSignature memory second = sign(b, 1, t);
        bytes memory signatures = SafeHarness.pack(first, second);
        expectSignature(t, first);
        expectSignature(t, second);
        vm.expectCall(
            address(guard),
            abi.encodeCall(
                FlatTransactionGuard.checkTransaction,
                (
                    t.to,
                    t.value,
                    t.data,
                    Enum.Operation(t.operation),
                    t.safeTxGas,
                    t.baseGas,
                    t.gasPrice,
                    t.gasToken,
                    payable(t.refundReceiver),
                    signatures,
                    address(this)
                )
            )
        );
        assertTrue(safe.exec(t, signatures));
        assertEq(safe.nonce(), 2);
    }

    function test_safe_offsets_can_skip_a_byte_but_guard_requires_contiguous_envelopes() public {
        SafeTx memory t = SafeHarness.transfer(address(777), 1, 1);
        bytes memory valid = bundle(t, 1, 1);
        // Keep both signatures intact. Move both length words and envelopes one byte to the right.
        bytes memory gap = bytes.concat(valid, hex"00");
        for (uint256 i = valid.length; i > 130; --i) {
            gap[i] = valid[i - 1];
        }
        gap[130] = 0xff;
        assembly ("memory-safe") {
            // Skip the bytes length word and each header's 32-byte owner field.
            mstore(add(gap, 64), add(mload(add(gap, 64)), 1))
            mstore(add(gap, 129), add(mload(add(gap, 129)), 1))
        }
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        safe.exec(t, gap);
        assertEq(safe.nonce(), 1);
        assertEq(address(777).balance, 0);
        assertTrue(safe.exec(t, valid));
    }

    /// Members differ in their key, so in their code, but share the pinned proxy.
    function test_members_with_different_keys_are_both_counted() public {
        assertEq(address(a).code.length, 77);
        assertEq(address(b).code.length, 77);
        assertNotEq(address(a).codehash, address(b).codehash);
        assertEq(proxyHash(address(a)), guard.memberProxy());
        assertEq(proxyHash(address(b)), guard.memberProxy());
        assertEq(a.rowAt(0).key.material, bytes32("admin a"));
        assertEq(b.rowAt(0).key.material, bytes32("admin b"));
        SafeTx memory t = SafeHarness.transfer(address(777), 1, 1);
        assertTrue(safe.exec(t, bundle(t, 1, 1)));
        assertEq(address(777).balance, 1);
    }

    /// An owner with its own genesis has valid votes but is never a member.
    function test_direct_owner_is_not_counted() public {
        DirectOwner d = new DirectOwner(p, "admin d");
        address[] memory members = new address[](2);
        members[0] = address(a);
        members[1] = address(d);
        safe = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 2, 3);
        vm.deal(address(safe), 1 ether);
        grant(a, 3, p.id());
        grant(d, 1, p.id());
        bytes32[] memory allowed = new bytes32[](1);
        allowed[0] = Registration.fact(Role.Transaction, p.id());
        guard = new FlatTransactionGuard(address(safe), keccak256(proxyOf(implementation)), 0, allowed);
        SafeTx memory install =
            SafeHarness.call(address(safe), abi.encodeCall(IGuardManager.setGuard, (address(guard))), 0);
        assertTrue(safe.exec(install, SafeHarness.pack(sign(a, 3, install), sign(d, 1, install))));
        SafeTx memory t = SafeHarness.transfer(address(777), 1, 1);
        bytes memory votes = SafeHarness.pack(sign(a, 3, t), sign(d, 1, t));
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        safe.exec(t, votes);
        assertEq(safe.nonce(), 1);
        assertEq(address(777).balance, 0);
        // Without the guard, the same votes pass.
        vm.prank(address(safe));
        IGuardManager(address(safe)).setGuard(address(0));
        assertTrue(safe.exec(t, votes));
        assertEq(address(777).balance, 1);
    }

    function test_other_runtime_rejected_after_two_valid_owner_calls() public {
        bytes32[] memory allowed = new bytes32[](1);
        allowed[0] = Registration.fact(Role.Transaction, p.id());
        // The same implementation code at another address names another proxy.
        address copy = address(new FlatSafeOwner());
        assertEq(copy.codehash, implementation.codehash);
        FlatTransactionGuard other = new FlatTransactionGuard(address(safe), keccak256(proxyOf(copy)), 0, allowed);
        SafeTx memory change =
            SafeHarness.call(address(safe), abi.encodeCall(IGuardManager.setGuard, (address(other))), 1);
        assertTrue(safe.exec(change, bundle(change, 1, 1)));
        SafeTx memory t = SafeHarness.transfer(address(777), 1, 2);
        bytes memory valid = bundle(t, 1, 1);
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        safe.exec(t, valid);
        assertEq(safe.nonce(), 2);
        assertEq(address(777).balance, 0);
    }

    // Isolate the hook using the nonce already advanced by the installation transaction.
    function probe(bytes memory signatures) private {
        vm.prank(address(safe));
        guard.checkTransaction(
            address(0), 0, "", Enum.Operation.Call, 0, 0, 0, address(0), payable(address(0)), signatures, address(0)
        );
    }

    function test_hook_rejects_ecdsa_modes_and_noncanonical_owner() public {
        bytes memory signatures = bundle(SafeHarness.transfer(address(777), 1, 0), 1, 1);
        probe(signatures);
        signatures[64] = bytes1(uint8(27));
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        probe(signatures);
        signatures[64] = bytes1(uint8(31));
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        probe(signatures);
        signatures[64] = 0;
        signatures[0] = 0xff;
        // Solidity's address decoder rejects nonzero high bits.
        vm.expectRevert();
        probe(signatures);
    }

    function test_retired_row_fails_hook_and_new_safe_attempt() public {
        uint128 row = 1 << 64;
        grant(a, row, p.id());
        bytes memory prior = bundle(SafeHarness.transfer(address(777), 1, 0), row, 1);
        probe(prior);
        SafeTx memory t = SafeHarness.transfer(address(777), 1, 1);
        bytes memory next = bundle(t, row, 1);
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        probe(next);
        a.retireGroup(0, 1, signed(manage(a, a.retireDigest(0, 1, DEADLINE))), 0);
        assertEq(a.rowAt(row).stamp, bytes32(0));
        vm.expectRevert(FlatTransactionGuard.PolicyDenied.selector);
        probe(prior);
        vm.expectRevert(FlatOwner.Forbidden.selector);
        safe.exec(t, next);
        assertEq(safe.nonce(), 1);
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
