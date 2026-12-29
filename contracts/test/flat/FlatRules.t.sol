// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {Profile, Profiles, LeanSphincsProfile} from "../../src/flat/Profiles.sol";
import {SafeHarness, SafeTx} from "../utils/SafeHarness.sol";
import {SignerFixture} from "./FlatSigner.t.sol";
import {DirectOwner} from "./DirectOwner.sol";
import {DEADLINE, signed} from "./Signed.sol";
import {Vm} from "forge-std/Test.sol";

/// Reaches the vote below the Safe envelope, which other consumers of FlatOwner could do.
contract VoteOwner is DirectOwner {
    constructor(Profile memory first, bytes32 material) DirectOwner(first, material) {}

    function vote(Vote memory v, bytes calldata proof) external view returns (bytes32 profile, bytes32 stamp) {
        return _vote(v, proof);
    }
}

/// Answers every call with the bytes it was given.
contract Answers {
    bytes private answer;

    constructor(bytes memory a) {
        answer = a;
    }

    fallback() external {
        bytes memory a = answer;
        assembly ("memory-safe") {
            return(add(a, 32), mload(a))
        }
    }
}

/// The owner's own rules, one refusal at a time. Every verifier accepts every signature here, so nothing but the
/// rule under test refuses. Each case changes one thing in a call that succeeds.
contract FlatRulesTest is SignerFixture {
    using Profiles for Profile;

    bytes32 constant ROOT = bytes32(bytes24(keccak256("tree")));
    uint128 constant SEED = 77;
    address constant SAFE = address(0x5AFE);
    uint128 constant TREE = DEVICE + 1;

    function setUp() public {
        deployAll();
        vm.mockCall(Profiles.leanSphincsF().dependency, bytes(""), abi.encode(uint256(1)));
        vm.mockCall(Profiles.leanSphincs160().dependency, bytes(""), abi.encode(uint256(1)));
        vm.mockCall(Profiles.d6().dependency, bytes(""), abi.encode(ROOT));
        owner.configure(0, Profiles.d6(), true, signed(fProof()), 0);
    }

    function fProof() internal pure returns (bytes memory) {
        return new bytes(4660);
    }

    function d6Proof(uint256 height) internal pure returns (bytes memory) {
        return bytes.concat(ROOT, bytes32(uint256(SEED)), new bytes(1176 + 24 * height));
    }

    function edit(uint128 signer, uint128 target, FlatOwner.Key memory next, bytes memory possession) internal {
        owner.edit(signer, target, next, signed(fProof()), possession, 0);
    }

    function refuses(uint128 signer, uint128 target, FlatOwner.Key memory next, bytes memory possession, bytes4 why)
        internal
    {
        vm.expectRevert(why);
        owner.edit(signer, target, next, signed(fProof()), possession, 0);
    }

    function key(bytes32 profile, address scope, uint64 start, uint8 height, uint8 rights)
        internal
        pure
        returns (FlatOwner.Key memory)
    {
        return FlatOwner.Key(profile, "material", scope, start, height, rights);
    }

    function tree(uint64 start, uint8 height) internal pure returns (FlatOwner.Key memory k) {
        k = FlatOwner.Key(Profiles.D6, Profiles.d6Key(ROOT, SEED), SAFE, start, height, 8);
    }

    // --- keys ---

    function test_a_reusable_key_needs_every_field_in_order() public {
        edit(0, 5, key(F, address(0), 0, 0, 3), fProof());
        FlatOwner.Key memory k = key(F, address(0), 0, 0, 3);
        k.material = 0;
        refuses(0, 6, k, fProof(), FlatOwner.InvalidKey.selector);
        refuses(0, 6, key(F, address(0), 0, 0, 0), fProof(), FlatOwner.InvalidKey.selector);
        refuses(0, 6, key(F, address(0), 0, 0, 33), fProof(), FlatOwner.InvalidKey.selector);
        refuses(0, 6, key(F, address(0), 1, 0, 3), fProof(), FlatOwner.InvalidKey.selector);
        refuses(0, 6, key(F, address(0), 0, 1, 3), fProof(), FlatOwner.InvalidKey.selector);
        // Management and recovery are for every account.
        refuses(0, 6, key(F, SAFE, 0, 0, 1), fProof(), FlatOwner.InvalidKey.selector);
        refuses(0, 6, key(F, SAFE, 0, 0, 32), fProof(), FlatOwner.InvalidKey.selector);
        edit(0, 6, key(F, SAFE, 0, 0, 30), fProof());
        edit(0, 7, key(F, address(0), 0, 0, 32), fProof());
    }

    function test_a_one_time_key_needs_every_field_in_order() public {
        edit(0, TREE, tree(3, 4), "");
        FlatOwner.Key memory k = tree(3, 4);
        k.height = 0;
        refuses(0, TREE + 1, k, "", FlatOwner.InvalidKey.selector);
        k.height = 65;
        refuses(0, TREE + 1, k, "", FlatOwner.InvalidKey.selector);
        k.height = 64;
        edit(0, TREE + 2, k, "");
        k = tree(3, 4);
        k.scope = address(0);
        refuses(0, TREE + 1, k, "", FlatOwner.InvalidKey.selector);
        for (uint8 rights = 1; rights <= 32; ++rights) {
            k = tree(3, 4);
            k.rights = rights;
            if (rights != 8) refuses(0, TREE + 1, k, "", FlatOwner.InvalidKey.selector);
        }
        // It proves no possession, and a proof that nobody checks is refused.
        refuses(0, TREE + 1, tree(3, 4), hex"00", FlatOwner.InvalidProof.selector);
    }

    function test_removal_takes_a_blank_key_and_nothing_else() public {
        edit(0, DEVICE, key(F, SAFE, 0, 0, 8), fProof());
        FlatOwner.Key memory blank;
        refuses(0, DEVICE, blank, hex"00", FlatOwner.InvalidKey.selector);
        blank.material = "left over";
        refuses(0, DEVICE, blank, "", FlatOwner.InvalidKey.selector);
        blank.material = 0;
        blank.rights = 1;
        refuses(0, DEVICE, blank, "", FlatOwner.InvalidKey.selector);
        blank.rights = 0;
        refuses(0, DEVICE + 9, blank, "", FlatOwner.InvalidKey.selector);
        edit(0, DEVICE, blank, "");
        refuses(0, DEVICE, blank, "", FlatOwner.InvalidKey.selector);
    }

    // --- who may write what ---

    function test_a_key_that_rotates_itself_keeps_its_rights_and_scope() public {
        edit(0, DEVICE, key(F, SAFE, 0, 0, 26), fProof()); // rotate, pay, sign messages
        edit(DEVICE, DEVICE, key(F, SAFE, 0, 0, 26), fProof());
        refuses(DEVICE, DEVICE, key(F, SAFE, 0, 0, 30), fProof(), FlatOwner.Forbidden.selector);
        refuses(DEVICE, DEVICE, key(F, address(0x1), 0, 0, 26), fProof(), FlatOwner.Forbidden.selector);
        refuses(DEVICE, DEVICE, key(F, address(0), 0, 0, 26), fProof(), FlatOwner.Forbidden.selector);
        edit(0, DEVICE, key(F, SAFE, 0, 0, 24), fProof());
        refuses(DEVICE, DEVICE, key(F, SAFE, 0, 0, 24), fProof(), FlatOwner.Forbidden.selector);
    }

    function test_a_device_issues_only_trees_for_its_safe_in_its_group() public {
        edit(0, DEVICE, key(F, SAFE, 0, 0, 12), fProof()); // issue and pay
        edit(DEVICE, TREE, tree(0, 4), "");
        refuses(DEVICE, TREE, tree(16, 4), "", FlatOwner.Forbidden.selector); // not empty
        refuses(DEVICE, 2 << 64, tree(0, 4), "", FlatOwner.Forbidden.selector); // another group
        refuses(DEVICE, TREE + 1, key(F, SAFE, 0, 0, 8), fProof(), FlatOwner.Forbidden.selector); // reusable
        FlatOwner.Key memory k = tree(0, 4);
        k.scope = address(0x1);
        refuses(DEVICE, TREE + 1, k, "", FlatOwner.Forbidden.selector);
        FlatOwner.Key memory blank;
        refuses(DEVICE, TREE, blank, "", FlatOwner.Forbidden.selector);
        edit(0, DEVICE, key(F, SAFE, 0, 0, 4), fProof()); // issue without pay
        refuses(DEVICE, TREE + 1, tree(0, 4), "", FlatOwner.Forbidden.selector);
        edit(0, DEVICE, key(F, SAFE, 0, 0, 8), fProof()); // pay without issue
        refuses(DEVICE, TREE + 1, tree(0, 4), "", FlatOwner.Forbidden.selector);
        edit(0, DEVICE, key(F, address(0), 0, 0, 12), fProof()); // for every account
        edit(DEVICE, TREE + 1, k, "");
    }

    // --- types ---

    function test_configure_refuses_what_is_admitted_or_missing() public {
        vm.expectRevert(FlatOwner.Inactive.selector);
        owner.configure(0, Profiles.d6(), true, signed(fProof()), 0);
        address adapter = address(new LeanSphincsProfile());
        Profile memory p = Profile(adapter, adapter.codehash, address(0), 0, "p", false);
        uint256 clean = vm.snapshotState();
        owner.configure(0, p, true, signed(fProof()), 0);
        vm.revertToState(clean);
        vm.etch(adapter, "");
        vm.expectRevert(FlatOwner.Inactive.selector);
        owner.configure(0, p, true, signed(fProof()), 0);
        // Retiring needs neither the code nor an admission, and it is for good.
        owner.configure(0, p, false, signed(fProof()), 0);
        assertTrue(owner.retired(p.id()));
        vm.expectRevert(FlatOwner.Inactive.selector);
        owner.configure(0, p, false, signed(fProof()), 0);
    }

    // --- reset ---

    function reset(FlatOwner.Plan memory next, bytes4 why, bytes memory acceptance) internal {
        if (why != 0) vm.expectRevert(why);
        owner.reset(0, next, signed(fProof()), signed(acceptance));
    }

    function test_reset_needs_another_reusable_key_of_an_admitted_type() public {
        bytes4 bad = FlatOwner.InvalidKey.selector;
        reset(FlatOwner.Plan(2, 0, F, 0), bad, fProof());
        reset(FlatOwner.Plan(2, 0, Profiles.D6, Profiles.d6Key(ROOT, SEED)), bad, d6Proof(1));
        reset(FlatOwner.Plan(2, 0, F, MANAGER), bad, fProof()); // the releasing key itself
        reset(FlatOwner.Plan(1, 0, F, "next"), bad, fProof());
        reset(FlatOwner.Plan((1 << 32) + 2, 0, F, "next"), bad, fProof());
        bytes memory l160 = bytes.concat(pk("next"), new bytes(6772));
        reset(FlatOwner.Plan(2, 0, F, "next"), 0, fProof());
        assertEq(owner.era(), 2);
        // In the new era leanSPHINCS:160-v1 is not admitted, so no successor can have it.
        reset(FlatOwner.Plan(3, 0, L160, material("next")), FlatOwner.Inactive.selector, l160);
        owner.configure(0, Profiles.leanSphincs160(), true, signed(fProof()), 0);
        reset(FlatOwner.Plan(3, 0, L160, material("next")), 0, l160);
        assertEq(owner.rowAt(0).key.material, material("next"));
    }

    // --- votes ---

    function ask(uint128 row, uint8 kind, uint256 nonce, bytes memory proof) internal returns (bool ok, bytes4 why) {
        bytes memory call;
        if (kind == 2) {
            bytes32 body = keccak256("a message");
            bytes32 digest = keccak256(
                abi.encodePacked(
                    hex"1901", domain(), keccak256(abi.encode(keccak256("SafeMessage(bytes message)"), body))
                )
            );
            call = abi.encodeWithSelector(
                bytes4(0x1626ba7e), digest, bytes.concat(abi.encode(row, kind, SAFE, body, proof.length), proof)
            );
        } else {
            SafeTx memory t = SafeHarness.transfer(address(1), 1, nonce);
            bytes32 typeHash = keccak256(
                "SafeTx(address to,uint256 value,bytes data,uint8 operation,uint256 safeTxGas,uint256 baseGas,uint256 gasPrice,address gasToken,address refundReceiver,uint256 nonce)"
            );
            bytes32 digest = keccak256(
                abi.encodePacked(hex"1901", domain(), keccak256(bytes.concat(typeHash, SafeHarness.words(t))))
            );
            call = abi.encodeWithSelector(
                bytes4(0x1626ba7e),
                digest,
                bytes.concat(abi.encode(row, kind, SAFE), SafeHarness.words(t), abi.encode(proof.length), proof)
            );
        }
        vm.prank(address(0));
        bytes memory answer;
        (ok, answer) = address(owner).staticcall(call);
        if (!ok && answer.length >= 4) why = bytes4(answer);
    }

    function domain() internal view returns (bytes32) {
        return keccak256(
            abi.encode(keccak256("EIP712Domain(uint256 chainId,address verifyingContract)"), block.chainid, SAFE)
        );
    }

    function yes(uint128 row, uint8 kind, uint256 nonce, bytes memory proof) internal {
        (bool ok,) = ask(row, kind, nonce, proof);
        assertTrue(ok);
    }

    function no(uint128 row, uint8 kind, uint256 nonce, bytes memory proof, bytes4 expected) internal {
        (bool ok, bytes4 why) = ask(row, kind, nonce, proof);
        assertFalse(ok);
        assertEq(why, expected);
    }

    function test_a_right_to_pay_signs_no_message_and_the_other_way_round() public {
        bytes4 forbidden = FlatOwner.Forbidden.selector;
        edit(0, DEVICE, key(F, SAFE, 0, 0, 8), fProof());
        yes(DEVICE, 0, 5, fProof());
        no(DEVICE, 2, 0, fProof(), forbidden);
        no(DEVICE, 1, 5, fProof(), forbidden); // the second leaf is for one-time keys
        edit(0, DEVICE, key(F, SAFE, 0, 0, 16), fProof());
        no(DEVICE, 0, 5, fProof(), forbidden);
        yes(DEVICE, 2, 0, fProof());
        // Managing, rotating, issuing and recovering approve nothing.
        for (uint8 rights = 1; rights <= 32; ++rights) {
            if (rights & 24 != 0) continue;
            edit(0, DEVICE, key(F, address(0), 0, 0, rights), fProof());
            no(DEVICE, 0, 5, fProof(), forbidden);
            no(DEVICE, 2, 0, fProof(), forbidden);
        }
        // Another Safe's key.
        edit(0, DEVICE, key(F, address(0x1), 0, 0, 24), fProof());
        no(DEVICE, 0, 5, fProof(), forbidden);
        no(DEVICE, 2, 0, fProof(), forbidden);
    }

    /// Height 4 has 16 leaves, two for each of the nonces 3 to 10.
    function test_a_tree_covers_its_nonces_and_no_message() public {
        bytes4 forbidden = FlatOwner.Forbidden.selector;
        edit(0, TREE, tree(3, 4), "");
        no(TREE, 0, 2, d6Proof(4), forbidden);
        for (uint256 nonce = 3; nonce <= 10; ++nonce) {
            yes(TREE, 0, nonce, d6Proof(4));
            yes(TREE, 1, nonce, d6Proof(4));
        }
        no(TREE, 0, 11, d6Proof(4), forbidden);
        no(TREE, 1, 11, d6Proof(4), forbidden);
        no(TREE, 0, type(uint256).max, d6Proof(4), forbidden);
        no(TREE, 2, 0, d6Proof(4), forbidden);
        no(TREE, 0, 3, d6Proof(5), FlatOwner.InvalidProof.selector);
    }

    function test_the_envelope_has_three_kinds_and_a_bounded_proof() public {
        edit(0, DEVICE, key(F, SAFE, 0, 0, 24), fProof());
        yes(DEVICE, 0, 0, fProof());
        // These two end in the parser, before any rule of the owner: no error data.
        no(DEVICE, 3, 0, fProof(), 0);
        no(DEVICE, 0, 0, new bytes(32769), 0);
        no(DEVICE, 0, 0, new bytes(32768), FlatOwner.InvalidProof.selector);
    }

    function test_votes_below_the_envelope() public {
        VoteOwner v = new VoteOwner(Profiles.leanSphincsF(), "genesis");
        FlatOwner.Key memory k = key(F, address(0), 0, 0, 24);
        v.edit(0, DEVICE, k, signed(fProof()), fProof(), 0);
        v.vote(FlatOwner.Vote(DEVICE, SAFE, "digest", false, 0, 0), fProof());
        vm.expectRevert(FlatOwner.Forbidden.selector);
        v.vote(FlatOwner.Vote(DEVICE, address(0), "digest", false, 0, 0), fProof());
        v.configure(0, Profiles.d6(), true, signed(fProof()), 0);
        v.edit(0, TREE, tree(0, 4), signed(fProof()), "", 0);
        v.vote(FlatOwner.Vote(TREE, SAFE, "digest", false, 0, 1), d6Proof(4));
        vm.expectRevert(FlatOwner.Forbidden.selector);
        v.vote(FlatOwner.Vote(TREE, SAFE, "digest", false, 0, 2), d6Proof(4));
    }

    // --- built-in checks, with verifiers that accept everything ---

    function check(uint8 code, bytes32 k, uint64 index, uint8 height, bytes calldata proof)
        external
        view
        returns (bool)
    {
        return Profiles.checkBuiltin(code, k, "digest", index, height, proof);
    }

    function test_the_built_in_checks_do_not_rely_on_the_verifier() public view {
        assertTrue(this.check(1, "k", 0, 0, fProof()));
        assertFalse(this.check(1, "k", 1, 0, fProof()));
        assertFalse(this.check(1, "k", 0, 1, fProof()));
        assertFalse(this.check(1, "k", 0, 0, new bytes(4659)));
        assertFalse(this.check(1, "k", 0, 0, new bytes(4661)));

        bytes memory p = bytes.concat(pk("a"), new bytes(6772));
        assertTrue(this.check(2, material("a"), 0, 0, p));
        assertFalse(this.check(2, material("b"), 0, 0, p));
        assertFalse(this.check(2, material("a"), 1, 0, p));
        assertFalse(this.check(2, material("a"), 0, 1, p));
        assertFalse(this.check(2, material("a"), 0, 0, bytes.concat(p, hex"00")));
        assertFalse(this.check(2, material("a"), 0, 0, bytes.concat(pk("a"), new bytes(6771))));

        bytes32 k = Profiles.d6Key(ROOT, SEED);
        assertTrue(this.check(3, k, 15, 4, d6Proof(4)));
        assertFalse(this.check(3, k, 16, 4, d6Proof(4)));
        assertFalse(this.check(3, k, 0, 0, d6Proof(0)));
        assertTrue(this.check(3, k, type(uint64).max, 64, d6Proof(64)));
        assertFalse(this.check(3, k, 0, 65, d6Proof(65)));
        assertFalse(this.check(3, k, 0, 4, d6Proof(5)));
        assertFalse(this.check(3, Profiles.d6Key(ROOT, SEED + 1), 0, 4, d6Proof(4)));
        // Seed bits above 128 and root bits below 64 are no part of the key, so they must be zero.
        bytes memory rest = new bytes(1176 + 24 * 4);
        assertFalse(this.check(3, k, 0, 4, bytes.concat(ROOT, bytes32(uint256(SEED) | 1 << 128), rest)));
        bytes32 low = bytes32(uint256(ROOT) | 1);
        assertFalse(this.check(3, Profiles.d6Key(low, SEED), 0, 4, bytes.concat(low, bytes32(uint256(SEED)), rest)));
    }

    /// A verifier that answers zero for a tree of root zero would make every signature of it valid.
    function test_a_zero_root_is_no_tree() public {
        vm.mockCall(Profiles.d6().dependency, bytes(""), abi.encode(uint256(0)));
        bytes memory proof = bytes.concat(bytes32(0), bytes32(uint256(SEED)), new bytes(1176 + 24 * 4));
        assertFalse(this.check(3, Profiles.d6Key(0, SEED), 0, 4, proof));
    }

    /// Nor is one with bits below its 24 bytes, whatever the verifier answers.
    function test_a_root_with_low_bits_is_no_tree() public {
        bytes32 low = bytes32(uint256(ROOT) | 1);
        vm.mockCall(Profiles.d6().dependency, bytes(""), abi.encode(low));
        bytes memory proof = bytes.concat(low, bytes32(uint256(SEED)), new bytes(1176 + 24 * 4));
        assertFalse(this.check(3, Profiles.d6Key(low, SEED), 0, 4, proof));
    }

    /// The word that a failed call leaves in memory is the caller's own input or an old value: it is no answer.
    function test_a_failed_or_odd_answer_is_a_refusal() public {
        address f = Profiles.leanSphincsF().dependency;
        vm.mockCallRevert(f, bytes(""), abi.encode(uint256(1)));
        assertFalse(this.check(1, "k", 0, 0, fProof()));
        vm.clearMockedCalls();
        vm.mockCall(f, bytes(""), hex"");
        assertFalse(this.check(1, "k", 0, 0, fProof()));
        vm.mockCall(f, bytes(""), abi.encode(uint256(2)));
        assertFalse(this.check(1, "k", 0, 0, fProof()));
        vm.mockCall(f, bytes(""), abi.encode(uint256(1), uint256(0)));
        assertFalse(this.check(1, "k", 0, 0, fProof()));
        vm.mockCall(f, bytes(""), abi.encodePacked(uint248(0), uint8(1), uint8(1)));
        assertFalse(this.check(1, "k", 0, 0, fProof()));
    }

    function checkStored(Profile memory p, bytes calldata proof) external view returns (bool) {
        return Profiles.check(p, "k", "digest", 0, 0, proof);
    }

    function test_a_stored_profile_needs_its_code_and_a_bounded_proof() public {
        address adapter = address(new Answers(abi.encode(uint256(1))));
        address other = address(new LeanSphincsProfile());
        Profile memory p = Profile(adapter, adapter.codehash, address(0), 0, 0, false);
        assertTrue(this.checkStored(p, new bytes(32768)));
        assertFalse(this.checkStored(p, new bytes(32769)));
        assertFalse(this.checkStored(Profile(adapter, other.codehash, address(0), 0, 0, false), ""));
        assertFalse(this.checkStored(Profile(adapter, adapter.codehash, address(0), "x", 0, false), ""));
        assertTrue(this.checkStored(Profile(adapter, adapter.codehash, other, other.codehash, 0, false), ""));
        assertFalse(this.checkStored(Profile(adapter, adapter.codehash, other, adapter.codehash, 0, false), ""));
        assertFalse(this.checkStored(Profile(address(0xE0A), address(0xE0A).codehash, address(0), 0, 0, false), ""));
    }

    // --- creation ---

    /// Only the exact 77 bytes of a member carry a genesis key.
    function test_code_of_another_length_has_no_genesis() public {
        address copy = address(0xC0DE);
        vm.etch(copy, address(owner).code);
        vm.store(copy, 0, bytes32(uint256(1) << 64));
        assertEq(FlatSafeOwner(copy).rowAt(0).key.material, MANAGER);
        vm.etch(copy, bytes.concat(address(owner).code, hex"00"));
        assertEq(FlatSafeOwner(copy).rowAt(0).key.material, 0);
    }

    /// A direct owner whose first type is not built in names it as every other write does.
    function test_a_genesis_of_another_type_is_named_by_its_id() public {
        Profile memory p = Profiles.leanSphincsF();
        address adapter = address(new LeanSphincsProfile());
        Profile memory other = Profile(adapter, adapter.codehash, p.dependency, p.dependencyRuntime, 0, false);
        vm.recordLogs();
        new DirectOwner(other, "genesis");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        Vm.Log memory last = logs[logs.length - 1];
        assertEq(last.topics[0], FlatOwner.SignerAdded.selector);
        assertEq(last.topics[3], bytes32(uint256(uint160(uint256(other.id())))));
    }

    // --- the Safe's version ---

    function versionAsks(bytes memory answer) internal returns (bytes4 why) {
        bytes32 body = keccak256("a message");
        address account = address(new Answers(answer));
        bytes memory data = abi.encodePacked(
            hex"1901",
            keccak256(
                abi.encode(keccak256("EIP712Domain(uint256 chainId,address verifyingContract)"), block.chainid, account)
            ),
            keccak256(abi.encode(keccak256("SafeMessage(bytes message)"), body))
        );
        vm.prank(address(0));
        (, bytes memory out) = address(owner)
            .staticcall(
                abi.encodeWithSelector(
                    bytes4(0x20c13b0b), data, abi.encode(uint128(99), uint8(2), account, body, uint256(0))
                )
            );
        why = bytes4(out);
    }

    /// What gets past the version check ends at the missing row.
    function test_only_one_short_string_is_a_version() public {
        bytes4 passes = FlatOwner.Forbidden.selector;
        bytes4 refused = FlatOwner.InvalidProof.selector;
        assertEq(versionAsks(abi.encode("1.4.1")), passes);
        assertEq(versionAsks(bytes.concat(abi.encode("1.4.1"), bytes32(0))), refused);
        assertEq(versionAsks(bytes.concat(bytes32(uint256(64)), bytes32(uint256(5)), "1.4.1", bytes27(0))), refused);
        assertEq(versionAsks(bytes.concat(bytes32(uint256(32)), bytes32(uint256(33)), "1.4.1", bytes27(0))), refused);
        assertEq(versionAsks(""), refused);
        string[5] memory old = ["0.1.0", "1.0.0", "1.1.1", "1.2.0", "1.3.0"];
        for (uint256 i; i < old.length; ++i) {
            assertEq(versionAsks(abi.encode(old[i])), refused);
        }
    }
}
