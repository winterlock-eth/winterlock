// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Vm} from "forge-std/Test.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {LeanSphincs160Deployment} from "../../script/DeployLeanSphincs160.s.sol";
import {ILeanSphincs} from "../../src/interfaces/ILeanSphincs.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {Profile, Profiles} from "../../src/flat/Profiles.sol";
import {SafeHarness, SafeTx, OwnerSignature} from "../utils/SafeHarness.sol";
import {MemberFixture} from "./Members.sol";
import {DEADLINE, signed} from "./Signed.sol";

/// Members with a leanSPHINCS-f manager and payment keys of the built-in leanSPHINCS:160-v1 type. These tests are
/// not about cryptography: both verifiers answer a stand-in for exactly one statement of one key.
/// LeanSphincs160.t.sol and FlatBuiltinCheck.t.sol use real signatures.
abstract contract SignerFixture is MemberFixture {
    bytes32 internal constant MANAGER = keccak256("signer test: manager");
    bytes32 internal constant F = Profiles.LEAN_SPHINCS_F;
    bytes32 internal constant L160 = Profiles.LEAN_SPHINCS_160;
    uint128 internal constant DEVICE = 1 << 64;

    FlatSafeOwner internal owner;

    function deployAll() internal {
        deployShared();
        LeanSphincs160Deployment.deploy();
        owner = newMember(MANAGER);
    }

    /// The 40-byte public key of a name. Its material is the hash.
    function pk(string memory name) internal pure returns (bytes memory) {
        return bytes.concat(bytes20(keccak256(bytes(name))), bytes20(keccak256(bytes.concat("root", bytes(name)))));
    }

    function material(string memory name) internal pure returns (bytes32) {
        return keccak256(pk(name));
    }

    function payer(string memory name, address scope) internal view returns (FlatOwner.Key memory) {
        return FlatOwner.Key(L160, material(name), scope, 0, 0, owner.TX() | owner.MESSAGE());
    }

    /// The verifier's one accepted call for this key and digest.
    function sign160(string memory name, bytes32 digest) internal returns (bytes memory proof) {
        bytes memory sig = new bytes(6772);
        bytes32 tag = keccak256(abi.encode(name, digest));
        assembly ("memory-safe") {
            mstore(add(sig, 32), tag)
        }
        vm.mockCall(
            Profiles.leanSphincs160().dependency,
            abi.encodeCall(ILeanSphincs.verify, (pk(name), bytes.concat(digest, bytes8(0)), sig)),
            abi.encode(true)
        );
        return bytes.concat(pk(name), sig);
    }

    /// The manager's edit of one row, with the new key's proof of possession where it has one.
    function install(uint128 row, FlatOwner.Key memory next, string memory name) internal {
        bytes memory possession;
        if (next.profile != 0) possession = sign160(name, owner.editDigest(0, row, next, true, DEADLINE));
        owner.edit(
            0, row, next, signed(standIn(MANAGER, owner.editDigest(0, row, next, false, DEADLINE))), possession, 0
        );
    }

    function remove(uint128 row) internal {
        FlatOwner.Key memory blank;
        install(row, blank, "");
    }
}

/// The two events of the draft EIP-8571, for a wallet that has a key and looks for its accounts.
contract FlatSignerEventsTest is SignerFixture {
    bytes32 constant ADDED = keccak256("SignerAdded(address,bytes32,address,bytes12)");
    bytes32 constant REMOVED = keccak256("SignerRemoved(address,bytes32,address,bytes12)");

    function setUp() public {
        deployAll();
    }

    /// Only the two events, in order.
    function signers() internal returns (Vm.Log[] memory found) {
        Vm.Log[] memory all = vm.getRecordedLogs();
        uint256 n;
        for (uint256 i; i < all.length; ++i) {
            if (all[i].topics[0] == ADDED || all[i].topics[0] == REMOVED) all[n++] = all[i];
        }
        found = new Vm.Log[](n);
        for (uint256 i; i < n; ++i) {
            found[i] = all[i];
        }
    }

    function check(Vm.Log memory log, bytes32 kind, address member, bytes32 id, address adapter, uint8 rights)
        internal
        pure
    {
        assertEq(log.emitter, member);
        assertEq(log.topics.length, 4);
        assertEq(log.topics[0], kind);
        assertEq(log.topics[1], bytes32(uint256(uint160(member))));
        assertEq(log.topics[2], id);
        assertEq(log.topics[3], bytes32(uint256(uint160(adapter))));
        assertEq(log.data, abi.encode(bytes12(uint96(rights))));
        assertNotEq(rights, 0, "zero would mean a key that may do anything alone");
    }

    /// The topics that EIP-8571 lists in its table of events.
    function test_topics_are_those_of_the_draft() public pure {
        assertEq(ADDED, 0xb5c381e9f55e4f051c36d69994f24c256a03250e628c5ac0cba2c3550b5c6af0);
        assertEq(REMOVED, 0x8efb7c84181672e8c0e7a4d01162cec430eaf19194d23b8d5b2894172f8834f5);
        assertEq(FlatOwner.SignerAdded.selector, ADDED);
        assertEq(FlatOwner.SignerRemoved.selector, REMOVED);
    }

    function test_creation_install_replace_and_remove() public {
        address f = Profiles.leanSphincsF().adapter;
        address l = Profiles.leanSphincs160().adapter;
        vm.recordLogs();
        address member = address(newMember("another manager"));
        Vm.Log[] memory logs = signers();
        assertEq(logs.length, 1);
        check(logs[0], ADDED, member, "another manager", f, 3);

        member = address(owner);
        FlatOwner.Key memory first = payer("phone", address(777));
        install(DEVICE, first, "phone");
        logs = signers();
        assertEq(logs.length, 1);
        check(logs[0], ADDED, member, material("phone"), l, 24);

        // A write over a live key logs both keys.
        FlatOwner.Key memory second = payer("new phone", address(777));
        install(DEVICE, second, "new phone");
        logs = signers();
        assertEq(logs.length, 2);
        check(logs[0], REMOVED, member, material("phone"), l, 24);
        check(logs[1], ADDED, member, material("new phone"), l, 24);

        remove(DEVICE);
        logs = signers();
        assertEq(logs.length, 1);
        check(logs[0], REMOVED, member, material("new phone"), l, 24);

        // The manager's own key moves to the other type: a wallet finds this member from the new words.
        FlatOwner.Key memory next = FlatOwner.Key(L160, material("words"), address(0), 0, 0, 3);
        install(0, next, "words");
        logs = signers();
        assertEq(logs.length, 2);
        check(logs[0], REMOVED, member, MANAGER, f, 3);
        check(logs[1], ADDED, member, material("words"), l, 3);
        assertEq(owner.rowAt(0).key.material, material("words"));
    }

    /// A key of any other type is logged with the end of its profile's ID.
    function test_a_configured_type_names_its_id() public {
        Profile memory p = Profiles.leanSphincsF();
        address adapter = address(0xADA);
        vm.etch(adapter, hex"00");
        vm.mockCall(adapter, bytes(""), abi.encode(true));
        Profile memory other = Profile(adapter, adapter.codehash, p.dependency, p.dependencyRuntime, 0, false);
        bytes32 id = Profiles.id(other);
        owner.configure(0, other, true, signed(standIn(MANAGER, owner.configureDigest(0, id, true, DEADLINE))), 0);
        FlatOwner.Key memory k = FlatOwner.Key(id, "other", address(777), 0, 0, 8);
        vm.recordLogs();
        install(DEVICE, k, "ignored");
        Vm.Log[] memory logs = signers();
        assertEq(logs.length, 1);
        check(logs[0], ADDED, address(owner), "other", address(uint160(uint256(id))), 8);
        remove(DEVICE);
        logs = signers();
        assertEq(logs.length, 1);
        check(logs[0], REMOVED, address(owner), "other", address(uint160(uint256(id))), 8);
    }

    /// A retired group and a reset end rows without an event for each. The logs alone never prove a live key.
    function test_group_retirement_and_reset_log_no_removal() public {
        install(DEVICE, payer("phone", address(777)), "phone");
        vm.recordLogs();
        owner.retireGroup(0, 1, signed(standIn(MANAGER, owner.retireDigest(0, 1, DEADLINE))), 0);
        assertEq(signers().length, 0);
        assertEq(owner.rowAt(DEVICE).stamp, 0);

        // A write over the dead row logs only the new key.
        install(DEVICE, payer("next phone", address(777)), "next phone");
        assertEq(signers().length, 1);

        FlatOwner.Plan memory plan = FlatOwner.Plan(2, 0, F, "successor");
        owner.reset(
            0,
            plan,
            signed(standIn(MANAGER, owner.resetDigest(0, plan, false, DEADLINE))),
            signed(standIn("successor", owner.resetDigest(0, plan, true, DEADLINE)))
        );
        Vm.Log[] memory logs = signers();
        assertEq(logs.length, 1);
        check(logs[0], ADDED, address(owner), "successor", Profiles.leanSphincsF().adapter, 3);
        assertEq(owner.rowAt(DEVICE).stamp, 0);
    }

    /// Nobody lists a manager's key without that key: the new key signs for this member, chain and head.
    function test_a_key_is_listed_only_with_its_own_signature() public {
        FlatOwner.Key memory k = FlatOwner.Key(L160, material("someone else"), address(0), 0, 0, 3);
        FlatOwner.Signed memory grant = signed(standIn(MANAGER, owner.editDigest(0, 5, k, false, DEADLINE)));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, 5, k, grant, "", 0);
        FlatSafeOwner other = newMember("attacker");
        bytes memory elsewhere = sign160("someone else", other.editDigest(0, 5, k, true, DEADLINE));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, 5, k, grant, elsewhere, 0);
    }

    /// The manager of a real member admits a key type of its own: the genuine adapter with a verifier that accepts
    /// everything. It can then list a key it does not have, but the event does not name the genuine type.
    function test_a_look_alike_type_does_not_name_the_genuine_adapter() public {
        address yes = address(0x1E5);
        vm.etch(yes, hex"60015f5260205ff3"); // returns the word 1 for any call
        Profile memory p = Profiles.leanSphincs160();
        Profile memory fake = Profile(p.adapter, p.runtime, yes, yes.codehash, 0, false);
        bytes32 id = Profiles.id(fake);
        owner.configure(0, fake, true, signed(standIn(MANAGER, owner.configureDigest(0, id, true, DEADLINE))), 0);
        FlatOwner.Key memory k = FlatOwner.Key(id, material("victim"), address(0), 0, 0, 3);
        bytes memory anything = bytes.concat(pk("victim"), new bytes(6772));
        vm.recordLogs();
        owner.edit(0, 7, k, signed(standIn(MANAGER, owner.editDigest(0, 7, k, false, DEADLINE))), anything, 0);
        check(signers()[0], ADDED, address(owner), material("victim"), address(uint160(uint256(id))), 3);
        assertNotEq(address(uint160(uint256(id))), p.adapter);
        assertEq(owner.rowAt(7).key.profile, id);
    }

    /// A one-time key signs nothing at its installation, so a manager can name any material in one.
    function test_a_one_time_key_is_listed_without_its_signature() public {
        Profile memory d6 = Profiles.d6();
        owner.configure(0, d6, true, signed(standIn(MANAGER, owner.configureDigest(0, Profiles.D6, true, DEADLINE))), 0);
        FlatOwner.Key memory k = FlatOwner.Key(Profiles.D6, material("victim"), address(777), 0, 3, 8);
        vm.recordLogs();
        owner.edit(0, 7, k, signed(standIn(MANAGER, owner.editDigest(0, 7, k, false, DEADLINE))), "", 0);
        check(signers()[0], ADDED, address(owner), material("victim"), d6.adapter, 8);
    }

    /// leanSPHINCS:160-v1 is admitted from creation without a stored word, can be retired for good, and has to be
    /// admitted again after a reset, like any other type.
    function test_160_is_admitted_from_creation_only() public {
        assertTrue(owner.active(L160));
        Profile memory p = Profiles.leanSphincs160();
        uint256 clean = vm.snapshotState();

        owner.configure(0, p, false, signed(standIn(MANAGER, owner.configureDigest(0, L160, false, DEADLINE))), 0);
        assertFalse(owner.active(L160));
        assertTrue(owner.retired(L160));
        FlatOwner.Signed memory again = signed(standIn(MANAGER, owner.configureDigest(0, L160, true, DEADLINE)));
        vm.expectRevert(FlatOwner.Inactive.selector);
        owner.configure(0, p, true, again, 0);

        vm.revertToState(clean);
        FlatOwner.Plan memory plan = FlatOwner.Plan(2, 0, F, "successor");
        owner.reset(
            0,
            plan,
            signed(standIn(MANAGER, owner.resetDigest(0, plan, false, DEADLINE))),
            signed(standIn("successor", owner.resetDigest(0, plan, true, DEADLINE)))
        );
        assertFalse(owner.active(L160));
        vm.record();
        owner.configure(0, p, true, signed(standIn("successor", owner.configureDigest(0, L160, true, DEADLINE))), 0);
        (, bytes32[] memory writes) = vm.accesses(address(owner));
        assertEq(writes.length, 1, "the admission, and no descriptor");
        assertTrue(owner.active(L160));
    }

    function test_160_needs_its_verifier() public {
        vm.etch(Profiles.leanSphincs160().dependency, "");
        assertFalse(owner.active(L160));
        FlatOwner.Key memory k = payer("phone", address(777));
        FlatOwner.Signed memory grant = signed(standIn(MANAGER, owner.editDigest(0, DEVICE, k, false, DEADLINE)));
        vm.expectRevert(FlatOwner.InvalidKey.selector);
        owner.edit(0, DEVICE, k, grant, "", 0);
    }
}

/// A Safe before 1.4: it asks with a message's raw bytes and never checks that they hash to its digest.
contract OldSafe {
    string public constant VERSION = "1.3.0";

    function ask(FlatSafeOwner owner, bytes calldata data, bytes calldata envelope) external view returns (bytes4) {
        return owner.isValidSignature(data, envelope);
    }
}

/// Any contract that asks a member, such as a verification helper.
contract Reader {
    function ask(FlatSafeOwner owner, bytes32 digest, bytes calldata envelope) external view returns (bytes4) {
        return owner.isValidSignature(digest, envelope);
    }

    function ask(FlatSafeOwner owner, bytes calldata data, bytes calldata envelope) external view returns (bytes4) {
        return owner.isValidSignature(data, envelope);
    }
}

/// A contract wallet that hands the hash it is asked about to its signer unchanged.
contract ForwardingWallet {
    FlatSafeOwner immutable signer;

    constructor(FlatSafeOwner s) {
        signer = s;
    }

    function isValidSignature(bytes32 digest, bytes calldata signature) external view returns (bytes4) {
        return signer.isValidSignature(digest, signature);
    }

    function isValidSignature(bytes calldata data, bytes calldata signature) external view returns (bytes4) {
        signer.isValidSignature(keccak256(data), signature);
        return msg.sig;
    }
}

/// Asking a member from outside its Safe. Safe's Transaction Service does so before it stores a confirmation
/// (safe-eth-py, SafeSignatureContract.is_valid): one eth_call from the zero address with the owner's part of the
/// signatures, through the bytes32 method for Safe 1.5.0 and later and the legacy method for older ones.
abstract contract FlatSignerOutsideTest is SignerFixture {
    using SafeHarness for ISafe;

    bytes4 constant MAGIC = 0x1626ba7e;
    bytes4 constant LEGACY = 0x20c13b0b;
    address constant RECIPIENT = address(0xCAFE);

    ISafe safe;
    ISafe other;

    function version() internal pure virtual returns (string memory);

    function setUp() public {
        deployAll();
        address[] memory members = new address[](1);
        members[0] = address(owner);
        safe = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 1, 1);
        other = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 1, 2);
        vm.deal(address(safe), 1 ether);
        vm.deal(address(other), 1 ether);
        install(DEVICE, payer("phone", address(safe)), "phone");
        install(DEVICE + 1, payer("phone", address(other)), "phone");
    }

    function envelope(uint128 row, ISafe account, SafeTx memory t) internal returns (bytes memory) {
        bytes memory proof = sign160(
            "phone", owner.approvalDigest(FlatOwner.Vote(row, address(account), account.hash(t), false, t.nonce, 0))
        );
        return bytes.concat(
            abi.encode(row, uint8(0), address(account)), SafeHarness.words(t), abi.encode(proof.length), proof
        );
    }

    function preimage(ISafe account, SafeTx memory t) internal view returns (bytes memory) {
        bytes32 typeHash = keccak256(
            "SafeTx(address to,uint256 value,bytes data,uint8 operation,uint256 safeTxGas,uint256 baseGas,uint256 gasPrice,address gasToken,address refundReceiver,uint256 nonce)"
        );
        bytes memory data = abi.encodePacked(
            hex"1901", account.domainSeparator(), keccak256(bytes.concat(typeHash, SafeHarness.words(t)))
        );
        assertEq(keccak256(data), account.hash(t));
        return data;
    }

    function pack(bytes memory vote) internal view returns (bytes memory) {
        OwnerSignature[] memory sigs = new OwnerSignature[](1);
        sigs[0] = SafeHarness.contractSig(address(owner), vote);
        return SafeHarness.pack(sigs);
    }

    /// A read from outside the chain, as a node makes it for an eth_call without a sender.
    function outside(bytes32 digest, bytes memory vote) internal returns (bytes4) {
        vm.prank(address(0));
        return owner.isValidSignature(digest, vote);
    }

    /// The member and a contract wallet whose signer is the member own one Safe. The member's vote is one vote.
    function test_one_vote_does_not_fill_two_owner_slots() public {
        address wallet = address(new ForwardingWallet(owner));
        address[] memory members = new address[](2);
        members[0] = address(owner);
        members[1] = wallet;
        ISafe shared = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 2, 3);
        vm.deal(address(shared), 1 ether);
        install(DEVICE + 2, payer("phone", address(shared)), "phone");
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory vote = envelope(DEVICE + 2, shared, t);
        assertEq(outside(shared.hash(t), vote), MAGIC);
        OwnerSignature memory first = SafeHarness.contractSig(address(owner), vote);
        OwnerSignature memory second = SafeHarness.contractSig(wallet, vote);
        bytes memory both = SafeHarness.pack(first, second);
        vm.expectRevert();
        shared.exec(t, both);
        assertEq(RECIPIENT.balance, 0);
        // With the wallet's own approval on chain in place of the second slot, the same vote pays.
        bytes32 digest = shared.hash(t);
        vm.prank(wallet);
        shared.approveHash(digest);
        second = OwnerSignature(wallet, false, abi.encodePacked(abi.encode(wallet, 0), uint8(1)));
        assertTrue(shared.exec(t, SafeHarness.pack(first, second)));
        assertEq(RECIPIENT.balance, 1);
    }

    function test_the_same_bytes_confirm_outside_and_execute_inside() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory vote = envelope(DEVICE, safe, t);
        bytes32 digest = safe.hash(t);
        bytes memory data = preimage(safe, t);
        vm.prank(address(0));
        assertEq(owner.isValidSignature(digest, vote), MAGIC);
        vm.prank(address(0));
        assertEq(owner.isValidSignature(data, vote), LEGACY);
        assertEq(outside(digest, vote), MAGIC);
        Reader reader = new Reader();
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        reader.ask(owner, digest, vote);

        assertTrue(safe.exec(t, pack(vote)));
        assertEq(RECIPIENT.balance, 1);
        // Outside, the answer is about the key and the transaction. Whether it is spent is the Safe's nonce.
        vm.prank(address(0));
        assertEq(owner.isValidSignature(digest, vote), MAGIC);
        vm.expectRevert();
        safe.exec(t, pack(vote));
    }

    /// A queue holds transactions of later nonces too.
    function test_a_later_nonce_confirms_outside_only() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 7);
        bytes memory vote = envelope(DEVICE, safe, t);
        bytes32 digest = safe.hash(t);
        vm.prank(address(0));
        assertEq(owner.isValidSignature(digest, vote), MAGIC);
        vm.prank(address(safe));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.isValidSignature(digest, vote);
        vm.expectRevert();
        safe.exec(t, pack(vote));
    }

    /// The named Safe gets an answer only while it executes that nonce, so its own view of its signatures
    /// refuses before and after, as before this change.
    function test_the_named_safe_is_answered_only_during_execution() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory vote = envelope(DEVICE, safe, t);
        bytes32 digest = safe.hash(t);
        vm.prank(address(safe));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.isValidSignature(digest, vote);
        assertTrue(safe.exec(t, pack(vote)));
        // Right after it, the nonce still matches: the Safe itself would have to ask.
        vm.prank(address(safe));
        assertEq(owner.isValidSignature(digest, vote), MAGIC);
        SafeTx memory next = SafeHarness.transfer(RECIPIENT, 1, 1);
        assertTrue(safe.exec(next, pack(envelope(DEVICE, safe, next))));
        vm.prank(address(safe));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.isValidSignature(digest, vote);
    }

    /// Naming another Safe does not carry an approval over, for the Safes or for a reader.
    function test_an_envelope_that_names_another_safe() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory vote = envelope(DEVICE, safe, t);
        bytes memory foreign = envelope(DEVICE + 1, other, t);
        bytes32 digest = safe.hash(t);
        vm.expectRevert();
        safe.exec(t, pack(foreign));
        vm.expectRevert();
        other.exec(t, pack(vote));
        vm.prank(address(0));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.isValidSignature(digest, foreign);
        // The bytes of one vote with the other Safe's address in place.
        bytes memory renamed = bytes.concat(vote);
        bytes32 name = bytes32(uint256(uint160(address(other))));
        assembly ("memory-safe") {
            mstore(add(renamed, 96), name)
        }
        vm.prank(address(0));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.isValidSignature(digest, renamed);
        digest = other.hash(t);
        vm.prank(address(0));
        vm.expectRevert(FlatOwner.Forbidden.selector);
        owner.isValidSignature(digest, renamed);
        // A Safe is not fooled by a wrong name for its own transaction either.
        vm.expectRevert();
        other.exec(t, pack(renamed));
        assertEq(RECIPIENT.balance, 0);
    }

    function test_a_removed_key_confirms_nothing() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory vote = envelope(DEVICE, safe, t);
        bytes32 digest = safe.hash(t);
        assertEq(outside(digest, vote), MAGIC);
        remove(DEVICE);
        vm.prank(address(0));
        vm.expectRevert(FlatOwner.Forbidden.selector);
        owner.isValidSignature(digest, vote);
        // The same key again is another registration: the old vote stays dead.
        install(DEVICE, payer("phone", address(safe)), "phone");
        vm.prank(address(0));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.isValidSignature(digest, vote);
    }

    uint128 constant WORDS = 3 << 64;

    function pays(uint128 row, string memory name) internal returns (bool) {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, safe.nonce());
        bytes memory proof =
            sign160(name, owner.approvalDigest(FlatOwner.Vote(row, address(safe), safe.hash(t), false, t.nonce, 0)));
        bytes memory vote = bytes.concat(
            abi.encode(row, uint8(0), address(safe)), SafeHarness.words(t), abi.encode(proof.length), proof
        );
        (bool ok,) = address(safe).call(SafeHarness.execCalldata(t, pack(vote)));
        return ok;
    }

    /// The words give the manager's key and a payment key in a row of its own. New words replace the manager's row
    /// first. The second edit is signed by the new manager under the stamp that the first one gives.
    function test_new_words_replace_the_manager_and_the_words_payment_key() public {
        FlatOwner.Key memory oldPay = payer("old words", address(safe));
        install(WORDS, oldPay, "old words");
        assertTrue(pays(WORDS, "old words"));

        bytes32 next = "new words: manager";
        FlatOwner.Key memory root = FlatOwner.Key(F, next, address(0), 0, 0, 3);
        FlatOwner.Key memory pay = payer("new words", address(safe));
        FlatOwner.Signed memory grant = signed(standIn(MANAGER, owner.editDigest(0, 0, root, false, DEADLINE)));
        bytes memory accept = standIn(next, owner.editDigest(0, 0, root, true, DEADLINE));
        FlatOwner.Signed memory byOld = signed(standIn(MANAGER, owner.editDigest(0, WORDS, pay, false, DEADLINE)));
        bytes memory possessionOld = sign160("new words", owner.editDigest(0, WORDS, pay, true, DEADLINE));

        // The stamp follows from the statement alone, not from the block, so the second edit is signed in advance.
        uint256 before = vm.snapshotState();
        owner.edit(0, 0, root, grant, accept, 0);
        bytes32 stamp = owner.rowAt(0).stamp;
        FlatOwner.Signed memory byNew = signed(standIn(next, owner.editDigest(0, WORDS, pay, false, DEADLINE)));
        bytes memory possession = sign160("new words", owner.editDigest(0, WORDS, pay, true, DEADLINE));
        vm.revertToState(before);
        vm.warp(block.timestamp + 5 minutes);

        // Anyone can send the first edit alone. The old words then still pay, and only the new manager's
        // signature can end that: one by the old manager has died with its row.
        vm.prank(address(0xBAD));
        owner.edit(0, 0, root, grant, accept, 0);
        assertEq(owner.rowAt(0).stamp, stamp);
        assertTrue(pays(WORDS, "old words"));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, WORDS, pay, byOld, possessionOld, 0);
        owner.edit(0, WORDS, pay, byNew, possession, 0);
        assertFalse(pays(WORDS, "old words"));
        assertTrue(pays(WORDS, "new words"));
        // The device paid through all of it.
        assertTrue(pays(DEVICE, "phone"));
    }

    function test_messages() public {
        bytes32 appHash = keccak256("application message");
        bytes32 message = SafeHarness.messageHash(appHash);
        bytes32 digest = safe.safeMessageHash(message);
        bytes memory proof =
            sign160("phone", owner.approvalDigest(FlatOwner.Vote(DEVICE, address(safe), digest, true, 0, 0)));
        bytes memory vote = bytes.concat(abi.encode(DEVICE, uint8(2), address(safe), message, proof.length), proof);
        vm.prank(address(0));
        assertEq(owner.isValidSignature(digest, vote), MAGIC);
        bytes memory data = abi.encodePacked(
            hex"1901", safe.domainSeparator(), keccak256(abi.encode(keccak256("SafeMessage(bytes message)"), message))
        );
        vm.prank(address(0));
        assertEq(owner.isValidSignature(data, vote), LEGACY);
        // And through the Safe itself, as an application asks.
        (bool ok, bytes memory answer) = address(safe).staticcall(abi.encodeWithSelector(MAGIC, appHash, pack(vote)));
        assertTrue(ok);
        assertEq(abi.decode(answer, (bytes4)), MAGIC);
        // A message vote is no transaction vote.
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        vm.expectRevert();
        safe.exec(t, pack(vote));
    }

    /// The legacy method answers for a Safe of 1.4 or later, also to a read from outside the chain. An older Safe
    /// would take a transaction approval for a signature of the 66 raw bytes.
    function test_the_legacy_method_refuses_old_safes_and_other_contracts() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory vote = envelope(DEVICE, safe, t);
        bytes memory data = preimage(safe, t);
        OldSafe old = new OldSafe();
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        old.ask(owner, data, vote);
        Reader reader = new Reader();
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        reader.ask(owner, data, vote);
        vm.prank(address(0));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.isValidSignature(bytes.concat(data, hex"00"), vote);
        // The same question about a Safe that says it is older, or that does not exist yet: it could never pay.
        vm.mockCall(address(safe), abi.encodeWithSignature("VERSION()"), abi.encode("1.3.0"));
        vm.prank(address(0));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.isValidSignature(data, vote);
        vm.clearMockedCalls();
    }

    function test_an_address_with_other_bits_is_refused() public {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes memory vote = envelope(DEVICE, safe, t);
        bytes32 digest = safe.hash(t);
        vote[64] = 0x01;
        vm.prank(address(0));
        vm.expectRevert(bytes(""));
        owner.isValidSignature(digest, vote);
    }
}

contract FlatSignerOutside141Test is FlatSignerOutsideTest {
    function version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract FlatSignerOutside150Test is FlatSignerOutsideTest {
    function version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
