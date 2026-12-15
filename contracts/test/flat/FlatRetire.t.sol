// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test, stdError} from "forge-std/Test.sol";
import {TestProfile} from "./FlatOwner.t.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {FlatMember} from "../../src/flat/FlatMember.sol";
import {IFlatVerifier, Profile, Profiles} from "../../src/flat/Profiles.sol";
import {DEADLINE, signed} from "./Signed.sol";

/// Exercise the proved runtime pair with a symbolic profile. These tests
/// check storage and rollback, without assuming real cryptographic proofs.
contract FlatRetireTest is Test {
    using Profiles for Profile;
    FlatSafeOwner member;
    address implementation;
    Profile profile;

    function setUp() public {
        string memory manifest = vm.readFile("flat-owner.json");
        implementation = vm.parseJsonAddress(manifest, ".contracts.FlatSafeOwner.address");
        vm.etch(implementation, vm.getDeployedCode("FlatSafeOwner.sol:FlatSafeOwner"));
        assertEq(implementation.codehash, vm.parseJsonBytes32(manifest, ".contracts.FlatSafeOwner.runtimeKeccak256"));
        address adapter = address(new TestProfile());
        profile = Profile(adapter, adapter.codehash, address(0), 0, "test", false);
        member = FlatSafeOwner(address(new FlatMember(implementation, profile, "manager")));
        assertEq(address(member).codehash, vm.parseJsonBytes32(manifest, ".member.runtimeKeccak256"));
    }

    function sig(bytes32 key, bytes32 digest) private pure returns (bytes memory) {
        return abi.encode(keccak256(abi.encode(key, digest, uint64(0))));
    }

    function install(uint128 row) private {
        FlatOwner.Key memory k = FlatOwner.Key(profile.id(), "device", address(123), 0, 0, 8);
        bytes memory grant = sig("manager", member.editDigest(0, row, k, false, DEADLINE));
        member.edit(0, row, k, signed(grant), sig("device", member.editDigest(0, row, k, true, DEADLINE)), 0);
    }

    function headSlot(uint64 group) private pure returns (bytes32) {
        return keccak256(abi.encode(group, keccak256(abi.encode(uint64(1), uint256(2)))));
    }

    function following(bytes32 slot) private pure returns (bytes32) {
        unchecked {
            return bytes32(uint256(slot) + 1);
        }
    }

    // Synthetic five-word rows cover all packed bits, including combinations
    // that enrollment rejects. These tests exercise decoding, not key validity.
    function testFuzz_storageRowAndDigest(
        uint128 signer,
        FlatOwner.Row memory expected,
        uint64 targetEpoch,
        bytes32 plan
    ) public {
        uint64 source = uint64(signer >> 64);
        uint64 target = source ^ 1;
        address account = address(member);
        vm.store(account, bytes32(0), bytes32(uint256(expected.era)));
        vm.store(account, bytes32(uint256(1)), plan);
        bytes32 outer = keccak256(abi.encode(expected.era, uint256(2)));
        vm.store(account, following(keccak256(abi.encode(source, outer))), bytes32(uint256(expected.epoch)));
        vm.store(account, following(keccak256(abi.encode(target, outer))), bytes32(uint256(targetEpoch)));

        bytes32 tags = seedRow(signer, expected);
        assertEq(abi.encode(member.rowAt(signer)), abi.encode(expected));
        assertEq(
            member.retireDigest(signer, target, DEADLINE), rawDigest(signer, target, targetEpoch, plan, expected.stamp)
        );

        FlatOwner.Row memory empty;
        bytes32 cleared = rawDigest(signer, target, targetEpoch, plan, 0);
        bytes32 original = vm.load(account, tags);
        // Change only the era, then only the epoch. The key and stamp remain in storage.
        vm.store(account, tags, original ^ bytes32(uint256(1)));
        assertEq(abi.encode(member.rowAt(signer)), abi.encode(empty));
        assertEq(member.retireDigest(signer, target, DEADLINE), cleared);
        vm.store(account, tags, original ^ bytes32(uint256(1) << 64));
        assertEq(abi.encode(member.rowAt(signer)), abi.encode(empty));
        assertEq(member.retireDigest(signer, target, DEADLINE), cleared);
    }

    function seedRow(uint128 signer, FlatOwner.Row memory r) private returns (bytes32 tags) {
        bytes32 slot = keccak256(abi.encode(signer, uint256(3)));
        vm.store(address(member), slot, r.key.profile);
        slot = following(slot);
        vm.store(address(member), slot, r.key.material);
        slot = following(slot);
        uint256 options = uint160(r.key.scope) | uint256(r.key.start) << 160 | uint256(r.key.height) << 224
            | uint256(r.key.rights) << 232 | uint256(0xabcd) << 240;
        vm.store(address(member), slot, bytes32(options));
        slot = following(slot);
        vm.store(address(member), slot, r.stamp);
        tags = following(slot);
        vm.store(address(member), tags, bytes32(uint256(r.era) | uint256(r.epoch) << 64 | uint256(0xface) << 128));
    }

    function test_editDecodesBothProofOffsets() public {
        FlatOwner.Key memory next = FlatOwner.Key(profile.id(), "device", address(123), 0, 0, 8);
        bytes memory grant = sig("manager", member.editDigest(0, 1, next, false, DEADLINE));
        bytes memory possession = sig(next.material, member.editDigest(0, 1, next, true, DEADLINE));
        // Put possession first, with gaps before both slices and extra bytes after them. The grant
        // is a (deadline, proof) tuple whose proof also starts after a gap inside the tuple.
        bytes memory data = bytes.concat(
            FlatOwner.edit.selector,
            abi.encode(uint128(0), uint128(1), next, uint256(480), uint256(384), uint128(0)),
            abi.encode(bytes32("gap"), possession.length),
            possession,
            abi.encode(bytes32("gap")),
            abi.encode(uint256(DEADLINE), uint256(96), bytes32("gap"), grant.length),
            grant,
            bytes32("tail")
        );
        (bool success,) = address(member).call(data);
        assertTrue(success);
        assertEq(abi.encode(member.rowAt(1).key), abi.encode(next));
    }

    // Check both edit branches on the pinned proxy and implementation. Leave
    // nonzero padding above the packed fields and replace an existing key twice.
    function testFuzz_editStoredKey(uint128 target, address scope, uint64 start, uint8 depth, bytes32 material) public {
        vm.assume(target != 0 && scope != address(0) && material != 0);
        Profile memory tree = profile;
        tree.oneTime = true;
        member.configure(0, tree, true, signed(sig("manager", member.configureDigest(0, tree.id(), true, DEADLINE))), 0);
        install(target);
        bytes32 slot = keccak256(abi.encode(target, uint256(3)));
        bytes32 options = following(following(slot));
        vm.store(address(member), options, vm.load(address(member), options) | bytes32(uint256(0xabcd) << 240));

        FlatOwner.Key memory next = FlatOwner.Key(tree.id(), material, scope, start, uint8(1 + depth % 64), 8);
        editAndCheck(target, slot, next);
        editAndCheck(target, slot, FlatOwner.Key(profile.id(), "replacement", address(0), 0, 0, 16));
    }

    function nextHead(uint128 target, FlatOwner.Key memory k) private view returns (FlatOwner.Head memory h) {
        h = member.head(uint64(target >> 64));
        h.digest = keccak256(abi.encode(keccak256("Winterlock.write.v1"), h.digest, h.epoch, h.writes, target, k));
        h.writes++;
    }

    // Reconstruct the write and registration independently of the contract's
    // helpers. The link starts at the old issuer even if target == signer.
    function checkedEdit(uint128 target, FlatOwner.Key memory k) private {
        uint64 group = uint64(target >> 64);
        FlatOwner.Head memory h = nextHead(target, k);
        FlatOwner.Row memory issuer = member.rowAt(0);
        bytes32 stamp = expectedStamp(issuer, target, h, k);
        FlatOwner.Row memory expected = FlatOwner.Row(k, stamp, member.era(), h.epoch);

        bytes memory grant = sig(issuer.key.material, member.editDigest(0, target, k, false, DEADLINE));
        bytes memory possession;
        if (k.height == 0) possession = sig(k.material, member.editDigest(0, target, k, true, DEADLINE));
        member.edit(0, target, k, signed(grant), possession, 0);
        assertEq(abi.encode(member.head(group)), abi.encode(h));
        assertEq(abi.encode(member.rowAt(target)), abi.encode(expected));
        assertNotEq(stamp, 0);
    }

    function expectedStamp(FlatOwner.Row memory issuer, uint128 target, FlatOwner.Head memory h, FlatOwner.Key memory k)
        private
        view
        returns (bytes32)
    {
        bytes32 domain =
            keccak256(abi.encode(keccak256("Winterlock.flat.v1"), block.chainid, address(member), member.planHash()));
        bytes32 context = keccak256(abi.encode(domain, target, h));
        bytes32 fact = keccak256("Winterlock.fact.v1");
        bytes32 grantFact = keccak256(abi.encode(fact, uint8(1), issuer.key.profile));
        bytes32 extra = k.height == 0 ? keccak256(abi.encode(fact, uint8(2), k.profile)) : bytes32(0);
        return keccak256(abi.encode(keccak256("Winterlock.registration.v1"), issuer.stamp, context, grantFact, extra));
    }

    function test_rotationPreservesSiblingAndOtherGroupLookups() public {
        uint128 other = 1 << 64;
        install(1);
        install(other);
        bytes memory sibling = abi.encode(member.rowAt(1));
        bytes memory remote = abi.encode(member.rowAt(other), member.head(1));
        checkedEdit(0, FlatOwner.Key(profile.id(), "rotated", address(0), 0, 0, 3));
        assertEq(abi.encode(member.rowAt(1)), sibling);
        assertEq(abi.encode(member.rowAt(other), member.head(1)), remote);
    }

    function test_lastEditBeforeWriteOverflow() public {
        uint128 target = 1 << 64;
        bytes32 counters = following(headSlot(1));
        vm.store(address(member), counters, bytes32((uint256(type(uint64).max - 1) << 64) | 7));
        FlatOwner.Key memory k = FlatOwner.Key(profile.id(), "device", address(123), 0, 0, 8);
        checkedEdit(target, k);
        bytes memory before = abi.encode(member.rowAt(target), member.head(1));
        bytes memory grant = sig("manager", member.editDigest(0, target, k, false, DEADLINE));
        bytes memory possession = sig(k.material, member.editDigest(0, target, k, true, DEADLINE));
        vm.expectRevert(stdError.arithmeticError);
        member.edit(0, target, k, signed(grant), possession, 0);
        assertEq(abi.encode(member.rowAt(target), member.head(1)), before);
    }

    function editAndCheck(uint128 target, bytes32 slot, FlatOwner.Key memory k) private {
        checkedEdit(target, k);
        assertEq(vm.load(address(member), slot), k.profile);
        assertEq(vm.load(address(member), following(slot)), k.material);
        uint256 packed = uint160(k.scope) | uint256(k.start) << 160 | uint256(k.height) << 224 | uint256(k.rights)
            << 232 | uint256(0xabcd) << 240;
        assertEq(vm.load(address(member), following(following(slot))), bytes32(packed));
        assertEq(abi.encode(member.rowAt(target).key), abi.encode(k));
    }

    // Build the three fixed-length preimages without reading rowAt, head or planHash.
    function rawDigest(uint128 signer, uint64 group, uint64 epoch, bytes32 plan, bytes32 stamp)
        private
        view
        returns (bytes32)
    {
        bytes32 domain = keccak256(
            abi.encodePacked(keccak256("Winterlock.flat.v1"), block.chainid, uint256(uint160(address(member))), plan)
        );
        bytes32 body = keccak256(abi.encodePacked(uint256(group), uint256(epoch), uint256(DEADLINE)));
        return keccak256(abi.encodePacked(domain, uint256(3), uint256(signer), stamp, body));
    }

    function installManager(uint128 signer) private {
        FlatOwner.Key memory k = FlatOwner.Key(profile.id(), "other", address(0), 0, 0, 1);
        bytes memory grant = sig("manager", member.editDigest(0, signer, k, false, DEADLINE));
        bytes memory possession = sig("other", member.editDigest(0, signer, k, true, DEADLINE));
        member.edit(0, signer, k, signed(grant), possession, signer);
    }

    function test_deleteClearsRowFieldsAndPreservesSiblingAndPadding() public {
        uint128 target = (uint128(7) << 64) | 9;
        member.retireGroup(0, 7, signed(sig("manager", member.retireDigest(0, 7, DEADLINE))), 0);
        install(target);
        install(target + 1);
        assertNotEq(member.rowAt(target + 1).stamp, 0);
        bytes memory sibling = abi.encode(member.rowAt(target + 1));
        seedRow(target, member.rowAt(target));

        FlatOwner.Row memory blank;
        FlatOwner.Head memory expected = nextHead(target, blank.key);
        bytes memory grant = sig("manager", member.editDigest(0, target, blank.key, false, DEADLINE));
        member.edit(0, target, blank.key, signed(grant), "", 0);
        assertEq(abi.encode(member.head(7)), abi.encode(expected));
        assertEq(abi.encode(member.rowAt(target + 1)), sibling);
        assertEq(abi.encode(member.rowAt(target)), abi.encode(blank));

        // A stale tag alone would also give a blank lookup. Inspect every stored word.
        bytes32 slot = keccak256(abi.encode(target, uint256(3)));
        assertEq(vm.load(address(member), slot), 0);
        assertEq(vm.load(address(member), following(slot)), 0);
        bytes32 options = following(following(slot));
        assertEq(vm.load(address(member), options), bytes32(uint256(0xabcd) << 240));
        assertEq(vm.load(address(member), following(options)), 0);
        assertEq(vm.load(address(member), following(following(options))), bytes32(uint256(0xface) << 128));
    }

    function test_newManagerCanTakeOverAndDeleteIssuer() public {
        install(1);
        // Row 1 first becomes a manager in the edit naming it as survivor.
        installManager(1);
        FlatOwner.Key memory blank;
        bytes memory grant = sig("other", member.editDigest(1, 0, blank, false, DEADLINE));
        bytes memory before = abi.encode(member.head(0), member.rowAt(0), member.rowAt(1));
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.edit(1, 0, blank, signed(grant), "", 0);
        assertEq(abi.encode(member.head(0), member.rowAt(0), member.rowAt(1)), before);

        // Only the unsigned survivor hint changes on retry.
        member.edit(1, 0, blank, signed(grant), "", 1);
        assertEq(member.rowAt(0).stamp, 0);
        member.retireGroup(1, 7, signed(sig("other", member.retireDigest(1, 7, DEADLINE))), 1);
        assertEq(member.head(7).epoch, 1);
    }

    function test_replacingManagerWithDeviceRollsBackForDemotedSurvivor() public {
        uint128 target = 1 << 64;
        installManager(target);
        FlatOwner.Key memory device = FlatOwner.Key(profile.id(), "device", address(123), 0, 0, 8);
        bytes memory grant = sig("manager", member.editDigest(0, target, device, false, DEADLINE));
        bytes memory possession = sig("device", member.editDigest(0, target, device, true, DEADLINE));
        bytes memory before = abi.encode(member.head(1), member.rowAt(target));
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.edit(0, target, device, signed(grant), possession, target);
        assertEq(abi.encode(member.head(1), member.rowAt(target)), before);

        member.edit(0, target, device, signed(grant), possession, 0);
        assertEq(abi.encode(member.rowAt(target).key), abi.encode(device));
    }

    function test_reenrollmentChangesSignedStamp() public {
        uint128 signer = type(uint128).max;
        uint64 group = type(uint64).max - 1;
        bytes32 slot = bytes32(uint256(keccak256(abi.encode(signer, uint256(3)))) + 3);
        bytes32 plan = vm.load(address(member), bytes32(uint256(1)));
        installManager(signer);
        bytes32 stamp = vm.load(address(member), slot);
        bytes memory prior = sig("other", rawDigest(signer, group, 0, plan, stamp));

        installManager(signer);
        bytes32 current = vm.load(address(member), slot);
        assertNotEq(stamp, current);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        member.retireGroup(signer, group, signed(prior), 0);
        member.retireGroup(signer, group, signed(sig("other", rawDigest(signer, group, 0, plan, current))), 0);
        assertEq(member.head(group).epoch, 1);
    }

    function testFuzz_retireHead(uint64 group, uint64 epoch, uint64 writes, uint128 padding, uint64 id) public {
        vm.assume(group != 0 && epoch != type(uint64).max);
        uint128 row = uint128(group) << 64 | id;
        bytes32 slot = headSlot(group);
        bytes32 packed = following(slot);
        // Exercise arbitrary prior epochs and high padding, including the last valid increment.
        vm.store(address(member), packed, bytes32(uint256(epoch)));
        install(row);
        vm.store(address(member), packed, bytes32(uint256(padding) << 128 | uint256(writes) << 64 | epoch));
        assertNotEq(member.rowAt(row).stamp, 0);
        bytes32 manager = member.rowAt(0).stamp;
        bytes32 tag = bytes32(uint256(keccak256(abi.encode(row, uint256(3)))) + 4);
        bytes32 beforeTag = vm.load(address(member), tag);
        retireAndCheckWrites(group, slot, packed);
        assertEq(vm.load(address(member), slot), 0);
        assertEq(vm.load(address(member), packed), bytes32(uint256(padding) << 128 | uint256(epoch + 1)));
        assertEq(vm.load(address(member), tag), beforeTag);
        assertEq(member.rowAt(row).stamp, 0);
        assertEq(member.rowAt(0).stamp, manager);
    }

    function retireAndCheckWrites(uint64 group, bytes32 slot, bytes32 packed) private {
        bytes memory proof = sig("manager", member.retireDigest(0, group, DEADLINE));

        vm.record();
        member.retireGroup(0, group, signed(proof), 0);
        (, bytes32[] memory touched) = vm.accesses(address(member));
        assertEq(touched.length, 3);
        assertEq(touched[0], packed);
        assertEq(touched[1], slot);
        assertEq(touched[2], packed);
        (, bytes32[] memory direct) = vm.accesses(implementation);
        assertEq(direct.length, 0);
    }

    function test_retireAtEpochLimit() public {
        bytes32 slot = following(headSlot(1));
        vm.store(address(member), slot, bytes32(uint256(type(uint64).max - 1)));
        member.retireGroup(0, 1, signed(sig("manager", member.retireDigest(0, 1, DEADLINE))), 0);
        bytes memory again = sig("manager", member.retireDigest(0, 1, DEADLINE));
        vm.expectRevert(stdError.arithmeticError);
        member.retireGroup(0, 1, signed(again), 0);
        assertEq(vm.load(address(member), slot), bytes32(uint256(type(uint64).max)));
    }

    function test_failedSurvivorRollsBackHead() public {
        uint128 row = 1 << 64;
        install(row);
        bytes32 stamp = member.rowAt(row).stamp;
        bytes32 slot = headSlot(1);
        bytes32 digest = vm.load(address(member), slot);
        bytes32 counters = vm.load(address(member), following(slot));
        bytes memory proof = sig("manager", member.retireDigest(0, 1, DEADLINE));
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.retireGroup(0, 1, signed(proof), row);
        assertEq(vm.load(address(member), slot), digest);
        assertEq(vm.load(address(member), following(slot)), counters);
        assertEq(member.rowAt(row).stamp, stamp);
        member.retireGroup(0, 1, signed(proof), 0);
        assertEq(member.rowAt(row).stamp, 0);
    }

    function test_liveManagerInRetiredGroupCannotSurvive() public {
        uint128 other = 1 << 64;
        installManager(other);
        bytes memory proof = sig("manager", member.retireDigest(0, 1, DEADLINE));
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.retireGroup(0, 1, signed(proof), other);
        assertEq(member.head(1).epoch, 0);
        // Same group, valid manager, valid proof. The issuer cannot retire its own group.
        bytes memory self = sig("other", member.retireDigest(other, 1, DEADLINE));
        vm.expectRevert(FlatOwner.Forbidden.selector);
        member.retireGroup(other, 1, signed(self), 0);
        // A nonzero issuer works with a different target and survivor.
        member.retireGroup(other, 2, signed(sig("other", expectedDigest(other, 2))), 0);
        member.retireGroup(0, 1, signed(proof), 0);
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.retireGroup(other, 2, signed(self), 0);
    }

    function test_transactionRightAloneFailsBothChecks() public {
        uint128 device = 1 << 64;
        install(device);
        bytes memory proof = sig("device", expectedDigest(device, 2));
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.retireGroup(device, 2, signed(proof), 0);
        proof = sig("manager", expectedDigest(0, 2));
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.retireGroup(0, 2, signed(proof), device);
        assertEq(member.head(2).epoch, 0);
    }

    function expectedDigest(uint128 signer, uint64 group) private view returns (bytes32) {
        bytes32 domain =
            keccak256(abi.encode(keccak256("Winterlock.flat.v1"), block.chainid, address(member), member.planHash()));
        bytes32 body = keccak256(abi.encode(group, member.head(group).epoch, DEADLINE));
        return keccak256(abi.encode(domain, uint8(3), signer, member.rowAt(signer).stamp, body));
    }

    function test_replayAcrossDomainGroupOrEpochFails() public {
        bytes memory proof = sig("manager", expectedDigest(0, 1));
        uint256 chain = block.chainid;
        vm.chainId(chain + 1);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        member.retireGroup(0, 1, signed(proof), 0);
        vm.chainId(chain);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        member.retireGroup(0, 2, signed(proof), 0);
        member.retireGroup(0, 1, signed(proof), 0);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        member.retireGroup(0, 1, signed(proof), 0);
        assertEq(member.head(1).epoch, 1);
    }

    function test_managerRequiresCurrentAdmissionAndIntactProfile() public {
        bytes memory proof = sig("manager", expectedDigest(0, 9));
        // Perturb the two status words independently, leaving the row intact.
        bytes32 admitted = keccak256(abi.encode(profile.id(), uint256(5)));
        bytes32 retired = keccak256(abi.encode(profile.id(), uint256(6)));
        bytes32 original = vm.load(address(member), admitted);
        vm.store(address(member), admitted, bytes32(0));
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.retireGroup(0, 9, signed(proof), 0);
        vm.store(address(member), admitted, original);
        vm.store(address(member), retired, bytes32(uint256(1)));
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.retireGroup(0, 9, signed(proof), 0);
        vm.store(address(member), retired, bytes32(0));
        assertTrue(member.active(profile.id()));
        vm.etch(profile.adapter, hex"00");
        vm.expectRevert(FlatOwner.NoManager.selector);
        member.retireGroup(0, 9, signed(proof), 0);
        assertEq(member.head(9).epoch, 0);
    }

    function test_retirementConstants() public pure {
        assertEq(IFlatVerifier.verify.selector, bytes4(0x4cb63b89));
        assertEq(keccak256("Winterlock.flat.v1"), 0xd2694cd36849ef46896d4701de31dd9b8832ce82e063e9fb0b76e5e65ecd4fac);
    }

    function useProbe() private returns (RetireProbe probe) {
        probe = new RetireProbe();
        profile =
            Profile(address(probe), address(probe).codehash, implementation, implementation.codehash, "params", false);
        member = FlatSafeOwner(address(new FlatMember(implementation, profile, "manager")));
    }

    function expectedInput(bytes memory proof) private view returns (bytes memory) {
        return abi.encodeWithSelector(
            bytes4(0x4cb63b89),
            implementation,
            bytes32("params"),
            bytes32("manager"),
            expectedDigest(0, 9),
            uint64(0),
            uint8(0),
            proof
        );
    }

    function testFuzz_exactVerifierPayload(bytes calldata proof) public {
        vm.assume(proof.length <= 32768);
        RetireProbe probe = useProbe();
        probe.expect(expectedInput(proof), abi.encode(true));
        // A gap and trailing bytes make an accidental fixed-offset copy observable.
        bytes memory data = abi.encodePacked(
            FlatOwner.retireGroup.selector,
            abi.encode(uint128(0), uint64(9), uint256(160), uint128(0), bytes32("gap")),
            abi.encode(uint256(DEADLINE), uint256(96), bytes32("gap"), proof.length),
            proof,
            bytes32("tail")
        );
        (bool success,) = address(member).call(data);
        assertTrue(success);
        assertEq(member.head(9).epoch, 1);
    }

    function installProbeManager(uint128 signer) private returns (RetireProbe probe) {
        probe = new RetireProbe();
        Profile memory next = Profile(
            address(probe), address(probe).codehash, implementation, implementation.codehash, "second profile", false
        );
        member.configure(0, next, true, signed(sig("manager", member.configureDigest(0, next.id(), true, DEADLINE))), 0);
        FlatOwner.Key memory k = FlatOwner.Key(next.id(), "second manager", address(0), 0, 0, 1);
        bytes memory grant = sig("manager", member.editDigest(0, signer, k, false, DEADLINE));
        bytes memory possession = hex"010203";
        bytes32 digest = member.editDigest(0, signer, k, true, DEADLINE);
        probe.expect(
            abi.encodeCall(
                IFlatVerifier.verify, (implementation, next.parameters, k.material, digest, 0, 0, possession)
            ),
            abi.encode(true)
        );
        member.edit(0, signer, k, signed(grant), possession, 0);
    }

    // Build the two statements without calling editDigest. The issuer, old
    // target, proposed key and surviving manager all have different material.
    function test_exactEditPayloadsAcrossGroups() public {
        uint128 signer = type(uint128).max;
        uint128 target = (uint128(9) << 64) | 7;
        RetireProbe issuer = installProbeManager(signer);
        RetireProbe device = new RetireProbe();
        Profile memory next = Profile(address(device), address(device).codehash, address(0), 0, "device params", false);
        member.configure(0, next, true, signed(sig("manager", member.configureDigest(0, next.id(), true, DEADLINE))), 0);
        member.retireGroup(0, 9, signed(sig("manager", expectedDigest(0, 9))), 0);
        install(target);
        install(target + 1);
        FlatOwner.Key memory k = FlatOwner.Key(next.id(), "new device", address(123), 0, 0, 8);
        bytes32 domain =
            keccak256(abi.encode(keccak256("Winterlock.flat.v1"), block.chainid, address(member), member.planHash()));
        bytes32 body = keccak256(abi.encode(target, member.head(9), k, DEADLINE));
        bytes32 stamp = member.rowAt(signer).stamp;
        bytes memory grant = hex"010203";
        bytes memory possession = bytes.concat(bytes32("different"), hex"ff");
        bytes32 edit = keccak256(abi.encode(domain, uint8(1), signer, stamp, body));
        bytes32 possess = keccak256(abi.encode(domain, uint8(2), signer, stamp, body));
        issuer.expect(
            abi.encodeCall(
                IFlatVerifier.verify,
                (implementation, bytes32("second profile"), bytes32("second manager"), edit, 0, 0, grant)
            ),
            abi.encode(true)
        );
        device.expect(
            abi.encodeCall(IFlatVerifier.verify, (address(0), next.parameters, k.material, possess, 0, 0, possession)),
            abi.encode(true)
        );
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        member.edit(signer, target, k, signed(grant), grant, 0);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        member.edit(signer, target, k, signed(possession), possession, 0);
        member.edit(signer, target, k, signed(grant), possession, 0);
        assertEq(abi.encode(member.rowAt(target).key), abi.encode(k));
    }

    // The issuer has a different adapter, dependency and key from the survivor.
    // The probe compares all of msg.data, including the final padding bytes.
    function test_secondManagerAdapterReceivesExactPayloadAtWordBoundaries() public {
        uint128 signer = type(uint128).max;
        RetireProbe probe = installProbeManager(signer);
        uint256[7] memory sizes = [uint256(0), 1, 31, 32, 33, 32767, 32768];
        for (uint256 i; i < sizes.length; i++) {
            bytes memory proof = new bytes(sizes[i]);
            if (proof.length != 0) {
                proof[0] = 0xff;
                proof[proof.length - 1] = 0x7d;
            }
            bytes memory input = abi.encodeCall(
                IFlatVerifier.verify,
                (
                    implementation,
                    bytes32("second profile"),
                    bytes32("second manager"),
                    expectedDigest(signer, 9),
                    0,
                    0,
                    proof
                )
            );
            probe.expect(input, abi.encode(true));
            vm.expectCall(address(probe), input);
            member.retireGroup(signer, 9, signed(proof), 0);
            assertEq(member.head(9).epoch, i + 1);
        }
    }

    function test_onlyExactTrueWordAccepted() public {
        RetireProbe probe = useProbe();
        bytes memory proof = hex"010203";
        bytes memory expected = expectedInput(proof);
        bytes[5] memory bad =
            [bytes(""), bytes(hex"01"), abi.encode(false), abi.encode(uint256(2)), abi.encode(true, true)];
        for (uint256 i; i < bad.length; i++) {
            probe.expect(expected, bad[i]);
            vm.expectRevert(FlatOwner.InvalidProof.selector);
            member.retireGroup(0, 9, signed(proof), 0);
            assertEq(member.head(9).epoch, 0);
        }
        probe.expect(expected, abi.encode(true));
        member.retireGroup(0, 9, signed(proof), 0);
    }

    function test_proofSizeLimit() public {
        RetireProbe probe = useProbe();
        bytes memory proof = new bytes(32769);
        probe.expect(expectedInput(proof), abi.encode(true));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        member.retireGroup(0, 9, signed(proof), 0);
        proof = new bytes(32768);
        probe.expect(expectedInput(proof), abi.encode(true));
        member.retireGroup(0, 9, signed(proof), 0);
    }
}

/// Compare the complete raw input and supply arbitrary raw return data.
contract RetireProbe {
    bytes32 private expected;
    bytes private response;

    function expect(bytes calldata input, bytes calldata output) external {
        expected = keccak256(input);
        response = output;
    }

    fallback(bytes calldata input) external returns (bytes memory) {
        require(keccak256(input) == expected, "verifier input");
        return response;
    }
}
