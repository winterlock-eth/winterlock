// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Vm} from "forge-std/Vm.sol";
import {TestProfile} from "./FlatOwner.t.sol";
import {MemberFixture} from "./Members.sol";
import {DEADLINE, signed} from "./Signed.sol";
import {Create2Deployment as Create2} from "../../script/Create2Deployment.sol";
import {FlatOwnerDeployment as Deployment} from "../../script/DeployFlatOwner.s.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {Profile, Profiles} from "../../src/flat/Profiles.sol";
import {Registration, Role, Link} from "../../src/flat/Registration.sol";

/// Implicit genesis. A member's creation stores only its creation time. Until a
/// write changes them, reads compute era 1's plan, group 0's head, row 0 and row
/// 0's history root from the key in the member's code, exactly as the former
/// constructor stored them. The expectations below rebuild those values from the
/// former formulas, without the contract's helpers.
contract FlatGenesisTest is MemberFixture {
    using Profiles for Profile;

    bytes32 constant KEY = keccak256("flat genesis test key");
    bytes32 constant SECOND = keccak256("flat genesis second manager");
    bytes32 constant LSF = Profiles.LEAN_SPHINCS_F;
    uint128 constant G = 1 << 64;
    uint64 constant CREATED = 1_800_000_000;
    address constant SAFE = address(567);
    // FlatOwner's storage slots.
    uint256 constant GROUPS = 2;
    uint256 constant ROWS = 3;
    uint256 constant STATUS = 5;
    uint256 constant DATED = 6;

    string manifest;

    struct Genesis {
        bytes32 plan;
        FlatOwner.Head head;
        bytes32 context;
        bytes32 stamp;
        bytes32 root;
    }

    function setUp() public {
        manifest = vm.readFile("flat-owner.json");
        deployShared();
        vm.warp(CREATED);
    }

    function root(bytes32 material) private pure returns (FlatOwner.Key memory) {
        return FlatOwner.Key(LSF, material, address(0), 0, 0, 3);
    }

    function device(bytes32 material) private pure returns (FlatOwner.Key memory) {
        return FlatOwner.Key(LSF, material, SAFE, 0, 0, 8);
    }

    function domainOf(address account, bytes32 plan) private view returns (bytes32) {
        return keccak256(abi.encode(keccak256("Winterlock.flat.v1"), block.chainid, account, plan));
    }

    function writeDigest(FlatOwner.Head memory h, uint128 target, FlatOwner.Key memory k)
        private
        pure
        returns (bytes32)
    {
        return keccak256(abi.encode(keccak256("Winterlock.write.v1"), h.digest, h.epoch, h.writes, target, k));
    }

    /// What the former constructor stored for a member at `account`.
    function expected(address account, bytes32 material) private view returns (Genesis memory g) {
        g.plan = keccak256(abi.encode(FlatOwner.Plan(1, 0, LSF, material)));
        FlatOwner.Head memory zero;
        g.head = FlatOwner.Head(writeDigest(zero, 0, root(material)), 0, 1);
        g.context = keccak256(abi.encode(domainOf(account, g.plan), uint128(0), g.head));
        g.stamp = Registration.bind(0, Link(g.context, Registration.fact(Role.Bootstrap, LSF), 0));
        g.root = Registration.date(0, g.stamp, CREATED);
    }

    function rowSlot(uint128 row) private pure returns (bytes32) {
        return keccak256(abi.encode(row, ROWS));
    }

    function headSlot(uint64 era, uint64 group) private pure returns (bytes32) {
        return keccak256(abi.encode(group, keccak256(abi.encode(era, GROUPS))));
    }

    function at(bytes32 slot, uint256 offset) private pure returns (bytes32) {
        return bytes32(uint256(slot) + offset);
    }

    function symbolic(bytes32 key, bytes32 digest) private pure returns (bytes memory) {
        return abi.encode(keccak256(abi.encode(key, digest, uint64(0))));
    }

    /// A leanSPHINCS-f key signs with the stand-in. Other keys here use the symbolic profile.
    function sign(FlatOwner.Key memory k, bytes32 digest) private returns (bytes memory) {
        return k.profile == LSF ? standIn(k.material, digest) : symbolic(k.material, digest);
    }

    function edit(FlatSafeOwner m, uint128 signer, uint128 target, FlatOwner.Key memory k, uint128 survivor) private {
        bytes memory grant = sign(m.rowAt(signer).key, m.editDigest(signer, target, k, false, DEADLINE));
        bytes memory possession;
        if (k.profile != 0 && k.height == 0) possession = sign(k, m.editDigest(signer, target, k, true, DEADLINE));
        m.edit(signer, target, k, signed(grant), possession, survivor);
    }

    function configure(FlatSafeOwner m, Profile memory p, bool enable) private {
        bytes memory proof = sign(m.rowAt(0).key, m.configureDigest(0, p.id(), enable, DEADLINE));
        m.configure(0, p, enable, signed(proof), 0);
    }

    /// Distinct slots of `account` that the recorded calls left changed, and how many
    /// of them held zero before.
    function changes(Vm.AccountAccess[] memory diff, address account)
        private
        pure
        returns (bytes32[] memory slots, uint256 fresh)
    {
        bytes32[] memory seen = new bytes32[](64);
        bytes32[] memory before = new bytes32[](64);
        bytes32[] memory last = new bytes32[](64);
        uint256 n;
        for (uint256 i; i < diff.length; ++i) {
            Vm.StorageAccess[] memory s = diff[i].storageAccesses;
            for (uint256 j; j < s.length; ++j) {
                if (!s[j].isWrite || s[j].reverted || s[j].account != account) continue;
                uint256 k;
                while (k < n && seen[k] != s[j].slot) ++k;
                if (k == n) {
                    seen[n] = s[j].slot;
                    before[n++] = s[j].previousValue;
                }
                last[k] = s[j].newValue;
            }
        }
        slots = new bytes32[](n);
        uint256 count;
        for (uint256 k; k < n; ++k) {
            if (before[k] == last[k]) continue;
            slots[count++] = seen[k];
            if (before[k] == 0) ++fresh;
        }
        assembly ("memory-safe") {
            mstore(slots, count)
        }
    }

    function assertGenesisRow(FlatSafeOwner m, Genesis memory g) private view {
        assertEq(abi.encode(m.rowAt(0)), abi.encode(FlatOwner.Row(root(KEY), g.stamp, 1, 0)));
        assertEq(m.historyRoot(0), g.root);
    }

    /// (a) One stored word, and code that is the manifest's proxy followed by the key.
    function test_creation_writes_one_slot_and_the_key_into_the_code() public {
        vm.startStateDiffRecording();
        FlatSafeOwner m = newMember(KEY);
        Vm.AccountAccess[] memory diff = vm.stopAndReturnStateDiff();
        for (uint256 i; i < diff.length; ++i) {
            Vm.StorageAccess[] memory s = diff[i].storageAccesses;
            for (uint256 j; j < s.length; ++j) {
                if (!s[j].isWrite) continue;
                assertEq(s[j].account, address(m), "no other account's storage");
                assertEq(s[j].slot, 0, "only the first slot");
            }
        }
        (bytes32[] memory slots, uint256 fresh) = changes(diff, address(m));
        assertEq(slots.length, 1);
        assertEq(fresh, 1);
        // Era 0 (era 1), the creation time, row 0 not yet written, one live row.
        assertEq(vm.load(address(m), 0), bytes32(uint256(1) << 136 | uint256(CREATED) << 64));

        bytes memory prefix = vm.parseJsonBytes(manifest, ".member.runtimePrefix");
        assertEq(prefix.length, 45);
        assertEq(keccak256(prefix), vm.parseJsonBytes32(manifest, ".member.runtimePrefixKeccak256"));
        assertEq(implementation, vm.parseJsonAddress(manifest, ".contracts.FlatSafeOwner.address"));
        assertEq(prefix, proxyOf(implementation));
        assertEq(address(m).code.length, 77);
        assertEq(address(m).code, bytes.concat(prefix, KEY));

        // The manifest's example member, through the CREATE2 deployment.
        bytes32 example = vm.parseJsonBytes32(manifest, ".member.example.material");
        FlatSafeOwner e = Deployment.deploy(example);
        assertEq(address(e), vm.parseJsonAddress(manifest, ".member.example.address"));
        assertEq(address(e).code, bytes.concat(prefix, example));
        assertEq(address(e).codehash, vm.parseJsonBytes32(manifest, ".member.example.runtimeKeccak256"));
    }

    /// (b) Reads and the creation events give the former constructor's values.
    function test_genesis_reads_and_events_match_the_former_constructor() public {
        vm.recordLogs();
        FlatSafeOwner m = newMember(KEY);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        Genesis memory g = expected(address(m), KEY);

        assertEq(logs.length, 6);
        for (uint256 i; i < logs.length; ++i) {
            assertEq(logs[i].emitter, address(m));
        }
        assertEq(logs[0].topics[0], FlatOwner.Reset.selector);
        assertEq(logs[0].topics[1], bytes32(uint256(1)));
        assertEq(logs[0].topics[2], g.plan);
        assertEq(logs[1].topics[0], FlatOwner.Configured.selector);
        assertEq(logs[1].topics[1], LSF);
        assertEq(logs[1].data, abi.encode(true));
        assertEq(logs[2].topics[0], FlatOwner.Configured.selector);
        assertEq(logs[2].topics[1], Profiles.LEAN_SPHINCS_160);
        assertEq(logs[2].data, abi.encode(true));
        assertEq(logs[3].topics[0], FlatOwner.Installed.selector);
        assertEq(logs[3].topics[1], g.stamp);
        assertEq(logs[3].topics[2], 0);
        assertEq(
            logs[3].data, abi.encode(g.context, Registration.fact(Role.Bootstrap, LSF), bytes32(0), uint256(CREATED))
        );
        assertEq(logs[4].topics[0], FlatOwner.Written.selector);
        assertEq(logs[4].topics[1], 0);
        assertEq(logs[4].topics[2], g.stamp);
        assertEq(logs[4].data, abi.encode(root(KEY)));
        assertEq(logs[5].topics[0], FlatOwner.SignerAdded.selector);
        assertEq(logs[5].topics[1], bytes32(uint256(uint160(address(m)))));
        assertEq(logs[5].topics[2], KEY);
        assertEq(logs[5].topics[3], bytes32(uint256(uint160(Profiles.leanSphincsF().adapter))));
        assertEq(logs[5].data, abi.encode(bytes12(uint96(m.MANAGE() | m.ROTATE()))));

        // Reads keep the creation time.
        vm.warp(CREATED + 1000);
        assertEq(m.era(), 1);
        assertEq(m.planHash(), g.plan);
        assertEq(abi.encode(m.head(0)), abi.encode(g.head));
        assertGenesisRow(m, g);
        // The bootstrap evidence from the event opens the history root.
        (Link memory link, uint256 installedAt) = abi.decode(logs[3].data, (Link, uint256));
        assertEq(Registration.date(0, Registration.bind(0, link), installedAt), m.historyRoot(0));
        // The genesis profile is admitted without a status word.
        assertTrue(m.active(LSF));
        assertEq(vm.load(address(m), keccak256(abi.encode(LSF, STATUS))), 0);
        // Only row 0 and group 0 have a genesis.
        FlatOwner.Row memory empty;
        FlatOwner.Head memory zero;
        assertEq(abi.encode(m.rowAt(1)), abi.encode(empty));
        assertEq(abi.encode(m.rowAt(G)), abi.encode(empty));
        assertEq(abi.encode(m.head(1)), abi.encode(zero));
        assertEq(m.historyRoot(1), 0);
        // Management statements bind the genesis domain and stamp.
        bytes32 body = keccak256(abi.encode(Profiles.D6, true, DEADLINE));
        assertEq(
            m.configureDigest(0, Profiles.D6, true, DEADLINE),
            keccak256(abi.encode(domainOf(address(m), g.plan), FlatOwner.Op.Configure, uint128(0), g.stamp, body))
        );
    }

    /// (c) A write to row 1 stores group 0's head. Row 0 is still computed.
    function test_write_in_group_zero_keeps_the_genesis_row() public {
        FlatSafeOwner m = newMember(KEY);
        Genesis memory g = expected(address(m), KEY);
        vm.warp(CREATED + 10);
        edit(m, 0, 1, device("phone"), 0);

        assertGenesisRow(m, g);
        FlatOwner.Head memory h = FlatOwner.Head(writeDigest(g.head, 1, device("phone")), 0, 2);
        assertEq(abi.encode(m.head(0)), abi.encode(h));
        bytes32 slot = headSlot(1, 0);
        assertEq(vm.load(address(m), slot), h.digest);
        assertEq(vm.load(address(m), at(slot, 1)), bytes32(uint256(2) << 128 | uint256(2) << 64));
        for (uint256 i; i < 5; ++i) {
            assertEq(vm.load(address(m), at(rowSlot(0), i)), 0);
        }
        assertEq(vm.load(address(m), keccak256(abi.encode(uint128(0), DATED))), 0);
        assertEq(vm.load(address(m), 0), bytes32(uint256(2) << 136 | uint256(CREATED) << 64));

        // Row 1 links from the genesis stamp and history.
        bytes32 context = keccak256(abi.encode(domainOf(address(m), g.plan), uint128(1), h));
        bytes32 stamp = Registration.bind(
            g.stamp, Link(context, Registration.fact(Role.Grant, LSF), Registration.fact(Role.Possession, LSF))
        );
        assertEq(m.rowAt(1).stamp, stamp);
        assertEq(m.historyRoot(1), Registration.date(g.root, stamp, CREATED + 10));
    }

    /// (d) Once deleted in era 1, row 0 stays deleted, whatever group 0 does next.
    function test_deleted_row_zero_stays_deleted() public {
        FlatSafeOwner m = newMember(KEY);
        FlatOwner.Key memory second = FlatOwner.Key(LSF, SECOND, address(0), 0, 0, 1);
        edit(m, 0, G, second, 0);
        FlatOwner.Key memory blank;
        edit(m, G, 0, blank, G);

        FlatOwner.Row memory empty;
        assertEq(abi.encode(m.rowAt(0)), abi.encode(empty));
        assertEq(m.historyRoot(0), 0);
        assertEq(m.head(0).writes, 2);
        assertEq(vm.load(address(m), 0), bytes32(uint256(1) << 136 | uint256(1) << 128 | uint256(CREATED) << 64));
        edit(m, G, 1, device("phone"), G);
        assertEq(abi.encode(m.rowAt(0)), abi.encode(empty));
        assertEq(m.historyRoot(0), 0);
        assertEq(m.head(0).writes, 3);
        assertNotEq(m.rowAt(1).stamp, 0);
        // The genesis key no longer manages.
        bytes memory proof = standIn(KEY, m.retireDigest(0, 2, DEADLINE));
        vm.expectRevert(FlatOwner.NoManager.selector);
        m.retireGroup(0, 2, signed(proof), 0);
    }

    /// (d) A rotation of row 0 stores the new row, linked from the genesis.
    function test_rotated_row_zero_is_stored() public {
        FlatSafeOwner m = newMember(KEY);
        Genesis memory g = expected(address(m), KEY);
        vm.warp(CREATED + 5);
        edit(m, 0, 0, root(SECOND), 0);

        FlatOwner.Head memory h = FlatOwner.Head(writeDigest(g.head, 0, root(SECOND)), 0, 2);
        assertEq(abi.encode(m.head(0)), abi.encode(h));
        bytes32 context = keccak256(abi.encode(domainOf(address(m), g.plan), uint128(0), h));
        bytes32 stamp = Registration.bind(
            g.stamp, Link(context, Registration.fact(Role.Grant, LSF), Registration.fact(Role.Possession, LSF))
        );
        assertEq(abi.encode(m.rowAt(0)), abi.encode(FlatOwner.Row(root(SECOND), stamp, 1, 0)));
        bytes32 history = Registration.date(g.root, stamp, CREATED + 5);
        assertEq(m.historyRoot(0), history);

        bytes32 slot = rowSlot(0);
        assertEq(vm.load(address(m), slot), SECOND);
        assertEq(vm.load(address(m), at(slot, 1)), stamp);
        assertEq(vm.load(address(m), at(slot, 2)), bytes32(uint256(3) << 232 | uint256(1) << 240));
        assertEq(vm.load(address(m), at(slot, 3)), bytes32(uint256(1)));
        assertEq(vm.load(address(m), at(slot, 4)), 0);
        assertEq(vm.load(address(m), keccak256(abi.encode(uint128(0), DATED))), history);
        assertEq(vm.load(address(m), 0), bytes32(uint256(1) << 136 | uint256(1) << 128 | uint256(CREATED) << 64));

        // The genesis key no longer signs for row 0.
        bytes memory proof = standIn(KEY, m.configureDigest(0, Profiles.D6, true, DEADLINE));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        m.configure(0, Profiles.d6(), true, signed(proof), 0);
    }

    /// (e) A manager in another group retires group 0. The genesis row goes with it.
    function test_retiring_group_zero_ends_the_genesis_row() public {
        FlatSafeOwner m = newMember(KEY);
        edit(m, 0, G, FlatOwner.Key(LSF, SECOND, address(0), 0, 0, 1), 0);
        bytes memory proof = standIn(SECOND, m.retireDigest(G, 0, DEADLINE));
        m.retireGroup(G, 0, signed(proof), G);

        FlatOwner.Row memory empty;
        assertEq(abi.encode(m.rowAt(0)), abi.encode(empty));
        assertEq(abi.encode(m.head(0)), abi.encode(FlatOwner.Head(0, 1, 0)));
        proof = standIn(KEY, m.retireDigest(0, 2, DEADLINE));
        vm.expectRevert(FlatOwner.NoManager.selector);
        m.retireGroup(0, 2, signed(proof), 0);

        // Group 0 restarts at epoch 1, and a new row 0 is stored there.
        edit(m, G, 0, root("fresh"), G);
        FlatOwner.Row memory r = m.rowAt(0);
        assertEq(abi.encode(r.key), abi.encode(root("fresh")));
        assertEq(r.epoch, 1);
        assertEq(m.head(0).writes, 1);
        assertEq(vm.load(address(m), rowSlot(0)), bytes32("fresh"));
    }

    /// (f) A reset stores the new plan, and era 2 has no genesis row.
    function test_reset_stores_the_new_plan_and_its_row() public {
        FlatSafeOwner m = newMember(KEY);
        Genesis memory g = expected(address(m), KEY);
        FlatOwner.Plan memory plan = FlatOwner.Plan(2, G, LSF, SECOND);
        bytes memory release = standIn(KEY, m.resetDigest(0, plan, false, DEADLINE));
        bytes memory acceptance = standIn(SECOND, m.resetDigest(0, plan, true, DEADLINE));
        vm.warp(CREATED + 7);
        m.reset(0, plan, signed(release), signed(acceptance));

        bytes32 hash = keccak256(abi.encode(plan));
        assertEq(m.era(), 2);
        assertEq(m.planHash(), hash);
        assertEq(vm.load(address(m), bytes32(uint256(1))), hash);
        assertEq(vm.load(address(m), 0), bytes32(uint256(1) << 136 | uint256(CREATED) << 64 | 2));
        FlatOwner.Row memory empty;
        FlatOwner.Head memory zero;
        assertEq(abi.encode(m.rowAt(0)), abi.encode(empty));
        assertEq(m.historyRoot(0), 0);
        assertEq(abi.encode(m.head(0)), abi.encode(zero));

        FlatOwner.Head memory h = FlatOwner.Head(writeDigest(zero, G, root(SECOND)), 0, 1);
        assertEq(abi.encode(m.head(1)), abi.encode(h));
        bytes32 context = keccak256(abi.encode(domainOf(address(m), hash), G, h));
        bytes32 stamp = Registration.bind(
            g.stamp, Link(context, Registration.fact(Role.Release, LSF), Registration.fact(Role.Acceptance, LSF))
        );
        assertEq(abi.encode(m.rowAt(G)), abi.encode(FlatOwner.Row(root(SECOND), stamp, 2, 0)));
        assertEq(m.historyRoot(G), Registration.date(g.root, stamp, CREATED + 7));
        assertEq(vm.load(address(m), rowSlot(G)), SECOND);
        // The plan's profile is admitted in era 2 by a stored status word.
        assertEq(vm.load(address(m), keccak256(abi.encode(LSF, STATUS))), bytes32(uint256(2)));
        assertTrue(m.active(LSF));
    }

    function assertInert(FlatSafeOwner o) private {
        FlatOwner.Row memory empty;
        FlatOwner.Head memory zero;
        assertEq(vm.load(address(o), 0), 0);
        assertEq(o.era(), 1);
        assertEq(abi.encode(o.rowAt(0)), abi.encode(empty));
        assertEq(o.historyRoot(0), 0);
        assertEq(abi.encode(o.head(0)), abi.encode(zero));
        // A stand-in for the key in the code does not help: there is no manager.
        bytes memory proof = standIn(KEY, o.configureDigest(0, Profiles.D6, true, DEADLINE));
        vm.expectRevert(FlatOwner.NoManager.selector);
        o.configure(0, Profiles.d6(), true, signed(proof), 0);
        proof = standIn(KEY, o.retireDigest(0, 1, DEADLINE));
        vm.expectRevert(FlatOwner.NoManager.selector);
        o.retireGroup(0, 1, signed(proof), 0);
        FlatOwner.Plan memory plan = FlatOwner.Plan(2, 0, LSF, SECOND);
        vm.expectRevert(FlatOwner.NoManager.selector);
        o.reset(0, plan, signed(""), signed(""));
        // edit checks the issuer's rights before any manager: an empty row may do nothing.
        vm.expectRevert(FlatOwner.Forbidden.selector);
        o.edit(0, 1, root(SECOND), signed(""), "", 0);
        vm.expectRevert(FlatOwner.Forbidden.selector);
        o.edit(0, 0, root(SECOND), signed(""), "", 0);
    }

    /// (g) Implementations and a proxy that was never created as a member have no genesis.
    function test_implementations_and_a_hand_made_proxy_are_inert() public {
        FlatSafeOwner fresh = new FlatSafeOwner();
        assertEq(address(fresh).codehash, implementation.codehash);
        assertInert(fresh);
        // The CREATE2 copy at the manifest's address, and one under another salt.
        assertInert(FlatSafeOwner(implementation));
        address other = Create2._deploy(keccak256("another implementation"), Deployment.codeInit());
        assertEq(other.codehash, implementation.codehash);
        assertInert(FlatSafeOwner(other));
        // The member's 77 bytes without its creation: storage was never initialised.
        address handmade = makeAddr("hand-made member");
        vm.etch(handmade, bytes.concat(proxyOf(implementation), KEY));
        assertInert(FlatSafeOwner(handmade));
    }

    /// (h) A new row of a built-in profile writes four row words and its history root.
    /// A stored profile's row also writes the profile ID. A group's first write stores
    /// its head (two words), group 0's included. The count of live rows changes in the
    /// member's first word and in the head's second one: no word is new for it.
    function test_slots_written_per_new_row() public {
        FlatSafeOwner m = newMember(KEY);
        address adapter = address(new TestProfile());
        Profile memory stored = Profile(adapter, adapter.codehash, address(0), 0, "stored", false);
        configure(m, stored, true);
        uint128 group = 2 << 64;
        // A new group: four row words, the history root and both head words are new.
        newRow(m, group, device("first"), 8, 7);
        // The same group: five new words. The head's two words change.
        newRow(m, group + 1, device("second"), 8, 5);
        newRow(m, group + 2, FlatOwner.Key(stored.id(), "third", SAFE, 0, 0, 8), 9, 6);
        // Group 0's genesis head is computed until this first write stores it.
        newRow(m, 1, device("group 0"), 8, 7);
        newRow(m, 2, FlatOwner.Key(stored.id(), "again", SAFE, 0, 0, 8), 9, 6);
    }

    function newRow(FlatSafeOwner m, uint128 target, FlatOwner.Key memory k, uint256 changed, uint256 fresh) private {
        // Sign first so that the recording holds only the edit.
        bytes memory grant = sign(m.rowAt(0).key, m.editDigest(0, target, k, false, DEADLINE));
        bytes memory possession = sign(k, m.editDigest(0, target, k, true, DEADLINE));
        vm.startStateDiffRecording();
        m.edit(0, target, k, signed(grant), possession, 0);
        (bytes32[] memory slots, uint256 created) = changes(vm.stopAndReturnStateDiff(), address(m));
        assertEq(slots.length, changed, "changed slots");
        assertEq(created, fresh, "new slots");
        assertEq(m.rowAt(target).key.material, k.material);
    }

    /// (i) Enabling a built-in profile writes its status word only. Retiring it then
    /// changes that word and writes no new slot.
    function test_builtin_admission_and_retirement_write_one_word() public {
        FlatSafeOwner m = newMember(KEY);
        bytes32 status = keccak256(abi.encode(Profiles.D6, STATUS));
        bytes memory proof = standIn(KEY, m.configureDigest(0, Profiles.D6, true, DEADLINE));
        vm.startStateDiffRecording();
        m.configure(0, Profiles.d6(), true, signed(proof), 0);
        (bytes32[] memory slots, uint256 fresh) = changes(vm.stopAndReturnStateDiff(), address(m));
        assertEq(slots.length, 1);
        assertEq(slots[0], status);
        assertEq(fresh, 1);
        assertEq(vm.load(address(m), status), bytes32(uint256(1)));
        assertTrue(m.active(Profiles.D6));

        proof = standIn(KEY, m.configureDigest(0, Profiles.D6, false, DEADLINE));
        vm.startStateDiffRecording();
        m.configure(0, Profiles.d6(), false, signed(proof), 0);
        (slots, fresh) = changes(vm.stopAndReturnStateDiff(), address(m));
        assertEq(slots.length, 1);
        assertEq(slots[0], status);
        assertEq(fresh, 0);
        assertEq(vm.load(address(m), status), bytes32(uint256(1) << 64 | 1));
        assertTrue(m.retired(Profiles.D6));
        assertFalse(m.active(Profiles.D6));
    }
}
