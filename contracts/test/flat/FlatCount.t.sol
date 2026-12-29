// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {Profile, Profiles} from "../../src/flat/Profiles.sol";
import {SignerFixture} from "./FlatSigner.t.sol";
import {signed} from "./Signed.sol";

/// rowCount() is the number of rows for which rowAt returns a key, after every kind of change. Every verifier
/// accepts every signature here: the subject is the count, not the permission.
contract FlatCountTest is SignerFixture {
    address constant SAFE = address(0x5AFE);
    /// The groups and the places in them that the random histories use, the last of each included.
    uint64[5] GROUPS = [uint64(0), 1, 2, 3, type(uint64).max];
    uint64[3] PLACES = [uint64(0), 1, type(uint64).max];

    uint64 era;
    /// The model: which rows hold a key, and how many there are.
    mapping(uint256 => mapping(uint128 => bool)) held;
    uint256 total;
    uint128 manager;

    function setUp() public {
        deployAll();
        vm.mockCall(Profiles.leanSphincsF().dependency, bytes(""), abi.encode(uint256(1)));
        vm.mockCall(Profiles.leanSphincs160().dependency, bytes(""), abi.encode(uint256(1)));
        era = 1;
        held[1][0] = true;
        total = 1;
    }

    function proof() internal pure returns (bytes memory) {
        return new bytes(4660);
    }

    function put(uint128 row, uint8 rights) internal {
        FlatOwner.Key memory k = FlatOwner.Key(F, keccak256(abi.encode(row, rights)), address(0), 0, 0, rights);
        owner.edit(manager, row, k, signed(proof()), proof(), manager);
    }

    function drop(uint128 row) internal {
        FlatOwner.Key memory blank;
        owner.edit(manager, row, blank, signed(proof()), "", manager);
    }

    function seen() internal view returns (uint256 n) {
        for (uint256 g; g < GROUPS.length; ++g) {
            for (uint256 p; p < PLACES.length; ++p) {
                if (owner.rowAt(uint128(GROUPS[g]) << 64 | PLACES[p]).stamp != 0) ++n;
            }
        }
    }

    function test_each_kind_of_change() public {
        assertEq(owner.rowCount(), 1, "the genesis row");
        put(DEVICE, 8);
        assertEq(owner.rowCount(), 2, "a new row");
        put(DEVICE, 24);
        assertEq(owner.rowCount(), 2, "a replaced key");
        put(DEVICE + 1, 8);
        put(3 << 64, 8);
        assertEq(owner.rowCount(), 4);
        put(0, 3);
        assertEq(owner.rowCount(), 4, "the manager replaced");
        drop(DEVICE + 1);
        assertEq(owner.rowCount(), 3, "a removed row");
        put(DEVICE + 1, 8);
        owner.retireGroup(0, 1, signed(proof()), 0);
        assertEq(owner.rowCount(), 2, "a retired group");
        owner.retireGroup(0, 1, signed(proof()), 0);
        owner.retireGroup(0, 77, signed(proof()), 0);
        assertEq(owner.rowCount(), 2, "empty groups");
        put(DEVICE, 8);
        assertEq(owner.rowCount(), 3, "a dead row written again is a new one");
        owner.reset(0, FlatOwner.Plan(9, DEVICE, F, "next"), signed(proof()), signed(proof()));
        assertEq(owner.rowCount(), 1, "a reset leaves its own row");
        manager = DEVICE;
        put(0, 8);
        assertEq(owner.rowCount(), 2);
    }

    /// What the count is for: a key in a place that no wallet looks at.
    function test_a_hidden_key_shows_in_the_count() public {
        put(DEVICE, 8);
        uint128 hidden = uint128(uint256(keccak256("somewhere")));
        put(hidden, 3);
        put(0, 3); // new words replace the known manager and leave the hidden one
        assertEq(owner.rowAt(hidden).key.rights, 3);
        uint256 known;
        uint128[4] memory places = [uint128(0), DEVICE, 2 << 64, 3 << 64];
        for (uint256 i; i < 4; ++i) {
            if (owner.rowAt(places[i]).stamp != 0) ++known;
        }
        assertEq(known, 2);
        assertEq(owner.rowCount(), 3);
    }

    /// One-time trees count, and so do rows whose key type was retired: rowAt still returns both.
    function test_trees_and_retired_types_count() public {
        owner.configure(0, Profiles.d6(), true, signed(proof()), 0);
        FlatOwner.Key memory tree = FlatOwner.Key(Profiles.D6, "tree", SAFE, 0, 4, 8);
        owner.edit(0, DEVICE, tree, signed(proof()), "", 0);
        assertEq(owner.rowCount(), 2);
        owner.configure(0, Profiles.d6(), false, signed(proof()), 0);
        assertNotEq(owner.rowAt(DEVICE).stamp, 0);
        assertEq(owner.rowCount(), 2);
    }

    /// A call that reverts late leaves the count as it was.
    function test_a_refused_change_counts_nothing() public {
        put(DEVICE, 8);
        FlatOwner.Key memory k = FlatOwner.Key(F, "x", address(0), 0, 0, 8);
        vm.expectRevert(FlatOwner.NoManager.selector); // the named survivor is no manager
        owner.edit(0, DEVICE + 1, k, signed(proof()), proof(), DEVICE);
        vm.expectRevert(FlatOwner.NoManager.selector);
        owner.retireGroup(0, 1, signed(proof()), DEVICE);
        assertEq(owner.rowCount(), 2);
    }

    /// The manager's group can be retired by another manager, also while its genesis head was never stored.
    function test_the_genesis_group_retired_before_its_first_write() public {
        put(DEVICE, 3);
        owner.retireGroup(DEVICE, 0, signed(proof()), DEVICE);
        assertEq(owner.rowAt(0).stamp, 0);
        assertEq(owner.rowCount(), 1);
    }

    /// Only a member has a count.
    function test_the_implementation_counts_nothing() public view {
        assertEq(FlatSafeOwner(implementation).rowCount(), 0);
    }

    function test_the_count_is_in_no_signed_statement() public {
        FlatOwner.Key memory k = FlatOwner.Key(F, "x", address(0), 0, 0, 8);
        bytes32 before = owner.editDigest(0, 5, k, false, 9);
        bytes memory head = abi.encode(owner.head(0));
        bytes32 slot =
            bytes32(uint256(keccak256(abi.encode(uint256(0), keccak256(abi.encode(uint256(1), uint256(2)))))) + 1);
        put(1, 8);
        bytes32 word = vm.load(address(owner), slot);
        assertEq(uint256(word) >> 128, 2);
        bytes32 changed = owner.editDigest(0, 5, k, false, 9);
        assertNotEq(changed, before);
        vm.store(address(owner), slot, bytes32(uint256(word) ^ (uint256(5) << 128)));
        assertEq(owner.editDigest(0, 5, k, false, 9), changed);
        assertEq(head.length, 96);
        assertEq(abi.encode(owner.head(0)).length, 96);
    }

    /// Random histories against the model, and against the rows themselves.
    function testFuzz_histories(uint256 seed) public {
        for (uint256 i; i < 24; ++i) {
            uint256 r = uint256(keccak256(abi.encode(seed, i)));
            uint64 group = GROUPS[(r >> 8) % 5];
            uint128 row = uint128(group) << 64 | PLACES[(r >> 16) % 3];
            uint256 what = r % 16;
            if (what < 9) {
                // A manager's row keeps its rights, so that a manager remains.
                put(row, row == manager ? 3 : uint8(((r >> 24) % 31) + 1));
                if (!held[era][row]) ++total;
                held[era][row] = true;
            } else if (what < 12) {
                if (row == manager || !held[era][row]) continue;
                drop(row);
                held[era][row] = false;
                --total;
            } else if (what < 15) {
                if (group == uint64(manager >> 64)) continue;
                owner.retireGroup(manager, group, signed(proof()), manager);
                for (uint256 p; p < 3; ++p) {
                    uint128 gone = uint128(group) << 64 | PLACES[p];
                    if (held[era][gone]) --total;
                    held[era][gone] = false;
                }
            } else {
                uint64 next = era + uint64((r >> 32) % 3) + 1;
                FlatOwner.Plan memory plan = FlatOwner.Plan(next, row, F, bytes32(r | 1));
                owner.reset(manager, plan, signed(proof()), signed(proof()));
                era = next;
                manager = row;
                held[era][row] = true;
                total = 1;
            }
            assertEq(owner.rowCount(), total, "against the model");
            assertEq(seen(), total, "against the rows");
        }
    }
}
