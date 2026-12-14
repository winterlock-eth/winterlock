// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test, console} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";

/// Isolated incremental costs for an already authorized installation.
/// IDs stand for packed registration versions, facts for domain-separated
/// digests. Zero is reserved for absent data in this fixture.
struct HistoryLink {
    bytes32 child;
    bytes32 parent;
    bytes32 role;
    bytes32 extra;
}

function extendHistory(bytes32 prior, bytes32 role, bytes32 extra) pure returns (bytes32) {
    if (extra != 0) prior = keccak256(abi.encode(extra, prior));
    return keccak256(abi.encode(role, prior));
}

contract StoredHistoryFixture {
    // The full reference owner could overwrite one slot per row. The
    // measurements here install distinct new rows, never replacements.
    mapping(bytes32 => bytes32) private roots;

    function install(HistoryLink calldata l) external {
        roots[l.child] = extendHistory(roots[l.parent], l.role, l.extra);
    }

    function history(bytes32 id) external view returns (bytes32) {
        return roots[id];
    }
}

contract ReceiptHistoryFixture {
    event Installed(bytes32 indexed child, bytes32 indexed parent, bytes32 role, bytes32 extra);

    function install(HistoryLink calldata l) external {
        emit Installed(l.child, l.parent, l.role, l.extra);
    }
}

/// A single-chain account cache. The test runner supplies authentic
/// inclusions from recorded logs. This is NOT a receipt proof verifier.
contract ExternalCacheFixture {
    address private immutable tester = msg.sender;
    address private immutable owner;
    uint256 private immutable network = block.chainid;
    mapping(bytes32 => bool) private included;
    mapping(bytes32 => bytes32) public history;

    constructor(address source) {
        owner = source;
    }

    function recordForTest(Vm.Log calldata entry) external {
        require(msg.sender == tester && entry.emitter == owner);
        require(entry.topics.length == 3 && entry.topics[0] == ReceiptHistoryFixture.Installed.selector);
        (bytes32 role, bytes32 extra) = abi.decode(entry.data, (bytes32, bytes32));
        included[keccak256(abi.encode(entry.topics[1], entry.topics[2], role, extra))] = true;
    }

    function importLink(HistoryLink calldata l) external returns (bool) {
        if (block.chainid != network || !included[keccak256(abi.encode(l))]) return false;
        bytes32 prior = history[l.parent];
        if (l.parent != 0 && prior == 0) return false;
        history[l.child] = extendHistory(prior, l.role, l.extra);
        return true;
    }
}

contract ExternalHistoryTest is Test {
    StoredHistoryFixture retained = new StoredHistoryFixture();
    ReceiptHistoryFixture receipts = new ReceiptHistoryFixture();
    ExternalCacheFixture cache = new ExternalCacheFixture(address(receipts));

    function bootstrap() private pure returns (HistoryLink memory) {
        return HistoryLink("manager.1", 0, "bootstrap A", 0);
    }

    function grant() private pure returns (HistoryLink memory) {
        return HistoryLink("laptop.1", "manager.1", "grant A", "possession B");
    }

    function emitAndRecord(HistoryLink memory l) private {
        vm.recordLogs();
        receipts.install(l);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        assertEq(logs.length, 1);
        cache.recordForTest(logs[0]);
    }

    function test_import_only_the_selected_ancestry() public {
        HistoryLink memory root = bootstrap();
        HistoryLink memory laptop = grant();
        HistoryLink memory tree = HistoryLink("tree.1", "laptop.1", "grant B", 0);
        emitAndRecord(root);
        receipts.install(HistoryLink("unrelated.1", "manager.1", "grant A", "possession X"));
        emitAndRecord(laptop);
        emitAndRecord(tree);
        assertFalse(cache.importLink(laptop));
        assertTrue(cache.importLink(root));
        assertTrue(cache.importLink(laptop));
        assertTrue(cache.importLink(tree));
        retained.install(root);
        retained.install(laptop);
        retained.install(tree);
        assertEq(cache.history(tree.child), retained.history(tree.child));
        assertEq(cache.history("unrelated.1"), bytes32(0));
    }

    function test_bad_parent_network_and_substitution() public {
        emitAndRecord(bootstrap());
        emitAndRecord(grant());
        assertTrue(cache.importLink(bootstrap()));
        HistoryLink memory wrong = grant();
        wrong.parent = 0;
        assertFalse(cache.importLink(wrong));
        wrong = grant();
        wrong.role = "grant X";
        assertFalse(cache.importLink(wrong));
        vm.chainId(block.chainid + 1);
        assertFalse(cache.importLink(grant()));
        assertEq(cache.history("laptop.1"), bytes32(0));
    }

    function test_reset_inherits_prior_authority() public {
        HistoryLink memory release = HistoryLink("manager.2", "manager.1", "release A", "accept C");
        emitAndRecord(bootstrap());
        emitAndRecord(release);
        assertFalse(cache.importLink(release));
        assertTrue(cache.importLink(bootstrap()));
        assertTrue(cache.importLink(release));
        assertEq(cache.history("manager.2"), extendHistory(cache.history("manager.1"), release.role, release.extra));
    }

    function test_cost_new_reusable_row() public {
        HistoryLink memory child = grant();
        retained.install(bootstrap());
        receipts.install(bootstrap());
        retained.install(child);
        uint256 retainedGas = vm.lastCallGas().gasTotalUsed;
        receipts.install(child);
        uint256 receiptsGas = vm.lastCallGas().gasTotalUsed;
        console.log("stored runtime bytes", address(retained).code.length);
        console.log("emitting runtime bytes", address(receipts).code.length);
        console.log("stored install gas", retainedGas);
        console.log("emitting install gas", receiptsGas);
    }
}
