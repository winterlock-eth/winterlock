// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test, console} from "forge-std/Test.sol";

/// The transition derives these three words. context binds the original
/// group head, registration coordinates, chain, owner and reset era.
/// Each nonzero fact stands for a typed role and verifier profile.
struct StampStep {
    bytes32 context;
    bytes32 issuerFact;
    bytes32 possessionFact;
}

function bindStep(bytes32 prior, StampStep calldata s) pure returns (bytes32) {
    return
        keccak256(abi.encode(keccak256("Winterlock.registration.v1"), prior, s.context, s.issuerFact, s.possessionFact));
}

/// Compare the digest word only. Both fixtures assume an authorized
/// transition, canonical inputs and a freshly checked issuer stamp.
/// prior is zero only for bootstrap. Production must derive it internally.
contract PlainStampFixture {
    mapping(uint256 => bytes32) public stamp;
    event Installed(bytes32 indexed child, bytes32 indexed prior, bytes32 issuerFact, bytes32 possessionFact);

    function install(uint256 row, bytes32 prior, StampStep calldata s) external {
        stamp[row] = s.context;
        emit Installed(s.context, prior, s.issuerFact, s.possessionFact);
    }
}

contract BoundStampFixture {
    mapping(uint256 => bytes32) public stamp;
    event Installed(
        bytes32 indexed child, bytes32 indexed prior, bytes32 context, bytes32 issuerFact, bytes32 possessionFact
    );

    function install(uint256 row, bytes32 prior, StampStep calldata s) external {
        bytes32 child = bindStep(prior, s);
        stamp[row] = child;
        emit Installed(child, prior, s.context, s.issuerFact, s.possessionFact);
    }
}

/// Check the opening only. A real account obtains live from the verified
/// approval and separately interprets each fact under its own policy.
contract StampCheckFixture {
    function matches(bytes32 live, StampStep[] calldata steps) external pure returns (bool) {
        if (steps.length == 0 || steps.length > 32) return false;
        bytes32 prior;
        for (uint256 i; i < steps.length; ++i) {
            prior = bindStep(prior, steps[i]);
        }
        return prior == live;
    }
}

contract RegistrationStampTest is Test {
    PlainStampFixture plain = new PlainStampFixture();
    BoundStampFixture linked = new BoundStampFixture();
    StampCheckFixture check = new StampCheckFixture();

    function path() private pure returns (StampStep[] memory steps) {
        steps = new StampStep[](3);
        steps[0] = StampStep("manager.1", "bootstrap A", 0);
        steps[1] = StampStep("laptop.1", "grant A", "possession B");
        steps[2] = StampStep("tree.1", "grant B", 0);
    }

    function test_immediate_opening_survives_sibling_and_issuer_rotation() public {
        StampStep[] memory steps = path();
        linked.install(1, 0, steps[0]);
        linked.install(2, linked.stamp(1), steps[1]);
        linked.install(3, linked.stamp(2), steps[2]);
        assertTrue(check.matches(linked.stamp(3), steps));
        linked.install(4, linked.stamp(1), StampStep("sibling", "grant A", "possession D"));
        linked.install(2, linked.stamp(2), StampStep("laptop.2", "grant B", "possession C"));
        assertTrue(check.matches(linked.stamp(3), steps));
        assertFalse(check.matches(linked.stamp(2), steps));
    }

    function test_other_issuer_same_scheme_and_same_child_context() public {
        StampStep[] memory steps = path();
        linked.install(1, 0, steps[0]);
        bytes32 first = linked.stamp(1);
        linked.install(2, first, StampStep("manager.2", "grant A", "possession A"));
        linked.install(3, first, steps[1]);
        bytes32 viaFirst = linked.stamp(3);
        // Alternative run with identical child data and a different parent.
        linked.install(3, linked.stamp(2), steps[1]);
        assertNotEq(viaFirst, linked.stamp(3));
        linked.install(4, linked.stamp(3), steps[2]);
        assertFalse(check.matches(linked.stamp(4), steps));
    }

    function test_reset_cannot_truncate_or_substitute_ancestry() public {
        StampStep[] memory steps = path();
        steps[2] = StampStep("era.2", "release B", "accept C");
        linked.install(1, 0, steps[0]);
        linked.install(2, linked.stamp(1), steps[1]);
        linked.install(1, linked.stamp(2), steps[2]);
        bytes32 live = linked.stamp(1);
        assertTrue(check.matches(live, steps));
        StampStep[] memory shortPath = new StampStep[](1);
        shortPath[0] = steps[2];
        assertFalse(check.matches(live, shortPath));
        steps[0].context = "foreign owner";
        assertFalse(check.matches(live, steps));
        steps[0].context = "manager.1";
        steps[1].issuerFact = "grant X";
        assertFalse(check.matches(live, steps));
    }

    function test_cost_digest_update_and_opening() public {
        StampStep[] memory steps = path();
        bytes32 prior = keccak256("issuer");
        plain.install(2, prior, steps[1]);
        uint256 plainGas = vm.lastCallGas().gasTotalUsed;
        linked.install(2, prior, steps[1]);
        uint256 boundGas = vm.lastCallGas().gasTotalUsed;
        console.log("plain runtime", address(plain).code.length);
        console.log("linked runtime", address(linked).code.length);
        console.log("plain install", plainGas);
        console.log("linked install", boundGas);
        for (uint256 n = 3; n <= 32; n = n == 3 ? 8 : n * 2) {
            StampStep[] memory proof = new StampStep[](n);
            prior = 0;
            for (uint256 i; i < n; ++i) {
                proof[i] = StampStep(keccak256(abi.encode(i)), keccak256("role"), keccak256("extra"));
                linked.install(1, prior, proof[i]);
                prior = linked.stamp(1);
            }
            bool ok = check.matches(prior, proof);
            uint256 cost = vm.lastCallGas().gasTotalUsed;
            assertTrue(ok);
            console.log("links", n);
            console.log("opening gas", cost);
        }
    }
}
