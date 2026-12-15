// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatTransactionGuard} from "../src/flat/FlatTransactionGuard.sol";
import {Registration, Link, Role} from "../src/flat/Registration.sol";

/// Local proof fixtures. The two synthetic accounts and runtime hashes
/// exercise every immutable without relying on a deployed Safe.
contract CheckGuard {
    bytes32 constant PROFILE = keccak256("guard test profile");

    function run(bytes32 member, bytes32 direct) external returns (bytes memory history, bytes memory current) {
        bytes32[] memory facts = new bytes32[](4);
        facts[0] = Registration.fact(Role.Transaction, PROFILE);
        facts[1] = Registration.fact(Role.Bootstrap, PROFILE);
        facts[2] = Registration.fact(Role.Grant, PROFILE);
        facts[3] = Registration.fact(Role.Possession, PROFILE);
        FlatTransactionGuard full =
            new FlatTransactionGuard(0x1111111111111111111111111111111111111111, member, 256, facts);
        FlatTransactionGuard simple =
            new FlatTransactionGuard(0x2222222222222222222222222222222222222222, direct, 0, facts);
        require(full.safe() == 0x1111111111111111111111111111111111111111);
        require(full.ownerRuntime() == member && full.maxLinks() == 256);
        require(simple.safe() == 0x2222222222222222222222222222222222222222);
        require(simple.ownerRuntime() == direct && simple.maxLinks() == 0);
        require(simple.preview(PROFILE, 0, ""));
        require(!simple.preview(PROFILE, 0, hex"01"));
        require(!simple.preview(bytes32(0), 0, ""));
        checkLinks(full, facts);
        return (address(full).code, address(simple).code);
    }

    function checkLinks(FlatTransactionGuard g, bytes32[] memory facts) private view {
        Link memory first = Link(keccak256("first"), facts[1], 0);
        Link memory second = Link(keccak256("second"), facts[2], facts[3]);
        bytes32 stamp = Registration.bind(0, first);
        bytes32 root = Registration.date(0, stamp, 9);
        bytes32 end = Registration.date(root, Registration.bind(stamp, second), 10);
        bytes memory pair = abi.encode(first, 9, second, 10);
        require(g.preview(PROFILE, root, abi.encode(first, 9)));
        require(g.preview(PROFILE, end, pair));
        require(!g.preview(PROFILE, end, ""));
        require(!g.preview(PROFILE, end, bytes.concat(pair, hex"00")));
        require(!g.preview(PROFILE, end, abi.encode(second, 10, first, 9)));
        require(!g.preview(PROFILE, end, abi.encode(first, 8, second, 10)));
        require(!g.preview(PROFILE, end, abi.encode(first, second)));
        require(!g.preview(PROFILE, root, pair));
        require(!g.preview(bytes32(0), end, pair));
        Link memory denied = Link(bytes32(0), facts[2], keccak256("not allowed"));
        require(!g.preview(PROFILE, Registration.date(0, Registration.bind(0, denied), 9), abi.encode(denied, 9)));
        denied = Link(bytes32(0), keccak256("not allowed"), 0);
        require(!g.preview(PROFILE, Registration.date(0, Registration.bind(0, denied), 9), abi.encode(denied, 9)));
        checkLimit(g, first);
    }

    struct Dated {
        Link step;
        uint256 height;
    }

    function checkLimit(FlatTransactionGuard g, Link memory step) private view {
        Dated[256] memory links;
        bytes32 stamp;
        bytes32 root;
        for (uint256 i = 0; i < links.length; ++i) {
            links[i] = Dated(step, i);
            stamp = Registration.bind(stamp, step);
            root = Registration.date(root, stamp, i);
        }
        bytes memory data = abi.encode(links);
        require(g.preview(PROFILE, root, data));
        bytes32 over = Registration.date(root, Registration.bind(stamp, step), 256);
        require(!g.preview(PROFILE, over, bytes.concat(data, abi.encode(step, 256))));
    }
}
