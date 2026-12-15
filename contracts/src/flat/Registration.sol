// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Fixed-width openings in bootstrap-to-leaf order. Each nonzero fact binds
/// the use and the full profile ID. Zero is reserved for an absent second fact.
struct Link {
    bytes32 context;
    bytes32 authority;
    bytes32 acceptance;
}

enum Role {
    Bootstrap,
    Grant,
    Possession,
    Release,
    Acceptance,
    Transaction,
    Message
}

library Registration {
    function fact(Role role, bytes32 profile) internal pure returns (bytes32 result) {
        result = keccak256(abi.encode(keccak256("Winterlock.fact.v1"), role, profile));
        require(result != 0);
    }

    function bind(bytes32 prior, Link memory step) internal pure returns (bytes32 result) {
        result = keccak256(abi.encode(keccak256("Winterlock.registration.v1"), prior, step));
        require(result != 0);
    }

    /// The original stamp stays predictable before inclusion. Only this
    /// second commitment depends on when the EVM installed each ancestor:
    /// installedAt is the installing block's timestamp. Dates compare across
    /// chains only within each chain's clock rules: an Arbitrum block may carry
    /// a time up to 24 hours before the real one.
    function date(bytes32 priorRoot, bytes32 stamp, uint256 installedAt) internal pure returns (bytes32 result) {
        result = keccak256(abi.encode(keccak256("Winterlock.history.v3"), priorRoot, stamp, installedAt));
        require(result != 0);
    }
}
