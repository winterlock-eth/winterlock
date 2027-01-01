// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {BaseTransactionGuard} from "safe-v1.5.0/base/GuardManager.sol";
import {Enum} from "safe-v1.5.0/libraries/Enum.sol";
import {FlatSafeOwner, ISafeState, SafeEnvelope} from "./FlatSafeOwner.sol";
import {FlatOwner} from "./FlatOwner.sol";
import {Registration, Link, Role} from "./Registration.sol";

/// Optional, restrictive Safe transaction policy. Requires a canonical bundle
/// of exactly threshold signatures from members of one trusted implementation. Only applies to
/// execTransaction. Neither modules nor message handlers pass through here.
contract FlatTransactionGuard is BaseTransactionGuard {
    address public immutable safe;
    /// keccak256 of the members' 45-byte proxy code, which names the implementation.
    bytes32 public immutable memberProxy;
    uint256 public immutable maxLinks;
    mapping(bytes32 => bool) public allowed;
    /// Exclusive installation time (block timestamp) per historical role/profile fact. Zero means no time limit.
    mapping(bytes32 => uint256) public cutoff;
    error PolicyDenied();

    /// Pin one reviewed member proxy, including its implementation address. Every
    /// member's code is that proxy followed by its own 32-byte genesis key.
    /// Zero links selects current only.
    constructor(address account, bytes32 proxy, uint256 cap, bytes32[] memory facts) {
        require(account != address(0) && proxy != 0 && cap <= 256);
        safe = account;
        memberProxy = proxy;
        maxLinks = cap;
        for (uint256 i = 0; i < facts.length; ++i) {
            allowed[facts[i]] = true;
        }
    }

    function setAllowed(bytes32 fact, bool allow) external {
        if (msg.sender != safe) revert PolicyDenied();
        allowed[fact] = allow;
    }

    /// A cutoff restricts permission. It never grants permission or changes today's transaction check.
    /// The limit is compared with block timestamps. An Arbitrum block may carry a time up to 24 hours
    /// early, so there a grant made after the intended date can pass unless the limit is that much earlier.
    function setCutoff(bytes32 fact, uint256 exclusiveTime) external {
        if (msg.sender != safe) revert PolicyDenied();
        cutoff[fact] = exclusiveTime;
    }

    function _permitted(bytes32 fact, uint256 installedAt) private view returns (bool) {
        uint256 limit = cutoff[fact];
        return allowed[fact] && (limit == 0 || installedAt < limit);
    }

    /// Wallet preview only. Supply the live row's profile and historyRoot from the same snapshot.
    /// Each oldest-first link is the four data words from Installed, including the installation time.
    function preview(bytes32 profile, bytes32 root, bytes calldata evidence) public view returns (bool) {
        if (!allowed[Registration.fact(Role.Transaction, profile)]) return false;
        if (maxLinks == 0) return evidence.length == 0;
        if (evidence.length == 0 || evidence.length % 128 != 0 || evidence.length > maxLinks * 128) return false;
        bytes32 stamp;
        bytes32 prior;
        for (uint256 i = 0; i < evidence.length; i += 128) {
            (Link memory next, uint256 installedAt) = abi.decode(evidence[i:i + 128], (Link, uint256));
            if (!_permitted(next.authority, installedAt)) return false;
            if (next.acceptance != 0 && !_permitted(next.acceptance, installedAt)) return false;
            stamp = Registration.bind(stamp, next);
            prior = Registration.date(prior, stamp, installedAt);
        }
        return prior == root;
    }

    function _count(address owner, bytes calldata envelope, uint256 nonce) private view {
        if (!_member(owner)) revert PolicyDenied();
        (uint128 row, uint8 kind, address account,, bytes calldata evidence) = SafeEnvelope.split(envelope);
        if (kind > 1 || account != msg.sender || SafeEnvelope.nonce(envelope) != nonce) revert PolicyDenied();
        FlatOwner.Row memory live = FlatSafeOwner(owner).rowAt(row);
        if (live.stamp == 0) revert PolicyDenied();
        bytes32 root = maxLinks == 0 ? bytes32(0) : FlatSafeOwner(owner).historyRoot(row);
        if (!preview(live.key.profile, root, evidence)) revert PolicyDenied();
    }

    function _member(address owner) private view returns (bool trusted) {
        bytes32 proxy = memberProxy;
        assembly ("memory-safe") {
            if eq(extcodesize(owner), 77) {
                let p := mload(0x40)
                extcodecopy(owner, p, 0, 45)
                trusted := eq(keccak256(p, 45), proxy)
            }
        }
    }

    /// Safe checks membership, ordering, transaction hash and cryptographic
    /// validity before entering this hook. The runtime restriction and
    /// shared parser are essential to reusing that result.
    function checkTransaction(
        address,
        uint256,
        bytes memory,
        Enum.Operation,
        uint256,
        uint256,
        uint256,
        address,
        address payable,
        bytes calldata signatures,
        address
    ) external view override {
        if (msg.sender != safe) revert PolicyDenied();
        _check(signatures);
    }

    function _check(bytes calldata bundle) private view {
        uint256 nonce = ISafeState(safe).nonce() - 1;
        uint256 end = ISafeState(safe).getThreshold() * 65;
        uint256 cursor = end;
        for (uint256 i = 0; i < end; i += 65) {
            address owner = abi.decode(bundle[i:i + 32], (address));
            if (bundle[i + 64] != 0 || uint256(bytes32(bundle[i + 32:i + 64])) != cursor) revert PolicyDenied();
            uint256 length = uint256(bytes32(bundle[cursor:cursor + 32]));
            cursor += 32;
            _count(owner, bundle[cursor:cursor + length], nonce);
            cursor += length;
        }
        if (cursor != bundle.length) revert PolicyDenied();
    }

    function checkAfterExecution(bytes32, bool) external pure override {
        // All decisions are made before execution.
    }
}
