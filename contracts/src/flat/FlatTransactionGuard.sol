// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {BaseTransactionGuard} from "safe-v1.5.0/base/GuardManager.sol";
import {Enum} from "safe-v1.5.0/libraries/Enum.sol";
import {FlatSafeOwner, ISafeState, SafeEnvelope} from "./FlatSafeOwner.sol";
import {FlatOwner} from "./FlatOwner.sol";
import {Registration, Link, Role} from "./Registration.sol";

/// Optional, restrictive Safe transaction policy. Requires a canonical bundle
/// of exactly threshold signatures with the same trusted owner runtime. Only applies to
/// execTransaction. Neither modules nor message handlers pass through here.
contract FlatTransactionGuard is BaseTransactionGuard {
    address public immutable safe;
    bytes32 public immutable ownerRuntime;
    uint256 public immutable maxLinks;
    mapping(bytes32 => bool) public allowed;
    error PolicyDenied();

    /// Pin the direct owner runtime or one reviewed immutable member proxy
    /// runtime including its implementation address. Zero links selects current only.
    constructor(address account, bytes32 runtime, uint256 cap, bytes32[] memory facts) {
        require(account != address(0) && runtime != 0 && cap <= 256);
        safe = account;
        ownerRuntime = runtime;
        maxLinks = cap;
        for (uint256 i = 0; i < facts.length; ++i) {
            allowed[facts[i]] = true;
        }
    }

    function setAllowed(bytes32 fact, bool allow) external {
        if (msg.sender != safe) revert PolicyDenied();
        allowed[fact] = allow;
    }

    /// Wallet preview only. The guard reads profile and stamp from the same
    /// live row as the owner after Safe validated its exact signature.
    function preview(bytes32 profile, bytes32 stamp, bytes calldata evidence) public view returns (bool) {
        if (!allowed[Registration.fact(Role.Transaction, profile)]) return false;
        if (maxLinks == 0) return evidence.length == 0;
        if (evidence.length == 0 || evidence.length % 96 != 0 || evidence.length > maxLinks * 96) return false;
        bytes32 prior = 0;
        for (uint256 i = 0; i < evidence.length; i += 96) {
            Link memory next = abi.decode(evidence[i:i + 96], (Link));
            if (!allowed[next.authority] || (next.acceptance != 0 && !allowed[next.acceptance])) return false;
            prior = Registration.bind(prior, next);
        }
        return prior == stamp;
    }

    function _count(address owner, bytes calldata envelope, uint256 nonce) private view {
        if (owner.codehash != ownerRuntime || owner.code.length == 0) revert PolicyDenied();
        (uint128 row, uint8 kind,, bytes calldata evidence) = SafeEnvelope.split(envelope);
        if (kind > 1 || uint256(bytes32(envelope[352:384])) != nonce) revert PolicyDenied();
        FlatOwner.Row memory live = FlatSafeOwner(owner).rowAt(row);
        if (live.stamp == 0 || !preview(live.key.profile, live.stamp, evidence)) revert PolicyDenied();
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
