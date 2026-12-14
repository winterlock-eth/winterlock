// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {IAdminOwner} from "../../src/safe/IAdminOwner.sol";

/// Research fixture only. One pinned registry, Safe, device, owner and tree.
/// The signer must authenticate finalized storage of this exact registry.
/// Slot 1, setting 1, start 0 and height 4 match SafeAdminOwnerTest.
contract LeafReservations {
    ISafe public immutable safe;
    IAdminOwner public immutable owner;
    bytes32 public immutable root;
    address private immutable verifier;
    bytes32 private immutable device;
    uint256 private immutable chain;
    mapping(uint256 index => bytes32 digest) public reserved;

    constructor(ISafe s, IAdminOwner o, bytes32 r, address v, bytes32 k) {
        safe = s;
        owner = o;
        root = r;
        verifier = v;
        device = k;
        chain = block.chainid;
    }

    function statement(uint256 index, bytes32 digest) public view returns (bytes32) {
        return
            keccak256(abi.encode("Winterlock.test.reserve.v1", chain, address(this), safe, owner, root, index, digest));
    }

    function _write(uint256 index, bytes32 digest) private {
        require(block.chainid == chain && index < 16 && digest != bytes32(0), "domain");
        bytes32 prior = reserved[index];
        require(prior == 0 || prior == digest, "already bound");
        reserved[index] = digest;
    }

    function _authenticate(bytes32 message, bytes calldata proof) private view {
        (bool ok, bytes memory result) = verifier.staticcall(abi.encodePacked(device, message, proof));
        require(ok && result.length == 32 && abi.decode(result, (uint256)) == 1, "device");
    }

    /// The reusable device signature lets anyone relay a replacement request.
    function bind(uint256 index, bytes32 digest, bytes calldata proof) external {
        _authenticate(statement(index, digest), proof);
        _write(index, digest);
    }

    function planStatement(bytes32[] calldata digests) public view returns (bytes32) {
        return keccak256(abi.encode("Winterlock.test.plan.v1", chain, address(this), safe, owner, root, digests));
    }

    /// Reserve each nonce's first leaf. Leave its second leaf for a replacement.
    function enrollPlan(bytes calldata enrollment, bytes32[] calldata digests, bytes calldata proof) external {
        require(digests.length > 0 && digests.length <= 8, "size");
        _authenticate(planStatement(digests), proof);
        owner.enroll(address(safe), 1, root, 4, 0, enrollment);
        for (uint256 i; i < digests.length; ++i) {
            _write(2 * i, digests[i]);
        }
    }

    /// Safe has incremented its nonce when a successful batch calls here.
    /// The Safe may reserve a future signing opportunity. This does not
    /// authorize the device to sign without separate user approval.
    function next(bytes32 digest) external {
        require(msg.sender == address(safe), "Safe only");
        _write(2 * safe.nonce(), digest);
    }
}
