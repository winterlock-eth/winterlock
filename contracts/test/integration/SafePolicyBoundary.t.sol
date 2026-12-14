// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {IGuardManager} from "safe-v1.5.0/interfaces/IGuardManager.sol";
import {Enum} from "safe-v1.5.0/libraries/Enum.sol";
import {BaseTransactionGuard} from "safe-v1.5.0/base/GuardManager.sol";
import {SafeHarness, SafeTx, OwnerSignature, IERC1271} from "../utils/SafeHarness.sol";

/// Local stand-in for a policy-independent owner. Each opaque test proof
/// denotes one authorized digest and one profile. No real key is created.
contract ReportOwnerFixture {
    address private immutable tester = msg.sender;
    mapping(bytes32 proof => bytes32 digest) private expected;
    mapping(bytes32 bundleHash => bytes32 profile) public profileOf;

    function bundle(bytes32 proof) public view returns (bytes memory) {
        OwnerSignature[] memory sigs = new OwnerSignature[](1);
        sigs[0] = SafeHarness.contractSig(address(this), abi.encode(proof));
        return SafeHarness.pack(sigs);
    }

    function issue(bytes32 digest, bytes32 profile) external returns (bytes memory packed) {
        require(msg.sender == tester && digest != 0 && profile != 0);
        bytes32 proof = keccak256(abi.encode(digest, profile));
        expected[proof] = digest;
        packed = bundle(proof);
        // Only this fixture's canonical 1-of-1 encoding has a known report.
        profileOf[keccak256(packed)] = profile;
    }

    function valid(bytes32 digest, bytes calldata proof) private view returns (bool) {
        return digest != 0 && proof.length == 32 && expected[bytes32(proof)] == digest;
    }

    function isValidSignature(bytes32 digest, bytes calldata proof) external view returns (bytes4) {
        return valid(digest, proof) ? msg.sig : bytes4(0);
    }

    function isValidSignature(bytes calldata data, bytes calldata proof) external view returns (bytes4) {
        return valid(keccak256(data), proof) ? msg.sig : bytes4(0);
    }
}

/// Tests guard ordering only. A production integration needs independent
/// decoding of every counted signature and Safe-controlled policy updates.
contract ProfileGuardFixture is BaseTransactionGuard {
    address private immutable tester = msg.sender;
    ReportOwnerFixture private immutable owner;
    bytes32 private allowed;
    error PolicyDenied();

    constructor(ReportOwnerFixture owner_, bytes32 profile) {
        owner = owner_;
        allowed = profile;
    }

    function setForTest(bytes32 profile) external {
        require(msg.sender == tester);
        allowed = profile;
    }

    function preview(bytes32 profile) public view returns (bool) {
        return profile != 0 && profile == allowed;
    }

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
        bytes memory signatures,
        address
    ) external view override {
        if (!preview(owner.profileOf(keccak256(signatures)))) revert PolicyDenied();
    }

    function checkAfterExecution(bytes32, bool) external pure override {}
}

abstract contract SafePolicyBoundary is Test {
    using SafeHarness for ISafe;

    bytes32 constant A = keccak256("profile A");
    bytes32 constant B = keccak256("profile B");
    address recipient = makeAddr("recipient");
    ISafe safe;
    ReportOwnerFixture owner;
    ProfileGuardFixture guard;

    function version() internal pure virtual returns (string memory);

    function setUp() public {
        owner = new ReportOwnerFixture();
        guard = new ProfileGuardFixture(owner, A);
        address[] memory members = new address[](1);
        members[0] = address(owner);
        safe = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 1, 0);
        vm.deal(address(safe), 1 ether);
        SafeTx memory install =
            SafeHarness.call(address(safe), abi.encodeCall(IGuardManager.setGuard, (address(guard))), 0);
        assertTrue(safe.exec(install, owner.issue(safe.hash(install), A)));
        assertEq(safe.nonce(), 1);
    }

    function test_dummy_rejected_before_guard() public {
        SafeTx memory t = SafeHarness.transfer(recipient, 1, 1);
        assertTrue(guard.preview(A));
        bytes memory dummy = owner.bundle(bytes32(0));
        vm.expectRevert(bytes("GS024"));
        safe.exec(t, dummy);
        assertEq(safe.nonce(), 1);
        assertEq(recipient.balance, 0);
    }

    function test_real_profile_rechecked_after_preview() public {
        SafeTx memory t = SafeHarness.transfer(recipient, 1, 1);
        assertTrue(guard.preview(A));
        bytes memory signed = owner.issue(safe.hash(t), A);
        guard.setForTest(B);
        vm.expectRevert(ProfileGuardFixture.PolicyDenied.selector);
        safe.exec(t, signed);
        assertEq(safe.nonce(), 1);
        assertEq(recipient.balance, 0);
        assertTrue(safe.exec(t, owner.issue(safe.hash(t), B)));
        assertEq(safe.nonce(), 2);
        assertEq(recipient.balance, 1);
    }

    /// Profile B represents a reusable message key here. A transaction
    /// guard cannot define the policy of the separate SafeMessage route.
    function test_message_validation_is_independent_of_transaction_guard() public {
        bytes32 appHash = keccak256("test message");
        bytes32 digest = safe.safeMessageHash(SafeHarness.messageHash(appHash));
        bytes memory signed = owner.issue(digest, B);
        assertFalse(guard.preview(B));
        assertEq(IERC1271(address(safe)).isValidSignature(appHash, signed), IERC1271.isValidSignature.selector);
        assertEq(safe.nonce(), 1);
    }

    function test_preview_for_another_profile_does_not_authorize() public {
        SafeTx memory t = SafeHarness.transfer(recipient, 1, 1);
        assertTrue(guard.preview(A));
        assertFalse(guard.preview(B));
        bytes memory signed = owner.issue(safe.hash(t), B);
        vm.expectRevert(ProfileGuardFixture.PolicyDenied.selector);
        safe.exec(t, signed);
        assertEq(safe.nonce(), 1);
        assertEq(recipient.balance, 0);
    }
}

contract PolicyBoundary141 is SafePolicyBoundary {
    function version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract PolicyBoundary150 is SafePolicyBoundary {
    function version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
