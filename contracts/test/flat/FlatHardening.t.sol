// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {LeanSphincsFVerifier} from "../../src/LeanSphincsFVerifier.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {Profile, Profiles, LeanSphincsProfile} from "../../src/flat/Profiles.sol";

/// Exposes the owner's Safe version check.
contract VersionGate is FlatSafeOwner {
    function from14() external view returns (bool) {
        return _safeFrom14(msg.sender);
    }
}

/// A caller that answers VERSION() with a fixed string, as every Safe release does.
contract Versioned {
    string public VERSION;

    constructor(string memory version) {
        VERSION = version;
    }

    function ask(VersionGate gate) external view returns (bool) {
        return gate.from14();
    }

    function legacy(FlatSafeOwner owner, bytes calldata data, bytes calldata envelope) external view returns (bytes4) {
        return owner.isValidSignature(data, envelope);
    }
}

/// A caller without VERSION().
contract Unversioned {
    function ask(VersionGate gate) external view returns (bool) {
        return gate.from14();
    }
}

/// A caller whose version is longer than one word.
contract LongVersion {
    function VERSION() external pure returns (string memory) {
        return "1.4.1-with-a-suffix-longer-than-one-word";
    }

    function ask(VersionGate gate) external view returns (bool) {
        return gate.from14();
    }
}

/// Two hardenings from the contract review of 15 December 2026: the owner refuses
/// Safes before 1.4 on the legacy entry point, and profile code that is an
/// EIP-7702 delegation.
contract FlatHardeningTest is Test {
    using Profiles for Profile;

    VersionGate gate;

    function setUp() public {
        gate = new VersionGate();
    }

    function from14(string memory version) internal returns (bool) {
        return new Versioned(version).ask(gate);
    }

    function test_safe_releases_from_1_4_pass() public {
        assertTrue(from14("1.4.1"));
        assertTrue(from14("1.5.0"));
        assertTrue(from14("1.4.0"));
        assertTrue(from14("1.10.0"));
        assertTrue(from14("2.0.0"));
    }

    function test_safe_releases_before_1_4_are_refused() public {
        assertFalse(from14("1.3.0"));
        assertFalse(from14("1.2.0"));
        assertFalse(from14("1.1.1"));
        assertFalse(from14("1.1.0"));
        assertFalse(from14("1.0.0"));
        assertFalse(from14("0.1.0"));
    }

    function test_callers_without_a_short_version_are_refused() public {
        assertFalse(new Unversioned().ask(gate));
        assertFalse(new LongVersion().ask(gate));
        vm.prank(makeAddr("an account without code"));
        assertFalse(gate.from14());
    }

    /// A message in the exact form of the named Safe. The gate has no keys, so what gets past the version check
    /// ends at the missing row.
    function message(address account) internal view returns (bytes memory data, bytes memory envelope) {
        bytes32 body = keccak256("a message");
        bytes32 domain = keccak256(
            abi.encode(keccak256("EIP712Domain(uint256 chainId,address verifyingContract)"), block.chainid, account)
        );
        data = abi.encodePacked(hex"1901", domain, keccak256(abi.encode(keccak256("SafeMessage(bytes message)"), body)));
        envelope = abi.encode(uint128(0), uint8(2), account, body, uint256(0));
    }

    /// The legacy entry point asks the named Safe for its version, whoever calls.
    function test_legacy_entry_refuses_safe_1_3() public {
        FlatSafeOwner owner = FlatSafeOwner(address(gate));
        Versioned old = new Versioned("1.3.0");
        (bytes memory data, bytes memory envelope) = message(address(old));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        old.legacy(owner, data, envelope);
        vm.prank(address(0));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.isValidSignature(data, envelope);

        Versioned current = new Versioned("1.4.1");
        (data, envelope) = message(address(current));
        vm.expectRevert(FlatOwner.Forbidden.selector);
        current.legacy(owner, data, envelope);
        vm.prank(address(0));
        vm.expectRevert(FlatOwner.Forbidden.selector);
        owner.isValidSignature(data, envelope);
    }

    function test_delegated_account_is_not_profile_code() public {
        address adapter = address(new LeanSphincsProfile());
        address verifier = address(new LeanSphincsFVerifier());
        Profile memory plain = Profile(adapter, adapter.codehash, verifier, verifier.codehash, 0, false);
        assertTrue(plain.present());

        (address delegatedAdapter, uint256 adapterKey) = makeAddrAndKey("delegated adapter");
        vm.signAndAttachDelegation(adapter, adapterKey);
        assertEq(uint8(delegatedAdapter.code[0]), 0xef);
        Profile memory viaAdapter =
            Profile(delegatedAdapter, delegatedAdapter.codehash, verifier, verifier.codehash, 0, false);
        assertFalse(viaAdapter.present());

        (address delegatedVerifier, uint256 verifierKey) = makeAddrAndKey("delegated verifier");
        vm.signAndAttachDelegation(verifier, verifierKey);
        Profile memory viaVerifier =
            Profile(adapter, adapter.codehash, delegatedVerifier, delegatedVerifier.codehash, 0, false);
        assertFalse(viaVerifier.present());
    }
}
