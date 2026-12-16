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
        return _safeFrom14();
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

    /// The legacy entry point stops a Safe 1.3.0 before it reads the envelope.
    function test_legacy_entry_refuses_safe_1_3() public {
        bytes memory data = new bytes(66);
        bytes memory envelope = new bytes(64);
        envelope[63] = 0x07; // kind 7: the envelope parser itself refuses this
        FlatSafeOwner owner = FlatSafeOwner(address(gate));
        Versioned old = new Versioned("1.3.0");
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        old.legacy(owner, data, envelope);
        Versioned current = new Versioned("1.4.1");
        try current.legacy(owner, data, envelope) {
            fail();
        } catch (bytes memory reason) {
            assertNotEq(bytes4(reason), FlatOwner.InvalidProof.selector, "1.4.1 passes the version check");
        }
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
