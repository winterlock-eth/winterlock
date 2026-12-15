// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test, console} from "forge-std/Test.sol";
import {StatelessSignerF, StatelessKey, StatelessSigner} from "../utils/StatelessSignerF.sol";
import {LeanSphincsFVerifier} from "../../src/LeanSphincsFVerifier.sol";
import {Profile, Profiles, IFlatVerifier, LeanSphincsProfile} from "../../src/flat/Profiles.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {DirectOwner} from "./DirectOwner.sol";
import {DEADLINE, signed} from "./Signed.sol";

/// Verifies only a threshold and a digest. It knows nothing about owner operations.
contract Quorum is IFlatVerifier {
    struct Evidence {
        bytes32[3] keys;
        uint8 first;
        uint8 second;
        bytes a;
        bytes b;
    }

    function valid(address verifier, bytes32 key, bytes32 digest, bytes memory proof) private view returns (bool) {
        (bool ok, bytes memory data) = verifier.staticcall(abi.encodePacked(key, digest, proof));
        return ok && data.length == 32 && abi.decode(data, (uint256)) == 1;
    }

    function verify(
        address dep,
        bytes32 params,
        bytes32 material,
        bytes32 digest,
        uint64 index,
        uint8 height,
        bytes calldata proof
    ) external view returns (bool) {
        if (params != 0 || index != 0 || height != 0) return false;
        Evidence memory e = abi.decode(proof, (Evidence));
        bytes32[3] memory keys = e.keys;
        if (
            material != keccak256(abi.encode(keys)) || e.first >= e.second || e.second >= 3 || keys[0] == keys[1]
                || keys[0] == keys[2] || keys[1] == keys[2]
        ) return false;
        return valid(dep, keys[e.first], digest, e.a) && valid(dep, keys[e.second], digest, e.b);
    }
}

abstract contract RecoveryBase is Test {
    using Profiles for Profile;
    FlatSafeOwner owner;
    uint128 constant G = 1 << 64;
    bytes32[3] guardians;
    Profile normal;
    Profile recovery;
    FlatOwner.Plan next;

    function signer(uint256 label) internal pure returns (StatelessKey memory) {
        return StatelessSignerF.key(keccak256(abi.encode("flat.social.fixture", label)), 8);
    }

    function sign(uint256 label, bytes32 digest) internal pure returns (bytes memory) {
        return StatelessSignerF.sign(signer(label), digest);
    }

    function approvals(bytes32 digest) internal view returns (bytes memory) {
        return abi.encode(Quorum.Evidence(guardians, 0, 2, sign(1, digest), sign(3, digest)));
    }

    function setUp() public virtual {
        address verifier = address(new LeanSphincsFVerifier());
        address adapter = address(new LeanSphincsProfile());
        normal = Profile(adapter, adapter.codehash, verifier, verifier.codehash, 0, false);
        owner = new DirectOwner(normal, StatelessSigner.publicKey(signer(0)));
        adapter = address(new Quorum());
        recovery = Profile(adapter, adapter.codehash, verifier, verifier.codehash, 0, false);
        owner.configure(0, recovery, true, signed(sign(0, owner.configureDigest(0, recovery.id(), true, DEADLINE))), 0);
        for (uint256 i = 0; i < 3; i++) {
            guardians[i] = StatelessSigner.publicKey(signer(i + 1));
        }
        FlatOwner.Key memory k =
            FlatOwner.Key(recovery.id(), keccak256(abi.encode(guardians)), address(0), 0, 0, owner.RECOVER());
        owner.edit(
            0,
            G,
            k,
            signed(sign(0, owner.editDigest(0, G, k, false, DEADLINE))),
            approvals(owner.editDigest(0, G, k, true, DEADLINE)),
            0
        );
        next = FlatOwner.Plan(2, 0, normal.id(), StatelessSigner.publicKey(signer(4)));
    }

    function recoveryProofs() internal view returns (bytes memory, bytes memory) {
        return
            (
                approvals(owner.resetDigest(G, next, false, DEADLINE)),
                sign(4, owner.resetDigest(G, next, true, DEADLINE))
            );
    }

    function migrateManager() internal returns (bytes32 replacement) {
        address adapter = address(new LeanSphincsProfile());
        Profile memory alt = Profile(adapter, adapter.codehash, normal.dependency, normal.dependencyRuntime, 0, false);
        replacement = alt.id();
        owner.configure(0, alt, true, signed(sign(0, owner.configureDigest(0, replacement, true, DEADLINE))), 0);
        FlatOwner.Key memory incoming =
            FlatOwner.Key(replacement, StatelessSigner.publicKey(signer(5)), address(0), 0, 0, 3);
        owner.edit(
            0,
            0,
            incoming,
            signed(sign(0, owner.editDigest(0, 0, incoming, false, DEADLINE))),
            sign(5, owner.editDigest(0, 0, incoming, true, DEADLINE)),
            0
        );
    }

    function test_recovery_is_exclusive_and_global() public {
        FlatOwner.Key memory incoming = owner.rowAt(G).key;
        incoming.rights |= owner.TX();
        bytes memory grant = sign(0, owner.editDigest(0, G * 2, incoming, false, DEADLINE));
        vm.expectRevert(FlatOwner.InvalidKey.selector);
        owner.edit(0, G * 2, incoming, signed(grant), "", 0);
        incoming.rights = owner.RECOVER();
        incoming.scope = address(567);
        grant = sign(0, owner.editDigest(0, G * 2, incoming, false, DEADLINE));
        vm.expectRevert(FlatOwner.InvalidKey.selector);
        owner.edit(0, G * 2, incoming, signed(grant), "", 0);
    }

    function test_recovery_requires_quorum_and_possession() public {
        (bytes memory release, bytes memory accept) = recoveryProofs();
        Quorum.Evidence memory bad = abi.decode(release, (Quorum.Evidence));
        bad.second = bad.first;
        bad.b = bad.a;
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.reset(G, next, signed(abi.encode(bad)), signed(accept));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.reset(G, next, signed(release), signed(""));
        owner.reset(G, next, signed(release), signed(accept));
        console.log("reset gas", vm.lastCallGas().gasTotalUsed);
        assertEq(owner.rowAt(0).key.material, next.material);
        assertEq(owner.rowAt(G).stamp, 0);
        assertFalse(owner.active(recovery.id()));
        vm.expectRevert(FlatOwner.NoManager.selector);
        owner.reset(G, next, signed(release), signed(accept));
        // Only the successor can now administer this same owner.
        owner.configure(0, recovery, true, signed(sign(4, owner.configureDigest(0, recovery.id(), true, DEADLINE))), 0);
        assertTrue(owner.active(recovery.id()));
    }

    function test_quorum_cannot_administer() public {
        bytes32 d = owner.configureDigest(G, normal.id(), false, DEADLINE);
        bytes memory proof = approvals(d);
        assertTrue(
            IFlatVerifier(recovery.adapter).verify(recovery.dependency, 0, owner.rowAt(G).key.material, d, 0, 0, proof)
        );
        vm.expectRevert(FlatOwner.NoManager.selector);
        owner.configure(G, normal, false, signed(proof), 0);
        FlatOwner.Key memory blank;
        vm.expectRevert(FlatOwner.Forbidden.selector);
        owner.edit(G, 0, blank, signed(""), "", 0);
        vm.expectRevert(FlatOwner.NoManager.selector);
        owner.retireGroup(G, 0, signed(""), 0);
    }
}
