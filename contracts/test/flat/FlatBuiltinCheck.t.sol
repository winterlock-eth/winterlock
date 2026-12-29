// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {console} from "forge-std/Test.sol";
import {Profile, Profiles, D6Profile} from "../../src/flat/Profiles.sol";
import {StatelessKey, StatelessSigner} from "../utils/StatelessSigner.sol";
import {StatelessSignerF} from "../utils/StatelessSignerF.sol";
import {WotsTree, WotsParams, WotsKey, WotsSigner} from "../utils/WotsSigner.sol";
import {FlatOwnerDeployment} from "../../script/DeployFlatOwner.s.sol";
import {LeanSphincs160Deployment} from "../../script/DeployLeanSphincs160.s.sol";
import {MemberFixture} from "./Members.sol";

/// Both ways of checking a built-in profile: in place, as owners do, and through
/// the adapter, as Profiles.check does for any other profile.
contract BuiltinChecks {
    function inPlace(uint8 code, bytes32 key, bytes32 digest, uint64 index, uint8 height, bytes calldata proof)
        external
        view
        returns (bool)
    {
        return Profiles.checkBuiltin(code, key, digest, index, height, proof);
    }

    function viaAdapter(uint8 code, bytes32 key, bytes32 digest, uint64 index, uint8 height, bytes calldata proof)
        external
        view
        returns (bool)
    {
        return Profiles.check(Profiles.builtinProfile(code), key, digest, index, height, proof);
    }

    function stored(Profile memory p, bytes32 key, bytes32 digest, uint64 index, uint8 height, bytes calldata proof)
        external
        view
        returns (bool)
    {
        return Profiles.check(p, key, digest, index, height, proof);
    }
}

/// Checking a built-in profile in place gives the adapter's answer for every input
/// while the adapter is deployed. Without the adapter only the in-place check works.
contract FlatBuiltinCheckTest is MemberFixture {
    BuiltinChecks checks;
    WotsParams D6_PARAMS = WotsParams(24, 431, 4, 0);

    function setUp() public {
        deployShared();
        LeanSphincs160Deployment.deploy();
        checks = new BuiltinChecks();
    }

    /// Both answers, which must agree.
    function both(uint8 code, bytes32 key, bytes32 digest, uint64 index, uint8 height, bytes memory proof)
        internal
        view
        returns (bool answer)
    {
        answer = checks.inPlace(code, key, digest, index, height, proof);
        assertEq(answer, checks.viaAdapter(code, key, digest, index, height, proof), "in place and adapter differ");
    }

    function flip(bytes memory b, uint256 at) internal pure returns (bytes memory out) {
        out = bytes.concat(b);
        out[at] = bytes1(uint8(out[at]) ^ 1);
    }

    function test_d6_key_matches_the_adapter(bytes32 root, uint128 seed) public pure {
        assertEq(Profiles.d6Key(root, seed), D6Profile(Profiles.d6().adapter).keyOf(root, seed));
    }

    function test_lean_sphincs_f() public {
        StatelessKey memory sk = StatelessSignerF.testKey("builtin check");
        bytes32 key = StatelessSigner.publicKey(sk);
        bytes32 digest = keccak256("builtin check: leanSPHINCS-f");
        bytes memory proof = StatelessSignerF.sign(sk, digest);
        assertEq(proof.length, 4660);
        assertTrue(both(1, key, digest, 0, 0, proof));
        assertFalse(both(1, key, ~digest, 0, 0, proof));
        assertFalse(both(1, ~key, digest, 0, 0, proof));
        assertFalse(both(1, key, digest, 1, 0, proof));
        assertFalse(both(1, key, digest, 0, 1, proof));
        assertFalse(both(1, key, digest, 0, 0, flip(proof, 100)));
        assertFalse(both(1, key, digest, 0, 0, bytes.concat(proof, hex"00")));
        assertFalse(both(1, key, digest, 0, 0, ""));
        // A verifier answer of other than exactly one word is refused.
        address verifier = Profiles.leanSphincsF().dependency;
        vm.mockCall(verifier, bytes.concat(key, digest, proof), abi.encode(uint256(1), uint256(0)));
        assertFalse(both(1, key, digest, 0, 0, proof));
        vm.clearMockedCalls();
        logGas(1, key, digest, 0, 0, proof);
    }

    function test_lean_sphincs_original_known_answer() public view {
        // Not built in: owners check it through its adapter.
        Profile memory p = FlatOwnerDeployment.originalProfile();
        string memory json = vm.readFile("test/fixtures/leansphincs-keccak-kat.json");
        bytes32 root = vm.parseJsonBytes32(json, ".vectors[0].pkRoot");
        bytes32 seed = vm.parseJsonBytes32(json, ".vectors[0].pkSeed");
        bytes32 key = root | (seed >> 128);
        bytes32 digest = vm.parseJsonBytes32(json, ".vectors[0].message");
        bytes memory proof = vm.parseJsonBytes(json, ".vectors[0].sig");
        assertTrue(checks.stored(p, key, digest, 0, 0, proof));
        assertFalse(checks.stored(p, key, ~digest, 0, 0, proof));
        assertFalse(checks.stored(p, key ^ bytes32(uint256(1)), digest, 0, 0, proof));
        assertFalse(checks.stored(p, key, digest, 1, 0, proof));
        assertFalse(checks.stored(p, key, digest, 0, 1, proof));
        assertFalse(checks.stored(p, key, digest, 0, 0, flip(proof, 5000)));
        assertFalse(checks.stored(p, key, digest, 0, 0, bytes.concat(proof, hex"00")));
    }

    function test_lean_sphincs_160() public {
        string memory json = vm.readFile("test/fixtures/leansphincs-160-adapter.json");
        bytes memory pk = vm.parseJsonBytes(json, ".vectors[0].pk");
        bytes32 digest = vm.parseJsonBytes32(json, ".vectors[0].digest");
        bytes memory proof = bytes.concat(pk, vm.parseJsonBytes(json, ".vectors[0].sig"));
        bytes32 key = keccak256(pk);
        assertEq(proof.length, 6812);
        assertTrue(both(2, key, digest, 0, 0, proof));
        assertFalse(both(2, key, ~digest, 0, 0, proof));
        assertFalse(both(2, ~key, digest, 0, 0, proof));
        assertFalse(both(2, key, digest, 1, 0, proof));
        assertFalse(both(2, key, digest, 0, 1, proof));
        assertFalse(both(2, key, digest, 0, 0, flip(proof, 5)));
        assertFalse(both(2, key, digest, 0, 0, flip(proof, 100)));
        assertFalse(both(2, key, digest, 0, 0, flip(proof, 6811)));
        assertFalse(both(2, key, digest, 0, 0, bytes.concat(proof, hex"00")));
        assertFalse(both(2, key, digest, 0, 0, ""));
        logGas(2, key, digest, 0, 0, proof);
        // A verifier answer of other than exactly one word is refused.
        vm.mockCall(Profiles.leanSphincs160().dependency, bytes(""), abi.encode(uint256(1), uint256(0)));
        assertFalse(both(2, key, digest, 0, 0, proof));
    }

    function test_lean_sphincs_160_every_fixture_vector() public view {
        string memory json = vm.readFile("test/fixtures/leansphincs-160-adapter.json");
        for (uint256 i; i < 4; ++i) {
            string memory item = string.concat(".vectors[", vm.toString(i), "]");
            bytes memory pk = vm.parseJsonBytes(json, string.concat(item, ".pk"));
            bytes32 digest = vm.parseJsonBytes32(json, string.concat(item, ".digest"));
            bytes memory sig = vm.parseJsonBytes(json, string.concat(item, ".sig"));
            assertTrue(both(2, keccak256(pk), digest, 0, 0, bytes.concat(pk, sig)));
        }
    }

    function d6Proof(WotsKey memory tree, uint256 index, bytes32 digest) internal pure returns (bytes memory) {
        bytes memory sig = WotsSigner.sign(tree.p, tree.seed, tree.skSeed, index, digest);
        return bytes.concat(abi.encode(tree.root, tree.seed), sig, WotsTree.path(tree, index));
    }

    function test_d6_every_leaf_and_each_refusal() public view {
        WotsKey memory tree = WotsTree.create(D6_PARAMS, 77, keccak256("builtin check: D6"), 2, 2);
        bytes32 key = Profiles.d6Key(tree.root, tree.seed);
        bytes32 digest = keccak256("builtin check: D6 digest");
        for (uint64 i = 0; i < 4; ++i) {
            bytes memory proof = d6Proof(tree, i, digest);
            assertTrue(both(3, key, digest, i, 2, proof));
            assertFalse(both(3, key, ~digest, i, 2, proof));
            assertFalse(both(3, key, digest, i ^ 1, 2, proof));
        }
        bytes memory good = d6Proof(tree, 2, digest);
        assertFalse(both(3, key, digest, 2, 0, good)); // height 0
        assertFalse(both(3, key, digest, 2, 3, good)); // length for another height
        assertFalse(both(3, key, digest, 2, 65, good));
        assertFalse(both(3, key, digest, 4, 2, good)); // index beyond the tree
        assertFalse(both(3, ~key, digest, 2, 2, good));
        assertFalse(both(3, key, digest, 2, 2, flip(good, 200)));
        assertFalse(both(3, key, digest, 2, 2, bytes.concat(good, hex"00")));
        // A seed word beyond 128 bits: the adapter's decoder reverts.
        bytes memory wide = bytes.concat(good);
        wide[32] = 0x01;
        assertFalse(both(3, key, digest, 2, 2, wide));
        // A root with low bits set, and a zero root, each with a matching key.
        bytes memory low = bytes.concat(good);
        low[31] = 0x01;
        bytes32 lowRoot = bytes32(uint256(tree.root) | 1);
        assertFalse(both(3, Profiles.d6Key(lowRoot, tree.seed), digest, 2, 2, low));
        bytes memory zero = bytes.concat(new bytes(32), this.tail(good, 32));
        assertFalse(both(3, Profiles.d6Key(0, tree.seed), digest, 2, 2, zero));
        logGas(3, key, digest, 2, 2, good);
    }

    function tail(bytes calldata b, uint256 from) external pure returns (bytes memory) {
        return b[from:];
    }

    /// Random inputs agree. For D6 the key is often made to match the proof's own
    /// root and seed, so the call reaches the verifier.
    function testFuzz_agree(
        uint8 code,
        bytes32 key,
        bytes32 digest,
        uint64 index,
        uint8 height,
        bytes32 fill,
        bool matchKey
    ) public view {
        code = uint8(bound(code, 1, 3));
        uint256 length = code == 1 ? 4660 : code == 2 ? 6812 : 1240 + 24 * uint256(bound(height, 0, 64));
        if (uint256(fill) % 7 == 0) length = uint256(fill) % 7000;
        bytes memory proof = new bytes(length);
        for (uint256 i = 0; i < length; i += 32) {
            bytes32 word = keccak256(abi.encode(fill, i));
            assembly ("memory-safe") {
                mstore(add(add(proof, 32), i), word)
            }
        }
        if (code == 3 && length >= 64) {
            bytes32 root = bytes32(bytes24(keccak256(abi.encode(fill, "root"))));
            uint128 seed = uint128(uint256(fill));
            assembly ("memory-safe") {
                mstore(add(proof, 32), root)
                mstore(add(proof, 64), seed)
            }
            if (matchKey) key = Profiles.d6Key(root, seed);
        }
        if (code == 2 && length >= 40 && matchKey) {
            assembly ("memory-safe") {
                key := keccak256(add(proof, 32), 40)
            }
        }
        both(code, key, digest, index, height, proof);
    }

    function test_missing_verifier_fails_both_ways() public {
        WotsKey memory tree = WotsTree.create(D6_PARAMS, 78, keccak256("builtin check: D6 missing"), 2, 2);
        bytes32 key = Profiles.d6Key(tree.root, tree.seed);
        bytes32 digest = keccak256("builtin check: missing");
        bytes memory proof = d6Proof(tree, 0, digest);
        assertTrue(both(3, key, digest, 0, 2, proof));
        address verifier = Profiles.d6().dependency;
        bytes memory code = verifier.code;
        vm.etch(verifier, bytes.concat(code, hex"00"));
        assertFalse(both(3, key, digest, 0, 2, proof));
        vm.etch(verifier, "");
        assertFalse(both(3, key, digest, 0, 2, proof));
        vm.etch(verifier, code);
        assertTrue(both(3, key, digest, 0, 2, proof));
    }

    /// The one intended difference: owners never call a built-in adapter.
    function test_adapter_is_not_needed_in_place() public {
        WotsKey memory tree = WotsTree.create(D6_PARAMS, 79, keccak256("builtin check: D6 adapter"), 2, 2);
        bytes32 key = Profiles.d6Key(tree.root, tree.seed);
        bytes32 digest = keccak256("builtin check: adapter");
        bytes memory proof = d6Proof(tree, 1, digest);
        vm.etch(Profiles.d6().adapter, "");
        assertTrue(checks.inPlace(3, key, digest, 1, 2, proof));
        assertFalse(checks.viaAdapter(3, key, digest, 1, 2, proof));
    }

    function logGas(uint8 code, bytes32 key, bytes32 digest, uint64 index, uint8 height, bytes memory proof)
        internal
        view
    {
        uint256 start = gasleft();
        checks.inPlace(code, key, digest, index, height, proof);
        uint256 inPlace = start - gasleft();
        start = gasleft();
        checks.viaAdapter(code, key, digest, index, height, proof);
        console.log("built-in", code);
        console.log("  in place (warm)", inPlace, "via adapter (warm)", start - gasleft());
    }
}
