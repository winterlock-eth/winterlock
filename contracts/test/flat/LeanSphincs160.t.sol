// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test, console} from "forge-std/Test.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {FlatMigrationFixture} from "./FlatSafe.t.sol";
import {SafeHarness, SafeTx} from "../utils/SafeHarness.sol";
import {StatelessSignerF, StatelessKey, StatelessSigner} from "../utils/StatelessSignerF.sol";
import {Create2Deployment as Create2} from "../../script/Create2Deployment.sol";
import {FlatOwnerDeployment as Deployment} from "../../script/DeployFlatOwner.s.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {IFlatVerifier, Profile, Profiles} from "../../src/flat/Profiles.sol";
import {LeanSphincs160Profile} from "../../src/flat/LeanSphincs160Profile.sol";

/// The only function of the vendored verifier (vendor/lean-sphincs/evm/src/LeanSphincs.sol).
interface ILeanSphincs160 {
    function verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes calldata sig) external pure returns (bool);
}

/// Profiles.check from a contract frame, as FlatOwner calls it, and the gas it uses.
contract ProfileCheckHarness {
    using Profiles for Profile;

    function check(Profile calldata p, bytes32 key, bytes32 digest, uint64 index, uint8 height, bytes calldata proof)
        external
        view
        returns (bool)
    {
        Profile memory q = p;
        return q.check(key, digest, index, height, proof);
    }

    /// Twice in one transaction: the first check finds the adapter and the verifier cold, the second warm.
    function measure(Profile calldata p, bytes32 key, bytes32 digest, bytes calldata proof)
        external
        view
        returns (bool first, uint256 cold, bool second, uint256 warm)
    {
        Profile memory q = p;
        cold = gasleft();
        first = q.check(key, digest, 0, 0, proof);
        cold -= gasleft();
        warm = gasleft();
        second = q.check(key, digest, 0, 0, proof);
        warm -= gasleft();
    }

    /// The verifier alone, called a second time in one transaction, as upstream measures it.
    function verifierWarm(address verifier, bytes calldata data) external view returns (bool ok, uint256 warm) {
        (ok,) = verifier.staticcall(data);
        warm = gasleft();
        (bool again, bytes memory result) = verifier.staticcall(data);
        warm -= gasleft();
        ok = ok && again && result.length == 32 && abi.decode(result, (uint256)) == 1;
    }
}

/// Requires byte for byte the expected call, then answers with `size` bytes that start with `word`, or reverts
/// with them.
contract ExactCallProbe {
    bytes32 private immutable expected;
    uint256 private immutable size;
    uint256 private immutable word;
    bool private immutable failed;

    constructor(bytes memory data, uint256 n, uint256 value, bool fail) {
        expected = keccak256(data);
        size = n;
        word = value;
        failed = fail;
    }

    fallback() external {
        require(keccak256(msg.data) == expected);
        uint256 n = size;
        uint256 value = word;
        bool fail = failed;
        assembly {
            mstore(0, value)
            if fail { revert(0, n) }
            return(0, n)
        }
    }
}

/// The pins, the vendored verifier's build and the fixtures. Upstream is under audit: the verifier and the adapter
/// are tested here, not proved.
abstract contract LeanSphincs160Fixture is Test {
    /// Built by setup.sh with upstream's own foundry.toml: solc 0.8.39, via-IR, 1,000,000 optimizer runs, EVM version
    /// cancun, metadata hash included.
    string internal constant VERIFIER_ARTIFACT = "vendor/lean-sphincs/evm/out/LeanSphincs.sol/LeanSphincs.json";
    /// keccak256 of the verifier's 11,918-byte runtime, of that build.
    bytes32 internal constant VERIFIER_RUNTIME = 0x5fa3df472a4ef0f93e961f7171c66cd6d125d10c54b6ab915d5fff524642cb40;
    /// keccak256 of LeanSphincs160Profile's runtime, of this project's default build (foundry.toml).
    bytes32 internal constant ADAPTER_RUNTIME = 0x538cb7e4aa48f48cb373203ebcae69c795afd1abf04e216f642280bba532462e;

    string internal constant COMMIT = "27c690a43fef4df2077002ab50bbbd0fd5c79f49";
    string internal constant ADAPTER_FIXTURE = "test/fixtures/leansphincs-160-adapter.json";
    string internal constant UPSTREAM_FIXTURE = "test/fixtures/leansphincs-160-upstream.json";
    string internal constant REHEARSAL_FIXTURE = "test/fixtures/leansphincs-160-rehearsal.json";

    uint256 internal constant PK_BYTES = 40;
    uint256 internal constant SIG_BYTES = 6772;
    uint256 internal constant PROOF_BYTES = 6812;

    /// A signature of digest || 8 zero bytes by upstream's reference signer. pk is PK.seed || PK.root.
    struct Vector {
        string label;
        bytes pk;
        bytes32 digest;
        bytes sig;
    }

    /// The words of a call to the verifier.
    struct Call {
        string label;
        bytes32 seed;
        bytes32 root;
        bytes32 m0;
        bytes32 m1;
        bytes sig;
    }

    function verifierCreation() internal view returns (bytes memory) {
        require(vm.exists(VERIFIER_ARTIFACT), "run contracts/setup.sh: it builds vendor/lean-sphincs");
        return vm.getCode(VERIFIER_ARTIFACT);
    }

    function load(string memory path) internal view returns (string memory json) {
        json = vm.readFile(path);
        assertEq(vm.parseJsonString(json, ".commit"), COMMIT, "the fixture's upstream commit");
    }

    function at(string memory list, uint256 i) internal pure returns (string memory) {
        return string.concat(".", list, "[", vm.toString(i), "]");
    }

    function count(string memory json, string memory list) internal view returns (uint256 n) {
        while (vm.keyExistsJson(json, at(list, n))) ++n;
    }

    function adapterVectors() internal view returns (Vector[] memory vs) {
        string memory json = load(ADAPTER_FIXTURE);
        vs = new Vector[](count(json, "vectors"));
        assertEq(vs.length, 4);
        for (uint256 i; i < vs.length; ++i) {
            string memory item = at("vectors", i);
            vs[i].label = vm.parseJsonString(json, string.concat(item, ".label"));
            vs[i].pk = vm.parseJsonBytes(json, string.concat(item, ".pk"));
            vs[i].digest = vm.parseJsonBytes32(json, string.concat(item, ".digest"));
            vs[i].sig = vm.parseJsonBytes(json, string.concat(item, ".sig"));
            assertEq(vs[i].pk.length, PK_BYTES);
            assertEq(vs[i].sig.length, SIG_BYTES);
        }
    }

    function callOf(string memory json, string memory item) internal pure returns (Call memory c) {
        c.label = vm.parseJsonString(json, string.concat(item, ".label"));
        c.seed = vm.parseJsonBytes32(json, string.concat(item, ".P"));
        c.root = vm.parseJsonBytes32(json, string.concat(item, ".root"));
        c.m0 = vm.parseJsonBytes32(json, string.concat(item, ".m0"));
        c.m1 = vm.parseJsonBytes32(json, string.concat(item, ".m1"));
        c.sig = vm.parseJsonBytes(json, string.concat(item, ".sig"));
    }

    function upstreamVectors() internal view returns (Call[] memory cs) {
        string memory json = load(UPSTREAM_FIXTURE);
        cs = new Call[](count(json, "vectors"));
        assertEq(cs.length, 10);
        for (uint256 i; i < cs.length; ++i) {
            cs[i] = callOf(json, at("vectors", i));
        }
    }

    /// 20 bytes of `data` from `from`, at the start of a word.
    function half(bytes memory data, uint256 from) internal pure returns (bytes32 out) {
        require(data.length >= from + 20);
        assembly ("memory-safe") {
            out := and(mload(add(add(data, 32), from)), not(shr(160, not(0))))
        }
    }

    function slice(bytes memory data, uint256 from, uint256 size) internal pure returns (bytes memory out) {
        out = new bytes(size);
        for (uint256 i; i < size; ++i) {
            out[i] = data[from + i];
        }
    }

    function zeros(bytes memory data) internal pure returns (uint256 n) {
        for (uint256 i; i < data.length; ++i) {
            if (data[i] == 0) ++n;
        }
    }

    /// Calldata of `data` at 4 gas per zero byte and 16 per other byte, which it returns, and at EIP-7623's floor
    /// of 10 and 40. A transaction pays 21,000 and the larger of calldata plus execution and the floor.
    function logCalldata(string memory what, bytes memory data) internal pure returns (uint256 gas) {
        uint256 zero = zeros(data);
        uint256 other = data.length - zero;
        gas = 4 * zero + 16 * other;
        console.log(string.concat("  ", what, ": bytes, of them zero"), data.length, zero);
        console.log(
            string.concat("  ", what, ": calldata gas at 4/16, at the 10/40 floor"), gas, 10 * zero + 40 * other
        );
    }
}

contract LeanSphincs160Test is LeanSphincs160Fixture {
    ILeanSphincs160 internal verifier;
    IFlatVerifier internal adapter;
    ProfileCheckHarness internal harness;
    Profile internal profile;

    function setUp() public {
        verifier = ILeanSphincs160(deployCode(VERIFIER_ARTIFACT));
        adapter = new LeanSphincs160Profile();
        harness = new ProfileCheckHarness();
        profile = Profile(address(adapter), ADAPTER_RUNTIME, address(verifier), VERIFIER_RUNTIME, 0, false);
    }

    function check(bytes32 key, bytes32 digest, bytes memory proof) internal view returns (bool) {
        return harness.check(profile, key, digest, 0, 0, proof);
    }

    // --- the pins ---

    /// The profile a member admits names both runtimes by hash. A change to the adapter, to the vendored verifier or
    /// to either build's settings fails here.
    function test_pinnedRuntimes() public view {
        assertEq(address(adapter).codehash, ADAPTER_RUNTIME, "adapter runtime");
        assertEq(address(verifier).codehash, VERIFIER_RUNTIME, "verifier runtime");
        assertEq(address(verifier).code.length, 11918);
        assertEq(sha256(address(verifier).code), 0x5f6bd3a62b12f86d64c7fc9f57e8c015666352d575b620b610e84c185a4f7877);
        assertEq(ILeanSphincs160.verify.selector, bytes4(0xf2fd7e98), "the selector the adapter calls");
        assertTrue(Profiles.present(profile));
    }

    function test_otherCodeFails() public {
        Vector memory v = adapterVectors()[0];
        bytes memory proof = bytes.concat(v.pk, v.sig);
        assertTrue(check(keccak256(v.pk), v.digest, proof));
        Profile memory other = profile;
        other.runtime = bytes32(uint256(ADAPTER_RUNTIME) ^ 1);
        assertFalse(harness.check(other, keccak256(v.pk), v.digest, 0, 0, proof), "another adapter pin");
        other = profile;
        other.dependencyRuntime = bytes32(uint256(VERIFIER_RUNTIME) ^ 1);
        assertFalse(harness.check(other, keccak256(v.pk), v.digest, 0, 0, proof), "another verifier pin");
        vm.etch(address(verifier), hex"00");
        assertFalse(check(keccak256(v.pk), v.digest, proof), "other code at the verifier");
    }

    // --- valid signatures ---

    /// Upstream's ten valid vectors sign any 40 bytes. The pinned verifier accepts each. Through Profiles.check the
    /// message is the digest followed by eight zero bytes, so the adapter refuses each: no vector's tail is zero.
    function test_upstreamVectors() public view {
        Call[] memory cs = upstreamVectors();
        for (uint256 i; i < cs.length; ++i) {
            Call memory c = cs[i];
            assertEq(c.sig.length, SIG_BYTES);
            assertTrue(verifier.verify(c.seed, c.root, c.m0, c.m1, c.sig), c.label);
            assertNotEq(c.m1, 0);
            assertFalse(verifier.verify(c.seed, c.root, c.m0, 0, c.sig), "the same signature with a zero tail");
            bytes memory pk = bytes.concat(bytes20(c.seed), bytes20(c.root));
            assertFalse(check(keccak256(pk), c.m0, bytes.concat(pk, c.sig)), "a 40-byte message through the adapter");
        }
    }

    /// Signatures of digest || 8 zero bytes by upstream's reference signer pass Profiles.check.
    function test_adapterVectors() public view {
        Vector[] memory vs = adapterVectors();
        for (uint256 i; i < vs.length; ++i) {
            Vector memory v = vs[i];
            assertTrue(verifier.verify(half(v.pk, 0), half(v.pk, 20), v.digest, 0, v.sig), v.label);
            assertTrue(check(keccak256(v.pk), v.digest, bytes.concat(v.pk, v.sig)), v.label);
        }
        assertEq(vs[2].digest, 0);
        assertEq(vs[3].digest, bytes32(type(uint256).max));
    }

    /// The reference signer's signature of the same digest followed by a tail that is not zero.
    function test_nonZeroTail() public view {
        string memory json = load(ADAPTER_FIXTURE);
        Vector memory v = adapterVectors()[0];
        bytes32 m1 = vm.parseJsonBytes32(json, ".tail[0].m1");
        bytes memory sig = vm.parseJsonBytes(json, ".tail[0].sig");
        assertEq(vm.parseJsonBytes(json, ".tail[0].pk"), v.pk);
        assertEq(vm.parseJsonBytes32(json, ".tail[0].m0"), v.digest);
        assertEq(m1, bytes32(uint256(1) << 192));
        assertTrue(verifier.verify(half(v.pk, 0), half(v.pk, 20), v.digest, m1, sig));
        assertFalse(check(keccak256(v.pk), v.digest, bytes.concat(v.pk, sig)));
    }

    // --- altered keys, digests and signatures ---

    function test_rejectsAlteredKey() public view {
        Vector[] memory vs = adapterVectors();
        for (uint256 i; i < vs.length; ++i) {
            Vector memory v = vs[i];
            bytes memory proof = bytes.concat(v.pk, v.sig);
            bytes32 key = keccak256(v.pk);
            // the stored key material, every bit
            for (uint256 b; b < 256; ++b) {
                assertFalse(check(key ^ bytes32(uint256(1) << b), v.digest, proof), "other key material");
            }
            // another key: its material, its public key in the proof, and both
            bytes memory other = vs[i == 0 ? 1 : 0].pk;
            assertNotEq(keccak256(other), key);
            assertFalse(check(keccak256(other), v.digest, proof), "another key's material");
            assertFalse(check(key, v.digest, bytes.concat(other, v.sig)), "another public key in the proof");
            assertFalse(check(keccak256(other), v.digest, bytes.concat(other, v.sig)), "another key");
            // every byte of the public key in the proof: against the stored commitment, then with a commitment
            // to the altered key, which only the verifier can refuse
            for (uint256 j; j < PK_BYTES; ++j) {
                proof[j] ^= bytes1(uint8(1 << (j % 8)));
                assertFalse(check(key, v.digest, proof), "a public key that is not the committed one");
                assertFalse(check(keccak256(slice(proof, 0, PK_BYTES)), v.digest, proof), "an altered public key");
                proof[j] ^= bytes1(uint8(1 << (j % 8)));
            }
            // the halves in the other order, committed to
            bytes memory swapped = bytes.concat(slice(v.pk, 20, 20), slice(v.pk, 0, 20));
            assertFalse(check(keccak256(swapped), v.digest, bytes.concat(swapped, v.sig)), "root || seed");
            assertTrue(check(key, v.digest, proof));
        }
    }

    function test_rejectsAlteredDigest() public view {
        Vector[] memory vs = adapterVectors();
        for (uint256 i; i < vs.length; ++i) {
            Vector memory v = vs[i];
            bytes memory proof = bytes.concat(v.pk, v.sig);
            for (uint256 b; b < 256; ++b) {
                assertFalse(check(keccak256(v.pk), v.digest ^ bytes32(uint256(1) << b), proof), "another digest");
            }
            assertFalse(check(keccak256(v.pk), ~v.digest, proof), "another digest");
        }
    }

    /// One bit of `size` bytes of the signature from `from`, another byte and bit from part to part.
    function altered(Vector memory v, bytes memory proof, uint256 from, uint256 size) internal view returns (uint256) {
        uint256 index = PK_BYTES + from + (from / 20) % size;
        bytes1 bit = bytes1(uint8(1 << ((from / 20) % 8)));
        proof[index] ^= bit;
        assertFalse(check(keccak256(v.pk), v.digest, proof), "an altered part of the signature");
        proof[index] ^= bit;
        return 1;
    }

    /// Every part of the signature: the randomizer, each secret and path node of the 17 FORS trees, and for each
    /// of the three layers every byte of its counter, each of its 40 chain values and each node of its path.
    function test_rejectsEveryAlteredSignaturePart() public view {
        Vector[] memory vs = adapterVectors();
        uint256[3] memory heights = [uint256(5), 5, 20];
        for (uint256 i; i < vs.length; ++i) {
            Vector memory v = vs[i];
            bytes memory proof = bytes.concat(v.pk, v.sig);
            uint256 parts;
            uint256 from;
            for (; from < 20 + 17 * 11 * 20; from += 20) {
                parts += altered(v, proof, from, 20);
            }
            for (uint256 layer; layer < 3; ++layer) {
                for (uint256 j; j < 4; ++j) {
                    parts += altered(v, proof, from + j, 1);
                }
                from += 4;
                for (uint256 j; j < 40 + heights[layer]; ++j) {
                    parts += altered(v, proof, from, 20);
                    from += 20;
                }
            }
            assertEq(from, SIG_BYTES);
            assertEq(parts, 1 + 17 * 11 + 3 * (4 + 40) + 30);
            assertTrue(check(keccak256(v.pk), v.digest, proof));
        }
    }

    /// Any one byte of the proof changed: of the public key or of the signature.
    function testFuzz_oneProofByteChanged(uint256 which, uint256 index, uint8 delta) public view {
        vm.assume(delta != 0);
        Vector[] memory vs = adapterVectors();
        Vector memory v = vs[which % vs.length];
        bytes memory proof = bytes.concat(v.pk, v.sig);
        index = index % proof.length;
        proof[index] = bytes1(uint8(proof[index]) ^ delta);
        assertFalse(check(keccak256(v.pk), v.digest, proof));
    }

    /// A signature of one digest under another digest's proof, and under the other key.
    function test_rejectsSignatureOfAnotherVector() public view {
        Vector[] memory vs = adapterVectors();
        for (uint256 i; i < vs.length; ++i) {
            for (uint256 j; j < vs.length; ++j) {
                if (i == j) continue;
                assertFalse(check(keccak256(vs[i].pk), vs[i].digest, bytes.concat(vs[i].pk, vs[j].sig)));
            }
        }
    }

    // --- lengths and other parameter sets ---

    /// The valid proof cut, or extended with zero bytes.
    function resized(bytes memory proof, uint256 size) internal pure returns (bytes memory out) {
        out = new bytes(size);
        for (uint256 i; i < size && i < proof.length; ++i) {
            out[i] = proof[i];
        }
    }

    function test_rejectsWrongLengths() public view {
        Vector memory v = adapterVectors()[0];
        bytes memory proof = bytes.concat(v.pk, v.sig);
        bytes32 key = keccak256(v.pk);
        // 32,768 bytes is the most Profiles.check passes on
        uint256[11] memory sizes = [uint256(0), 39, 40, 41, 6772, 6811, 6813, 6844, 13624, 32768, 32769];
        for (uint256 i; i < sizes.length; ++i) {
            assertFalse(check(key, v.digest, resized(proof, sizes[i])), "another length");
        }
        // the signature without the public key, whatever the key material
        assertFalse(check(key, v.digest, v.sig));
        assertFalse(check(keccak256(slice(v.sig, 0, PK_BYTES)), v.digest, v.sig));
        // the proof twice
        assertFalse(check(key, v.digest, bytes.concat(proof, proof)));
        assertTrue(check(key, v.digest, resized(proof, PROOF_BYTES)));
    }

    function testFuzz_otherLengths(uint256 size) public view {
        size = size % 8192;
        vm.assume(size != PROOF_BYTES);
        Vector memory v = adapterVectors()[1];
        assertFalse(check(keccak256(v.pk), v.digest, resized(bytes.concat(v.pk, v.sig), size)));
    }

    /// A valid proof of the older 18-byte set, which EIP-8141 pinned on 14 December 2026: a 36-byte public key
    /// and a 5,646-byte signature of m0 and four more bytes.
    function test_rejectsEighteenByteSetProof() public view {
        Call memory c = callOf(load(UPSTREAM_FIXTURE), ".eighteen");
        assertEq(c.sig.length, 5646);
        bytes memory pk = bytes.concat(bytes18(c.seed), bytes18(c.root));
        bytes memory proof = bytes.concat(pk, c.sig);
        assertEq(proof.length, 5682);
        assertFalse(check(keccak256(pk), c.m0, proof), "committed to its 36-byte key");
        assertFalse(check(keccak256(slice(proof, 0, PK_BYTES)), c.m0, proof), "committed to its first 40 bytes");
        // in this set's layout: each half with two zero bytes after it, then the signature, alone and extended
        // with zero bytes to this set's length
        bytes memory wide = bytes.concat(bytes20(c.seed), bytes20(c.root));
        assertFalse(check(keccak256(wide), c.m0, bytes.concat(wide, c.sig)));
        bytes memory padded = resized(bytes.concat(wide, c.sig), PROOF_BYTES);
        assertFalse(check(keccak256(wide), c.m0, padded));
        assertFalse(verifier.verify(c.seed, c.root, c.m0, c.m1, c.sig));
        assertFalse(verifier.verify(c.seed, c.root, c.m0, c.m1, slice(padded, PK_BYTES, SIG_BYTES)));
    }

    // --- padding ---

    /// The verifier refuses a key half or a message tail with a byte set after its 20 or 8 bytes.
    function test_verifierRefusesNonZeroPadding() public view {
        Vector memory v = adapterVectors()[0];
        bytes32 seed = half(v.pk, 0);
        bytes32 root = half(v.pk, 20);
        assertTrue(verifier.verify(seed, root, v.digest, 0, v.sig));
        for (uint256 i = 20; i < 32; ++i) {
            bytes32 low = bytes32(uint256(0x5a) << (8 * (31 - i)));
            assertFalse(verifier.verify(seed | low, root, v.digest, 0, v.sig), "a low byte of the seed");
            assertFalse(verifier.verify(seed, root | low, v.digest, 0, v.sig), "a low byte of the root");
        }
        for (uint256 i; i < 32; ++i) {
            bytes32 tail = bytes32(uint256(0x5a) << (8 * (31 - i)));
            assertFalse(verifier.verify(seed, root, v.digest, tail, v.sig), "a byte of the message tail");
        }
    }

    /// The adapter makes the padding itself. Its call to the verifier is the canonical encoding of
    /// verify(seed, root, digest, 0, signature): each key half alone in its word, a zero tail, and zero bytes
    /// after the signature, whatever surrounds the proof in the adapter's own calldata.
    function testFuzz_forwardsExactCall(bytes32 a, bytes8 b, bytes32 digest, bytes32 first, bytes32 last) public {
        bytes memory pk = abi.encodePacked(a, b);
        bytes memory sig = new bytes(SIG_BYTES);
        assembly ("memory-safe") {
            mstore(add(sig, 32), first)
            mstore(add(sig, 6772), last)
        }
        bytes memory proof = bytes.concat(pk, sig);
        bytes memory expected =
            abi.encodeCall(ILeanSphincs160.verify, (half(pk, 0), half(pk, 20), digest, bytes32(0), sig));
        assertEq(expected.length, 6980);
        address probe = address(new ExactCallProbe(expected, 32, 1, false));
        bytes32 key = keccak256(pk);
        assertTrue(adapter.verify(probe, 0, key, digest, 0, 0, proof));

        // A gap before the dynamic argument and bytes that are not zero after it stay outside the call.
        bytes memory data = bytes.concat(
            IFlatVerifier.verify.selector,
            abi.encode(probe, 0, key, digest, 0, 0, 256, type(uint256).max, proof.length),
            proof,
            bytes32(type(uint256).max)
        );
        (bool ok, bytes memory result) = address(adapter).staticcall(data);
        assertTrue(ok);
        assertEq(result, abi.encode(true));
    }

    /// The same two encodings with a real signature and the real verifier.
    function test_bytesAroundTheProofAreNotRead() public view {
        Vector memory v = adapterVectors()[0];
        bytes memory proof = bytes.concat(v.pk, v.sig);
        bytes memory data = bytes.concat(
            IFlatVerifier.verify.selector,
            abi.encode(address(verifier), 0, keccak256(v.pk), v.digest, 0, 0, 256, type(uint256).max, proof.length),
            proof,
            bytes32(type(uint256).max)
        );
        (bool ok, bytes memory result) = address(adapter).staticcall(data);
        assertTrue(ok);
        assertEq(result, abi.encode(true));
    }

    // --- the adapter's own checks ---

    function answer(bytes memory proof, uint256 size, uint256 word, bool fail) private returns (bool) {
        bytes memory expected = abi.encodeCall(
            ILeanSphincs160.verify, (bytes32(0), bytes32(0), bytes32(0), bytes32(0), new bytes(SIG_BYTES))
        );
        ExactCallProbe probe = new ExactCallProbe(expected, size, word, fail);
        return adapter.verify(address(probe), 0, keccak256(new bytes(PK_BYTES)), 0, 0, 0, proof);
    }

    /// Only a successful call that returns exactly the word 1 counts.
    function test_onlyExactSuccessWord() public {
        bytes memory proof = new bytes(PROOF_BYTES);
        assertTrue(answer(proof, 32, 1, false));
        assertFalse(answer(proof, 32, 1, true));
        assertFalse(answer(proof, 32, 0, false));
        assertFalse(answer(proof, 32, 2, false));
        uint256[4] memory sizes = [uint256(0), 31, 33, 65536];
        for (uint256 i; i < sizes.length; ++i) {
            assertFalse(answer(proof, sizes[i], 1, false));
        }
    }

    /// As LeanSphincsProfile: no parameters, no index, no height, one length. And the commitment to the key.
    function test_rejectsWrongShape() public {
        address always = makeAddr("always returns one");
        vm.mockCall(always, bytes(""), abi.encode(true));
        bytes memory proof = new bytes(PROOF_BYTES);
        bytes32 key = keccak256(new bytes(PK_BYTES));
        assertTrue(adapter.verify(always, 0, key, 0, 0, 0, proof));
        assertFalse(adapter.verify(always, "params", key, 0, 0, 0, proof));
        assertFalse(adapter.verify(always, 0, key, 0, 1, 0, proof));
        assertFalse(adapter.verify(always, 0, key, 0, 0, 1, proof));
        assertFalse(adapter.verify(always, 0, key, 0, 0, 0, new bytes(PROOF_BYTES - 1)));
        assertFalse(adapter.verify(always, 0, key, 0, 0, 0, new bytes(PROOF_BYTES + 1)));
        assertFalse(adapter.verify(always, 0, key ^ bytes32(uint256(1)), 0, 0, 0, proof));
        assertFalse(adapter.verify(always, 0, 0, 0, 0, 0, proof));
        assertFalse(adapter.verify(makeAddr("no code"), 0, key, 0, 0, 0, proof));
    }

    /// The same through Profiles.check with a valid signature.
    function test_rejectsParametersIndexAndHeight() public view {
        Vector memory v = adapterVectors()[0];
        bytes memory proof = bytes.concat(v.pk, v.sig);
        bytes32 key = keccak256(v.pk);
        assertTrue(harness.check(profile, key, v.digest, 0, 0, proof));
        assertFalse(harness.check(profile, key, v.digest, 1, 0, proof));
        assertFalse(harness.check(profile, key, v.digest, 0, 1, proof));
        Profile memory other = profile;
        other.parameters = bytes32(uint256(1));
        assertFalse(harness.check(other, key, v.digest, 0, 0, proof));
    }

    // --- gas ---

    /// Verification gas through Profiles.check, measured inside a contract frame so that it has no part of the
    /// transaction's calldata cost, and the calldata cost of the proof bytes alone.
    function measured(Vector memory v) private view returns (uint256 cold, uint256 warm, uint256 alone) {
        bytes memory proof = bytes.concat(v.pk, v.sig);
        bool first;
        bool second;
        (first, cold, second, warm) = harness.measure(profile, keccak256(v.pk), v.digest, proof);
        assertTrue(first && second);
        (first, alone) = harness.verifierWarm(
            address(verifier),
            abi.encodeCall(ILeanSphincs160.verify, (half(v.pk, 0), half(v.pk, 20), v.digest, bytes32(0), v.sig))
        );
        assertTrue(first);
        console.log(v.label);
        console.log("  Profiles.check gas: adapter and verifier cold, then warm", cold, warm);
        console.log("  the verifier alone, warm", alone);
        logCalldata("proof", proof);
    }

    function test_gas() public view {
        Vector[] memory vs = adapterVectors();
        uint256[3] memory largest;
        for (uint256 i; i < vs.length; ++i) {
            (uint256 cold, uint256 warm, uint256 alone) = measured(vs[i]);
            if (cold > largest[0]) largest[0] = cold;
            if (warm > largest[1]) largest[1] = warm;
            if (alone > largest[2]) largest[2] = alone;
        }
        console.log("Profiles.check gas, largest: cold, warm", largest[0], largest[1]);
        console.log("adapter runtime bytes", address(adapter).code.length);
        console.log("verifier runtime bytes", address(verifier).code.length);
        // upstream's ceiling for a warm call with any input (evm/gas.json at the pinned commit)
        assertLe(largest[2], 91_330);
    }
}

/// Forge's disposable state only: the candidate's shared code and a member at the addresses flat-owner.json
/// pins, then the experimental profile admitted by that member. Public fixture keys and locally built Safe
/// releases. The new device's two signatures come from upstream's reference signer (REHEARSAL_FIXTURE).
abstract contract LeanSphincs160RehearsalTest is FlatMigrationFixture, LeanSphincs160Fixture {
    using SafeHarness for ISafe;
    using Profiles for Profile;

    /// Test addresses only: these salts are no deployment plan.
    bytes32 private constant ADAPTER_TEST_SALT = keccak256("test only: LeanSphincs160Profile");
    bytes32 private constant VERIFIER_TEST_SALT = keccak256("test only: leanSPHINCS:160-v1 reference verifier");

    bool private stale;

    /// The fixture's signature of `digest`. If the fixture has another digest under this label, prints the
    /// argument that makes script/leansphincs160-vectors.py sign this one.
    function signature(string memory json, string memory what, bytes32 digest) private returns (bytes memory sig) {
        string memory label = string.concat(what, "-", version());
        for (uint256 i; vm.keyExistsJson(json, at("signatures", i)); ++i) {
            string memory item = at("signatures", i);
            if (keccak256(bytes(vm.parseJsonString(json, string.concat(item, ".label")))) != keccak256(bytes(label))) {
                continue;
            }
            if (vm.parseJsonBytes32(json, string.concat(item, ".digest")) == digest) {
                return vm.parseJsonBytes(json, string.concat(item, ".sig"));
            }
        }
        stale = true;
        console.log(string.concat("sign: ", label, "=", vm.toString(digest)));
        return new bytes(SIG_BYTES);
    }

    /// The candidate as flat-owner.json pins it: shared code, a member with a leanSphincs-f manager, and a Safe
    /// whose only owner is that member.
    function candidate(StatelessKey memory manager) private {
        vm.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
        string memory manifest = vm.readFile("flat-owner.json");
        address implementation = Deployment.deployShared();
        assertEq(implementation, vm.parseJsonAddress(manifest, ".contracts.FlatSafeOwner.address"));
        assertEq(implementation.codehash, vm.parseJsonBytes32(manifest, ".contracts.FlatSafeOwner.runtimeKeccak256"));
        reusable = Deployment.initialProfile();
        owner = Deployment.deploy(StatelessSigner.publicKey(manager));
        assertEq(address(owner).codehash, vm.parseJsonBytes32(manifest, ".member.runtimeKeccak256"));
        address[] memory members = new address[](1);
        members[0] = address(owner);
        safe = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 1, 1);
        vm.deal(address(safe), 1 ether);
    }

    /// 1. The manager admits the experimental profile. Both runtimes are the pinned ones.
    function admit(StatelessKey memory manager) private returns (Profile memory p) {
        p = Profile(
            Create2._deploy(ADAPTER_TEST_SALT, type(LeanSphincs160Profile).creationCode),
            ADAPTER_RUNTIME,
            Create2._deploy(VERIFIER_TEST_SALT, verifierCreation()),
            VERIFIER_RUNTIME,
            0,
            false
        );
        assertTrue(p.present());
        assertFalse(owner.active(p.id()));
        owner.configure(0, p, true, StatelessSignerF.sign(manager, owner.configureDigest(0, p.id(), true)), 0);
        console.log("configure as one transaction: gas", vm.lastCallGas().gasTotalUsed);
        assertTrue(owner.active(p.id()));
        assertTrue(owner.active(reusable.id()));
    }

    /// 2. A fresh credential for this Safe's transactions, installed with its own proof of possession.
    function install(StatelessKey memory manager, Profile memory p, string memory json, bytes memory pk)
        private
        returns (bytes memory possession)
    {
        FlatOwner.Key memory next = FlatOwner.Key(p.id(), keccak256(pk), address(safe), 0, 0, owner.TX());
        bytes memory grant = StatelessSignerF.sign(manager, owner.editDigest(0, DEVICE, next, false));
        possession = bytes.concat(pk, signature(json, "possession", owner.editDigest(0, DEVICE, next, true)));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, DEVICE, next, grant, "", 0);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, DEVICE, next, grant, grant, 0);
        // Only to reach the next digest when the fixture is stale: the test fails before it pays.
        if (stale) vm.mockCall(p.adapter, bytes(""), abi.encode(true));
        owner.edit(0, DEVICE, next, grant, possession, 0);
        console.log("edit as one transaction: gas", vm.lastCallGas().gasTotalUsed);
        assertEq(owner.rowAt(DEVICE).key.material, keccak256(pk));
        assertEq(owner.rowAt(DEVICE).key.profile, p.id());
    }

    /// 3. That credential alone approves a payment from the Safe. Verification gas and calldata cost, apart.
    function pay(Profile memory p, string memory json, bytes memory pk, bytes memory possession) private {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        bytes32 digest = owner.approvalDigest(FlatOwner.Vote(DEVICE, address(safe), safe.hash(t), false, t.nonce, 0));
        bytes memory proof = bytes.concat(pk, signature(json, "approval", digest));
        if (stale) {
            console.log("stale fixture: pass what follows each 'sign:' to script/leansphincs160-vectors.py rehearsal");
            fail();
            return;
        }
        // The proof of possession is no approval.
        bytes memory signatures = pack(envelope(t, possession));
        vm.expectRevert();
        safe.exec(t, signatures);
        signatures = pack(envelope(t, proof));
        assertTrue(safe.exec(t, signatures));
        uint256 payment = vm.lastCallGas().gasTotalUsed;
        assertEq(RECIPIENT.balance, 1);
        assertEq(safe.nonce(), 1);
        vm.expectRevert();
        safe.exec(t, signatures);

        console.log(string.concat("Safe ", version(), " payment"));
        logCalldata("proof", proof);
        uint256 data = logCalldata("execTransaction", SafeHarness.execCalldata(t, signatures));
        // Forge runs the call as a transaction of its own and reports 21,000, calldata and execution together.
        console.log("  execTransaction as one transaction: gas, of it execution", payment, payment - 21_000 - data);
        (bool first, uint256 cold, bool second, uint256 warm) =
            new ProfileCheckHarness().measure(p, keccak256(pk), digest, proof);
        assertTrue(first && second);
        console.log("  Profiles.check gas for the approval: adapter and verifier cold, then warm", cold, warm);
    }

    function test_admitInstallPay() public {
        StatelessKey memory manager = key("leanSPHINCS:160 rehearsal manager");
        candidate(manager);
        address member = address(owner);
        Profile memory p = admit(manager);
        string memory json = load(REHEARSAL_FIXTURE);
        bytes memory pk = vm.parseJsonBytes(json, ".pk");
        assertEq(pk.length, PK_BYTES);
        pay(p, json, pk, install(manager, p, json, pk));
        // The member, the Safe's owner and its threshold are what they were.
        assertEq(address(owner), member);
        assertEq(safe.getOwners().length, 1);
        assertEq(safe.getOwners()[0], member);
        assertEq(safe.getThreshold(), 1);
    }

    function envelope(SafeTx memory t, bytes memory proof) private pure returns (bytes memory) {
        return bytes.concat(abi.encode(DEVICE, uint8(0)), SafeHarness.words(t), abi.encode(proof.length), proof);
    }
}

contract LeanSphincs160Rehearsal141Test is LeanSphincs160RehearsalTest {
    function version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract LeanSphincs160Rehearsal150Test is LeanSphincs160RehearsalTest {
    function version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
