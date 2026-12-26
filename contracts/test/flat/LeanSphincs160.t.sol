// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test, console} from "forge-std/Test.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {FlatMigrationFixture} from "./FlatSafe.t.sol";
import {SafeHarness, SafeTx} from "../utils/SafeHarness.sol";
import {StatelessSignerF, StatelessKey, StatelessSigner} from "../utils/StatelessSignerF.sol";
import {Create2Deployment as Create2} from "../../script/Create2Deployment.sol";
import {FlatOwnerDeployment} from "../../script/DeployFlatOwner.s.sol";
import {LeanSphincs160Deployment as Deployment} from "../../script/DeployLeanSphincs160.s.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {IFlatVerifier, Profile, Profiles} from "../../src/flat/Profiles.sol";
import {LeanSphincs160Profile} from "../../src/flat/LeanSphincs160Profile.sol";
import {ILeanSphincs} from "../../vendor/lean-sphincs/evm/src/ILeanSphincs.sol";
import {LeanSphincs} from "../../vendor/lean-sphincs/evm/src/LeanSphincs.sol";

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

    /// The verifier alone, called a second time in one transaction, as upstream's own test measures it.
    function verifierWarm(address verifier, bytes memory data) external view returns (bool ok, uint256 warm) {
        bool first;
        assembly ("memory-safe") {
            first := staticcall(gas(), verifier, add(data, 32), mload(data), 0, 32)
        }
        warm = gasleft();
        assembly ("memory-safe") {
            let success := staticcall(gas(), verifier, add(data, 32), mload(data), 0, 32)
            ok := and(success, eq(mload(0), 1))
        }
        warm -= gasleft();
        ok = ok && first;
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

/// Answers every call with the word 1.
contract AlwaysOne {
    fallback() external {
        assembly {
            mstore(0, 1)
            return(0, 32)
        }
    }
}

/// The pins and the fixtures. Upstream is under audit and may change: the verifier and the adapter are tested
/// here, not proved.
abstract contract LeanSphincs160Fixture is Test {
    /// keccak256 of the verifier's 10,362-byte runtime, which upstream pins as LeanSphincs.RUNTIME_CODEHASH.
    bytes32 internal constant VERIFIER_RUNTIME = 0x7f4f01064748f915da5d2761162d0899c90e50e4071630be24cde7e2200375ba;
    /// keccak256 of LeanSphincs160Profile's runtime, of this project's default build (foundry.toml).
    bytes32 internal constant ADAPTER_RUNTIME = 0x5f38a21cf53f059716b1062ae3fbc018ee860399deeb6a78e76ca0fc7aa059fe;
    /// Where upstream's creation bytecode lands through the deterministic deployment proxy with the zero salt.
    address internal constant VERIFIER = 0x65af858d458f0ddD3191473930570205fA8c065F;

    string internal constant COMMIT = "395169fc92c7c378aa7f39ef9c06af38a2ace67c";
    string internal constant ADAPTER_FIXTURE = "test/fixtures/leansphincs-160-adapter.json";
    string internal constant UPSTREAM_FIXTURE = "test/fixtures/leansphincs-160-upstream.json";
    string internal constant REHEARSAL_FIXTURE = "test/fixtures/leansphincs-160-rehearsal.json";

    uint256 internal constant PK_BYTES = 40;
    uint256 internal constant SIG_BYTES = 6772;
    uint256 internal constant PROOF_BYTES = 6812;
    uint256 internal constant CALL_BYTES = 7108;

    /// A signature of digest || 8 zero bytes by upstream's reference signer. pk is PK.seed || PK.root.
    struct Vector {
        string label;
        bytes pk;
        bytes32 digest;
        bytes sig;
    }

    /// The arguments of a call to the verifier.
    struct Call {
        string label;
        bytes pk;
        bytes message;
        bytes sig;
    }

    /// Both contracts at the addresses flat-leansphincs-160.json lists: the verifier from upstream's creation
    /// bytecode, unchanged, through the deterministic deployment proxy.
    function deployProfile() internal returns (Profile memory p) {
        vm.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
        p = Deployment.deploy();
        assertEq(p.dependency, VERIFIER);
        assertEq(p.dependencyRuntime, VERIFIER_RUNTIME);
        assertEq(p.runtime, ADAPTER_RUNTIME);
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
        c.pk = vm.parseJsonBytes(json, string.concat(item, ".pk"));
        c.message = vm.parseJsonBytes(json, string.concat(item, ".message"));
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

    /// The message the adapter gives the verifier: the digest followed by eight zero bytes.
    function messageOf(bytes32 digest) internal pure returns (bytes memory) {
        return abi.encodePacked(digest, bytes8(0));
    }

    function slice(bytes memory data, uint256 from, uint256 size) internal pure returns (bytes memory out) {
        require(data.length >= from + size);
        out = new bytes(size);
        assembly ("memory-safe") {
            mcopy(add(out, 32), add(add(data, 32), from), size)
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
    ILeanSphincs internal verifier;
    IFlatVerifier internal adapter;
    ProfileCheckHarness internal harness;
    Profile internal profile;

    function setUp() public {
        profile = deployProfile();
        verifier = ILeanSphincs(profile.dependency);
        adapter = IFlatVerifier(profile.adapter);
        harness = new ProfileCheckHarness();
    }

    function check(bytes32 key, bytes32 digest, bytes memory proof) internal view returns (bool) {
        return harness.check(profile, key, digest, 0, 0, proof);
    }

    /// The verifier's answer to a call of any form: whether it returned, and the word 1.
    function ask(bytes memory data) internal view returns (bool returned, bool accepted) {
        bytes memory result;
        (returned, result) = address(verifier).staticcall(data);
        accepted = returned && result.length == 32 && abi.decode(result, (uint256)) == 1;
        if (returned) assertEq(result.length, 32);
    }

    // --- the pins ---

    /// The profile a member admits names both runtimes by hash. A change to the adapter, to its build settings or
    /// to upstream's bytes fails here.
    function test_pinnedRuntimes() public view {
        assertEq(address(adapter).codehash, ADAPTER_RUNTIME, "adapter runtime");
        assertEq(address(adapter).code, type(LeanSphincs160Profile).runtimeCode);
        assertEq(address(verifier), VERIFIER, "the address both projects name");
        assertEq(address(verifier).codehash, VERIFIER_RUNTIME, "verifier runtime");
        assertEq(LeanSphincs.RUNTIME_CODEHASH, VERIFIER_RUNTIME, "upstream's own pin");
        assertTrue(LeanSphincs.isValidVerifier(address(verifier)));
        assertEq(address(verifier).code, Deployment.vendored(Deployment.VERIFIER_BYTECODE), "upstream's runtime file");
        assertEq(address(verifier).code.length, 10362);
        assertEq(sha256(address(verifier).code), 0xb0374e36ee67b26f2218820bfb1d56850c734e7029ef70c3966b9c8db1c27f3e);
        assertEq(ILeanSphincs.verify.selector, bytes4(0xde8f50a1), "the selector the adapter calls");
        assertEq(LeanSphincs.PUBLIC_KEY_BYTES, PK_BYTES);
        assertEq(LeanSphincs.MESSAGE_BYTES, 40);
        assertEq(LeanSphincs.SIGNATURE_BYTES, SIG_BYTES);
        assertTrue(Profiles.present(profile));
        assertEq(profile.parameters, bytes32(0));
        assertFalse(profile.oneTime);
    }

    /// Another pin, or other code at either address: a dependency that answers 1 to everything included.
    function test_otherCodeFails() public {
        Vector memory v = adapterVectors()[0];
        bytes memory proof = bytes.concat(v.pk, v.sig);
        bytes32 key = keccak256(v.pk);
        assertTrue(check(key, v.digest, proof));
        Profile memory other = profile;
        other.runtime = bytes32(uint256(ADAPTER_RUNTIME) ^ 1);
        assertFalse(harness.check(other, key, v.digest, 0, 0, proof), "another adapter pin");
        other = profile;
        other.dependencyRuntime = bytes32(uint256(VERIFIER_RUNTIME) ^ 1);
        assertFalse(harness.check(other, key, v.digest, 0, 0, proof), "another verifier pin");

        bytes memory always = address(new AlwaysOne()).code;
        bytes memory runtime = address(verifier).code;
        vm.etch(address(verifier), always);
        assertTrue(adapter.verify(address(verifier), 0, key, v.digest, 0, 0, proof), "the adapter alone trusts it");
        assertFalse(check(key, v.digest, proof), "a dependency with other code");
        vm.etch(address(verifier), hex"00");
        assertFalse(check(key, v.digest, proof), "a dependency with other code");
        vm.etch(address(verifier), "");
        assertFalse(check(key, v.digest, proof), "no dependency");
        // The runtime with one byte more, and an EIP-7702 delegation to the real verifier.
        vm.etch(address(verifier), bytes.concat(runtime, hex"00"));
        assertFalse(check(key, v.digest, proof), "the runtime with one byte more");
        address real = address(new AlwaysOne());
        vm.etch(real, runtime);
        vm.etch(address(verifier), abi.encodePacked(hex"ef0100", real));
        assertFalse(check(key, v.digest, proof), "a delegation to the runtime");
        vm.etch(address(verifier), runtime);
        assertTrue(check(key, v.digest, proof));

        bytes memory code = address(adapter).code;
        vm.etch(address(adapter), always);
        assertFalse(check(key, v.digest, proof), "an adapter with other code");
        vm.etch(address(adapter), code);
        assertTrue(check(key, v.digest, proof));
    }

    // --- what the two runtimes can do ---

    /// One pass over the first `size` bytes of code, as the EVM itself marks jump destinations: execution only
    /// reaches the bytes this pass reads as instructions. Returns the set of their opcodes, one bit for each.
    function opcodes(bytes memory code, uint256 size) internal pure returns (uint256 found) {
        for (uint256 i; i < size; ++i) {
            uint8 op = uint8(code[i]);
            found |= uint256(1) << op;
            if (op >= 0x60 && op <= 0x7f) i += op - 0x5f;
        }
    }

    function bits(uint8 from, uint8 to) internal pure returns (uint256 set) {
        for (uint256 op = from; op <= to; ++op) {
            set |= uint256(1) << op;
        }
    }

    /// Arithmetic, comparison and bit operations, KECCAK256, memory, jumps, PUSH0 to SWAP16, RETURN and REVERT:
    /// all of them instructions of the Prague EVM.
    function pureOpcodes() internal pure returns (uint256) {
        return bits(0x01, 0x0b) | bits(0x10, 0x1d) | bits(0x20, 0x20) | bits(0x50, 0x53) | bits(0x56, 0x58)
            | bits(0x5b, 0x5b) | bits(0x5f, 0x9f) | bits(0xf3, 0xf3) | bits(0xfd, 0xfd);
    }

    /// The verifier's runtime does not begin with 0xef. It has no instruction that reads or writes storage or
    /// transient storage, reads the block, an account or the caller, calls, creates, logs or self-destructs. Of
    /// the call's environment it reads the value, to refuse one, and the calldata.
    function test_verifierOpcodes() public view {
        bytes memory code = address(verifier).code;
        assertEq(uint8(code[0]), 0x34, "CALLVALUE");
        uint256 found = opcodes(code, code.length);
        // CALLVALUE, CALLDATALOAD, CALLDATASIZE, CALLDATACOPY
        uint256 allowed = pureOpcodes() | bits(0x34, 0x37);
        assertEq(found & ~allowed, 0, "an instruction outside the set");
        assertEq(found & bits(0x54, 0x55), 0, "SLOAD, SSTORE");
        assertEq(found & bits(0x5c, 0x5d), 0, "TLOAD, TSTORE");
        assertEq(found & (bits(0x30, 0x33) | bits(0x38, 0x4a)), 0, "account, code, return data, block");
        assertEq(found & (bits(0xa0, 0xa4) | bits(0xf0, 0xf2) | bits(0xf4, 0xff) & ~bits(0xfd, 0xfd)), 0, "calls");
    }

    /// The adapter's runtime before the compiler's 12-byte version record. One STATICCALL, to the verifier it is
    /// given. No instruction reads or writes storage, reads the block, an account or the caller, makes another
    /// kind of call, creates, logs or self-destructs.
    function test_adapterOpcodes() public view {
        bytes memory code = address(adapter).code;
        assertEq(code.length, 565);
        assertEq(slice(code, code.length - 12, 12), hex"a164736f6c634300081c000a", "the version record");
        uint256 found = opcodes(code, code.length - 12);
        // STOP, CALLVALUE and the calldata, RETURNDATASIZE, GAS, STATICCALL, INVALID
        uint256 allowed = pureOpcodes() | bits(0x00, 0x00) | bits(0x34, 0x37) | bits(0x3d, 0x3d) | bits(0x5a, 0x5a)
            | bits(0xfa, 0xfa) | bits(0xfe, 0xfe);
        assertEq(found & ~allowed, 0, "an instruction outside the set");
        assertEq(found & (bits(0x54, 0x55) | bits(0x5c, 0x5d)), 0, "storage");
        uint256 calls;
        for (uint256 i; i < code.length - 12; ++i) {
            uint8 op = uint8(code[i]);
            if (op == 0xfa) ++calls;
            if (op >= 0x60 && op <= 0x7f) i += op - 0x5f;
        }
        assertEq(calls, 1, "one STATICCALL");
    }

    /// The verifier refuses a call with value, another selector and no calldata, each with a revert.
    function test_verifierRefusesOtherCalls() public {
        Vector memory v = adapterVectors()[0];
        bytes memory data = abi.encodeCall(ILeanSphincs.verify, (v.pk, messageOf(v.digest), v.sig));
        vm.deal(address(this), 1);
        (bool ok, bytes memory result) = address(verifier).call{value: 1}(data);
        assertFalse(ok, "a call with value");
        (ok, result) = address(verifier).call(data);
        assertTrue(ok);
        assertEq(result, abi.encode(true));
        data[3] ^= 0x01;
        (ok,) = address(verifier).call(data);
        assertFalse(ok, "another selector");
        (ok,) = address(verifier).call("");
        assertFalse(ok, "no calldata");
        assertEq(address(verifier).balance, 0);
    }

    /// A call to the adapter that is not a well-formed encoding of `verify` reverts in the compiler's decoder.
    /// Profiles.check always sends a well-formed call, and reads a revert as false.
    function test_adapterRefusesMalformedCalls() public {
        Vector memory v = adapterVectors()[0];
        bytes memory proof = bytes.concat(v.pk, v.sig);
        bytes memory data =
            abi.encodeCall(IFlatVerifier.verify, (address(verifier), 0, keccak256(v.pk), v.digest, 0, 0, proof));
        (bool ok, bytes memory result) = address(adapter).staticcall(data);
        assertTrue(ok);
        assertEq(result, abi.encode(true));
        // an index wider than 64 bits, a height wider than 8 bits, an address wider than 160 bits
        uint256[3] memory dirty = [uint256(4 + 4 * 32 + 23), 4 + 5 * 32 + 30, 4 + 11];
        for (uint256 i; i < dirty.length; ++i) {
            data[dirty[i]] = 0x01;
            (ok,) = address(adapter).staticcall(data);
            assertFalse(ok, "a value wider than its type");
            data[dirty[i]] = 0x00;
        }
        (ok,) = address(adapter).staticcall(slice(data, 0, data.length - 32));
        assertFalse(ok, "a proof cut short");
        (ok,) = address(adapter).staticcall(slice(data, 0, 4));
        assertFalse(ok, "no arguments");
        vm.deal(address(this), 1);
        (ok,) = address(adapter).call{value: 1}(data);
        assertFalse(ok, "a call with value");
    }

    // --- valid signatures ---

    /// Upstream's ten valid vectors sign any 40 bytes. The deployed verifier accepts each. Through Profiles.check
    /// the message is the digest followed by eight zero bytes, so the adapter refuses each: no vector's last eight
    /// bytes are zero.
    function test_upstreamVectors() public view {
        Call[] memory cs = upstreamVectors();
        for (uint256 i; i < cs.length; ++i) {
            Call memory c = cs[i];
            assertEq(c.pk.length, PK_BYTES);
            assertEq(c.message.length, 40);
            assertEq(c.sig.length, SIG_BYTES);
            bytes memory data = abi.encodeCall(ILeanSphincs.verify, (c.pk, c.message, c.sig));
            assertEq(data.length, CALL_BYTES);
            assertTrue(verifier.verify(c.pk, c.message, c.sig), c.label);
            bytes32 digest = bytes32(c.message);
            assertNotEq(bytes8(slice(c.message, 32, 8)), bytes8(0));
            assertFalse(verifier.verify(c.pk, messageOf(digest), c.sig), "the same signature with a zero tail");
            assertFalse(
                check(keccak256(c.pk), digest, bytes.concat(c.pk, c.sig)), "a 40-byte message through the adapter"
            );
        }
    }

    /// Signatures of digest || 8 zero bytes by upstream's reference signer pass Profiles.check.
    function test_adapterVectors() public view {
        Vector[] memory vs = adapterVectors();
        for (uint256 i; i < vs.length; ++i) {
            Vector memory v = vs[i];
            assertTrue(verifier.verify(v.pk, messageOf(v.digest), v.sig), v.label);
            assertTrue(check(keccak256(v.pk), v.digest, bytes.concat(v.pk, v.sig)), v.label);
        }
        assertEq(vs[2].digest, 0);
        assertEq(vs[3].digest, bytes32(type(uint256).max));
    }

    /// The reference signer's signature of the same digest followed by a tail that is not zero.
    function test_nonZeroTail() public view {
        string memory json = load(ADAPTER_FIXTURE);
        Vector memory v = adapterVectors()[0];
        bytes memory message = vm.parseJsonBytes(json, ".tail[0].message");
        bytes memory sig = vm.parseJsonBytes(json, ".tail[0].sig");
        assertEq(vm.parseJsonBytes(json, ".tail[0].pk"), v.pk);
        assertEq(message, abi.encodePacked(v.digest, bytes8(uint64(1))));
        assertTrue(verifier.verify(v.pk, message, sig));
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

    /// One bit of every byte of the signature, for one vector.
    function test_rejectsEveryAlteredSignatureByte() public view {
        Vector memory v = adapterVectors()[1];
        bytes memory proof = bytes.concat(v.pk, v.sig);
        bytes32 key = keccak256(v.pk);
        for (uint256 i = PK_BYTES; i < PROOF_BYTES; ++i) {
            bytes1 bit = bytes1(uint8(1 << (i % 8)));
            proof[i] ^= bit;
            assertFalse(check(key, v.digest, proof), "an altered signature byte");
            proof[i] ^= bit;
        }
        assertTrue(check(key, v.digest, proof));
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
        uint256 kept = size < proof.length ? size : proof.length;
        assembly ("memory-safe") {
            mcopy(add(out, 32), add(proof, 32), kept)
        }
    }

    /// Every length from 0 to 8,192 but the one, then some longer ones. 32,768 bytes is the most that
    /// Profiles.check passes on.
    function test_rejectsEveryOtherLength() public view {
        Vector memory v = adapterVectors()[0];
        bytes32 key = keccak256(v.pk);
        bytes memory proof = resized(bytes.concat(v.pk, v.sig), 8192);
        for (uint256 size; size <= 8192; ++size) {
            assembly ("memory-safe") {
                mstore(proof, size)
            }
            assertEq(check(key, v.digest, proof), size == PROOF_BYTES);
        }
        proof = bytes.concat(v.pk, v.sig);
        uint256[6] memory sizes = [uint256(13624), 16384, 32767, 32768, 32769, 65536];
        for (uint256 i; i < sizes.length; ++i) {
            assertFalse(check(key, v.digest, resized(proof, sizes[i])), "another length");
        }
        // the signature without the public key, whatever the key material
        assertFalse(check(key, v.digest, v.sig));
        assertFalse(check(keccak256(slice(v.sig, 0, PK_BYTES)), v.digest, v.sig));
        // the public key twice, and the proof twice
        assertFalse(check(key, v.digest, bytes.concat(v.pk, proof)));
        assertFalse(check(key, v.digest, bytes.concat(proof, proof)));
        assertTrue(check(key, v.digest, proof));
    }

    /// Bytes after a valid proof: zero or not, one or many.
    function test_rejectsTrailingBytes() public view {
        Vector[] memory vs = adapterVectors();
        for (uint256 i; i < vs.length; ++i) {
            Vector memory v = vs[i];
            bytes memory proof = bytes.concat(v.pk, v.sig);
            bytes32 key = keccak256(v.pk);
            assertFalse(check(key, v.digest, bytes.concat(proof, hex"00")));
            assertFalse(check(key, v.digest, bytes.concat(proof, hex"01")));
            assertFalse(check(key, v.digest, bytes.concat(proof, new bytes(12))), "the signature's padding");
            assertFalse(check(key, v.digest, bytes.concat(proof, bytes32(0))));
            assertFalse(check(key, v.digest, bytes.concat(proof, bytes32(type(uint256).max))));
            assertFalse(check(key, v.digest, bytes.concat(proof, bytes8(0))), "the message's zero bytes");
            assertTrue(check(key, v.digest, proof));
        }
    }

    function testFuzz_otherLengths(uint256 size) public view {
        size = size % 32769;
        vm.assume(size != PROOF_BYTES);
        Vector memory v = adapterVectors()[1];
        assertFalse(check(keccak256(v.pk), v.digest, resized(bytes.concat(v.pk, v.sig), size)));
    }

    /// A valid proof of the older 18-byte set, which upstream used until 14 December 2026: a 36-byte public key
    /// and a 5,646-byte signature of 36 bytes.
    function test_rejectsEighteenByteSetProof() public view {
        Call memory c = callOf(load(UPSTREAM_FIXTURE), ".eighteen");
        assertEq(c.pk.length, 36);
        assertEq(c.message.length, 36);
        assertEq(c.sig.length, 5646);
        bytes32 digest = bytes32(c.message);
        bytes memory proof = bytes.concat(c.pk, c.sig);
        assertEq(proof.length, 5682);
        assertFalse(check(keccak256(c.pk), digest, proof), "committed to its 36-byte key");
        assertFalse(check(keccak256(slice(proof, 0, PK_BYTES)), digest, proof), "committed to its first 40 bytes");
        // in this set's layout: each half with two zero bytes after it, then the signature, alone and extended
        // with zero bytes to this set's length
        bytes memory wide = bytes.concat(bytes20(bytes18(c.pk)), bytes20(bytes18(slice(c.pk, 18, 18))));
        assertEq(wide.length, PK_BYTES);
        assertFalse(check(keccak256(wide), digest, bytes.concat(wide, c.sig)));
        bytes memory padded = resized(bytes.concat(wide, c.sig), PROOF_BYTES);
        assertFalse(check(keccak256(wide), digest, padded));
        // its first 40 bytes as the key, the rest extended to this set's length
        padded = resized(proof, PROOF_BYTES);
        assertFalse(check(keccak256(slice(padded, 0, PK_BYTES)), digest, padded));
        // the verifier itself reverts on its lengths and refuses it at this set's lengths
        (bool returned,) = ask(abi.encodeCall(ILeanSphincs.verify, (c.pk, c.message, c.sig)));
        assertFalse(returned, "the verifier answers a call of other lengths");
        bool accepted;
        (returned, accepted) =
            ask(abi.encodeCall(ILeanSphincs.verify, (wide, messageOf(digest), slice(padded, PK_BYTES, SIG_BYTES))));
        assertTrue(returned && !accepted);
    }

    // --- the call the adapter makes ---

    /// The verifier takes one encoding. A wrong signature returns false. Any other form reverts.
    function test_verifierTakesOneEncoding() public view {
        Vector memory v = adapterVectors()[0];
        bytes memory message = messageOf(v.digest);
        bytes memory data = abi.encodeCall(ILeanSphincs.verify, (v.pk, message, v.sig));
        assertEq(data.length, CALL_BYTES);
        (bool returned, bool accepted) = ask(data);
        assertTrue(returned && accepted);
        // a wrong signature: an answer, and it is false
        data[CALL_BYTES - 13] ^= 0x01;
        (returned, accepted) = ask(data);
        assertTrue(returned && !accepted);
        data[CALL_BYTES - 13] ^= 0x01;
        // a byte of padding that is not zero, after the key, the message and the signature
        uint256[3] memory padding = [uint256(0xac), 0x10c, CALL_BYTES - 1];
        for (uint256 i; i < padding.length; ++i) {
            data[padding[i]] = 0x01;
            (returned,) = ask(data);
            assertFalse(returned, "padding that is not zero");
            data[padding[i]] = 0x00;
        }
        // a byte more or less, and arguments of other lengths
        (returned,) = ask(bytes.concat(data, hex"00"));
        assertFalse(returned, "a trailing byte");
        (returned,) = ask(slice(data, 0, CALL_BYTES - 1));
        assertFalse(returned, "a missing byte");
        (returned,) = ask(abi.encodeCall(ILeanSphincs.verify, (v.pk, abi.encodePacked(v.digest), v.sig)));
        assertFalse(returned, "a 32-byte message");
        (returned,) = ask(abi.encodeCall(ILeanSphincs.verify, (v.pk, message, bytes.concat(v.sig, hex"00"))));
        assertFalse(returned, "a longer signature");
        (returned, accepted) = ask(data);
        assertTrue(returned && accepted);
    }

    /// The adapter makes that encoding itself. Its call to the verifier is byte for byte
    /// abi.encodeCall(verify, (pk, digest || 8 zero bytes, signature)): 7,108 bytes with zero padding, whatever
    /// surrounds the proof in the adapter's own calldata.
    function testFuzz_forwardsExactCall(bytes32 a, bytes8 b, bytes32 digest, bytes32 first, bytes32 last) public {
        bytes memory pk = abi.encodePacked(a, b);
        bytes memory sig = new bytes(SIG_BYTES);
        assembly ("memory-safe") {
            mstore(add(sig, 32), first)
            mstore(add(sig, 6772), last)
        }
        bytes memory proof = bytes.concat(pk, sig);
        bytes memory expected = abi.encodeCall(ILeanSphincs.verify, (pk, messageOf(digest), sig));
        assertEq(expected.length, CALL_BYTES);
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

    /// The same call for each of upstream's vectors: its key and signature with the first 32 bytes of its message.
    function test_forwardsExactCallForUpstreamVectors() public {
        Call[] memory cs = upstreamVectors();
        for (uint256 i; i < cs.length; ++i) {
            Call memory c = cs[i];
            bytes32 digest = bytes32(c.message);
            bytes memory expected = abi.encodeCall(ILeanSphincs.verify, (c.pk, messageOf(digest), c.sig));
            address probe = address(new ExactCallProbe(expected, 32, 1, false));
            assertTrue(adapter.verify(probe, 0, keccak256(c.pk), digest, 0, 0, bytes.concat(c.pk, c.sig)), c.label);
        }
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
        bytes memory expected =
            abi.encodeCall(ILeanSphincs.verify, (new bytes(PK_BYTES), new bytes(40), new bytes(SIG_BYTES)));
        ExactCallProbe probe = new ExactCallProbe(expected, size, word, fail);
        return adapter.verify(address(probe), 0, keccak256(new bytes(PK_BYTES)), 0, 0, 0, proof);
    }

    /// Only a successful call that returns exactly the word 1 counts. Every other answer is false, with no revert.
    function test_onlyExactSuccessWord() public {
        bytes memory proof = new bytes(PROOF_BYTES);
        assertTrue(answer(proof, 32, 1, false));
        assertFalse(answer(proof, 32, 1, true), "a revert that carries the word 1");
        assertFalse(answer(proof, 0, 0, true), "a revert without data");
        assertFalse(answer(proof, 32, 0, false));
        assertFalse(answer(proof, 32, 2, false));
        assertFalse(answer(proof, 32, type(uint256).max, false));
        assertFalse(answer(proof, 32, 1 << 8, false));
        uint256[5] memory sizes = [uint256(0), 31, 33, 64, 65536];
        for (uint256 i; i < sizes.length; ++i) {
            assertFalse(answer(proof, sizes[i], 1, false));
        }
    }

    /// As LeanSphincsProfile: no parameters, no index, no height, one length. And the commitment to the key.
    function test_rejectsWrongShape() public {
        address always = address(new AlwaysOne());
        bytes memory proof = new bytes(PROOF_BYTES);
        bytes32 key = keccak256(new bytes(PK_BYTES));
        assertTrue(adapter.verify(always, 0, key, 0, 0, 0, proof));
        assertFalse(adapter.verify(always, "params", key, 0, 0, 0, proof));
        assertFalse(adapter.verify(always, bytes32(uint256(1)), key, 0, 0, 0, proof));
        assertFalse(adapter.verify(always, bytes32(uint256(1) << 255), key, 0, 0, 0, proof));
        assertFalse(adapter.verify(always, 0, key, 0, 1, 0, proof));
        assertFalse(adapter.verify(always, 0, key, 0, type(uint64).max, 0, proof));
        assertFalse(adapter.verify(always, 0, key, 0, 0, 1, proof));
        assertFalse(adapter.verify(always, 0, key, 0, 0, 255, proof));
        assertFalse(adapter.verify(always, 0, key, 0, 0, 0, new bytes(PROOF_BYTES - 1)));
        assertFalse(adapter.verify(always, 0, key, 0, 0, 0, new bytes(PROOF_BYTES + 1)));
        assertFalse(adapter.verify(always, 0, key, 0, 0, 0, ""));
        assertFalse(adapter.verify(always, 0, key ^ bytes32(uint256(1)), 0, 0, 0, proof));
        assertFalse(adapter.verify(always, 0, 0, 0, 0, 0, proof));
        assertFalse(adapter.verify(makeAddr("no code"), 0, key, 0, 0, 0, proof), "a missing dependency");
        assertFalse(adapter.verify(address(0), 0, key, 0, 0, 0, proof), "a missing dependency");
        assertFalse(adapter.verify(address(4), 0, key, 0, 0, 0, proof), "a precompile");
    }

    /// The same through Profiles.check with a valid signature.
    function test_rejectsParametersIndexAndHeight() public view {
        Vector memory v = adapterVectors()[0];
        bytes memory proof = bytes.concat(v.pk, v.sig);
        bytes32 key = keccak256(v.pk);
        assertTrue(harness.check(profile, key, v.digest, 0, 0, proof));
        assertFalse(harness.check(profile, key, v.digest, 1, 0, proof));
        assertFalse(harness.check(profile, key, v.digest, type(uint64).max, 0, proof));
        assertFalse(harness.check(profile, key, v.digest, 0, 1, proof));
        assertFalse(harness.check(profile, key, v.digest, 0, 255, proof));
        Profile memory other = profile;
        other.parameters = bytes32(uint256(1));
        assertFalse(harness.check(other, key, v.digest, 0, 0, proof));
        other.parameters = bytes32(uint256(1) << 255);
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
            address(verifier), abi.encodeCall(ILeanSphincs.verify, (v.pk, messageOf(v.digest), v.sig))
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
        // the bound of upstream's own test for a warm call (evm/test/LeanSphincs.t.sol at the pinned commit)
        assertLe(largest[2], 81_200);
    }
}

/// Forge's disposable state only: the candidate's shared code and a member at the addresses flat-owner.json
/// pins, then the experimental profile at the addresses flat-leansphincs-160.json lists, admitted by that member.
/// Public fixture keys and locally built Safe releases. The signatures of the two 20-byte keys come from
/// upstream's reference signer (REHEARSAL_FIXTURE). LeanSphincs160Exit.t.sol takes the same steps with a
/// fixture of its own.
abstract contract LeanSphincs160RehearsalFixture is FlatMigrationFixture, LeanSphincs160Fixture {
    using SafeHarness for ISafe;
    using Profiles for Profile;

    /// The time of the rehearsal's blocks, and the last second at which its management statements may land.
    uint64 internal constant NOW = 1_800_000_000;
    uint64 internal constant UNTIL = NOW + 1 hours;

    string internal json;
    bool internal stale;

    /// The file of signatures, and the mode of script/leansphincs160-vectors.py that writes it.
    function fixture() internal pure virtual returns (string memory path, string memory mode) {
        return (REHEARSAL_FIXTURE, "rehearsal");
    }

    /// The label of a statement that names this test's Safe. The other statements are the same for both releases.
    function perSafe(string memory what) internal pure returns (string memory) {
        return string.concat(what, "-", version());
    }

    /// The fixture's signature of `digest`. If the fixture has another digest under this label, prints the
    /// argument that makes script/leansphincs160-vectors.py sign this one.
    function signature(string memory label, bytes32 digest) internal returns (bytes memory sig) {
        return signature(label, digest, new string[](0), new bytes[](0));
    }

    /// The same for a statement of the member. The fixture also records what the digest is made of, each value
    /// under its name, so that the core's signer makes the digest and the proof again from the same inputs
    /// (core/tests/flat_owner_160.rs). An entry with another value is stale, as one with another digest is.
    function signature(string memory label, bytes32 digest, string[] memory names, bytes[] memory values)
        internal
        returns (bytes memory sig)
    {
        string memory argument = string.concat(label, "=", vm.toString(digest));
        for (uint256 j; j < names.length; ++j) {
            argument = string.concat(argument, ",", names[j], "=", vm.toString(values[j]));
        }
        for (uint256 i; vm.keyExistsJson(json, at("signatures", i)); ++i) {
            string memory item = at("signatures", i);
            if (keccak256(bytes(vm.parseJsonString(json, string.concat(item, ".label")))) != keccak256(bytes(label))) {
                continue;
            }
            bool same = vm.parseJsonBytes32(json, string.concat(item, ".digest")) == digest;
            for (uint256 j; same && j < names.length; ++j) {
                string memory field = string.concat(item, ".", names[j]);
                same =
                    vm.keyExistsJson(json, field) && keccak256(vm.parseJsonBytes(json, field)) == keccak256(values[j]);
            }
            if (same) return vm.parseJsonBytes(json, string.concat(item, ".sig"));
        }
        stale = true;
        console.log(string.concat("sign: ", argument));
        return new bytes(SIG_BYTES);
    }

    /// A signer's context as the core's signer reads it (Context::decode in core/src/flat_owner.rs): the chain,
    /// the member, its plan hash, and the signer's row with its stamp.
    function contextOf(uint128 signer) internal view returns (bytes memory) {
        return abi.encode(block.chainid, address(owner), owner.planHash(), signer, owner.rowAt(signer).stamp);
    }

    /// The fixture's signature of a management statement, with the inputs of its digest: the context of the
    /// signer's row, the operation and its body. The body is the static tuple that the member hashes.
    function statement(string memory label, bytes32 digest, uint128 signer, FlatOwner.Op op, bytes memory body)
        internal
        returns (bytes memory)
    {
        string[] memory names = new string[](3);
        bytes[] memory values = new bytes[](3);
        (names[0], values[0]) = ("context", contextOf(signer));
        (names[1], values[1]) = ("op", abi.encodePacked(uint8(op)));
        (names[2], values[2]) = ("body", body);
        return signature(label, digest, names, values);
    }

    /// Only to reach the next digest when the fixture is stale: the test fails before it ends.
    function reach(Profile memory p) internal {
        if (stale) vm.mockCall(p.adapter, bytes(""), abi.encode(true));
    }

    /// Whether the fixture is stale. Then the test has failed, and the caller ends it.
    function finish() internal returns (bool) {
        if (!stale) return false;
        (, string memory mode) = fixture();
        console.log(
            string.concat("stale fixture: pass what follows each 'sign:' to script/leansphincs160-vectors.py ", mode)
        );
        fail();
        return true;
    }

    function publicKey(string memory name) internal view returns (bytes memory pk) {
        pk = vm.parseJsonBytes(json, string.concat(".keys.", name, ".pk"));
        assertEq(pk.length, PK_BYTES);
    }

    function by(StatelessKey memory manager, bytes32 digest, uint64 deadline)
        internal
        pure
        returns (FlatOwner.Signed memory)
    {
        return FlatOwner.Signed(deadline, StatelessSignerF.sign(manager, digest));
    }

    /// The candidate as flat-owner.json pins it: shared code, a member with a leanSphincs-f manager, and a Safe
    /// whose only owner is that member.
    function candidate(StatelessKey memory manager) internal {
        vm.warp(NOW);
        (string memory path,) = fixture();
        json = load(path);
        vm.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
        string memory manifest = vm.readFile("flat-owner.json");
        address implementation = FlatOwnerDeployment.deployShared();
        assertEq(implementation, vm.parseJsonAddress(manifest, ".contracts.FlatSafeOwner.address"));
        assertEq(implementation.codehash, vm.parseJsonBytes32(manifest, ".contracts.FlatSafeOwner.runtimeKeccak256"));
        reusable = FlatOwnerDeployment.initialProfile();
        assertEq(reusable.id(), Profiles.LEAN_SPHINCS_F);
        bytes32 material = StatelessSigner.publicKey(manager);
        owner = FlatOwnerDeployment.deploy(material);
        assertEq(address(owner), FlatOwnerDeployment.predict(material));
        assertEq(
            keccak256(FlatOwnerDeployment.memberProxy()),
            vm.parseJsonBytes32(manifest, ".member.runtimePrefixKeccak256")
        );
        assertEq(address(owner).code.length, 77);
        address[] memory members = new address[](1);
        members[0] = address(owner);
        safe = SafeHarness.createSafe(SafeHarness.deployRelease(version()), members, 1, 1);
        vm.deal(address(safe), 1 ether);
    }

    /// 1. The manager admits the experimental profile with a signed deadline. Both contracts are at the listed
    /// addresses and hold the pinned runtimes. After the deadline, or with another deadline than the signed one,
    /// the statement is refused.
    function admit(StatelessKey memory manager) internal returns (Profile memory p) {
        string memory listing = vm.readFile("flat-leansphincs-160.json");
        p = deployProfile();
        assertEq(p.id(), vm.parseJsonBytes32(listing, ".profile.id"));
        assertEq(p.adapter, vm.parseJsonAddress(listing, ".profile.adapter"));
        assertEq(p.dependency, vm.parseJsonAddress(listing, ".profile.dependency"));
        assertTrue(p.present());
        assertFalse(owner.active(p.id()));
        FlatOwner.Signed memory statement = by(manager, owner.configureDigest(0, p.id(), true, UNTIL), UNTIL);

        vm.warp(UNTIL + 1);
        vm.expectRevert(FlatOwner.Expired.selector);
        owner.configure(0, p, true, statement, 0);
        vm.warp(NOW);
        statement.deadline = UNTIL + 1;
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.configure(0, p, true, statement, 0);
        statement.deadline = UNTIL;
        assertFalse(owner.active(p.id()));

        owner.configure(0, p, true, statement, 0);
        console.log("configure as one transaction: gas", vm.lastCallGas().gasTotalUsed);
        assertTrue(owner.active(p.id()));
        assertTrue(owner.active(reusable.id()));
        assertEq(abi.encode(owner.profileOf(p.id())), abi.encode(p));
    }

    /// 2. A fresh credential for this Safe's transactions, installed with its own proof of possession. The proof
    /// signs the grant's deadline.
    function install(StatelessKey memory manager, Profile memory p, bytes memory pk)
        internal
        returns (bytes memory possession)
    {
        FlatOwner.Key memory next = FlatOwner.Key(p.id(), keccak256(pk), address(safe), 0, 0, owner.TX());
        FlatOwner.Signed memory grant = by(manager, owner.editDigest(0, DEVICE, next, false, UNTIL), UNTIL);
        possession = bytes.concat(
            pk,
            statement(
                perSafe("device/possession"),
                owner.editDigest(0, DEVICE, next, true, UNTIL),
                0,
                FlatOwner.Op.Possess,
                abi.encode(DEVICE, owner.head(uint64(DEVICE >> 64)), next, UNTIL)
            )
        );
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, DEVICE, next, grant, "", 0);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, DEVICE, next, grant, grant.proof, 0);
        // Under a grant with a later deadline the same proof of possession proves nothing.
        FlatOwner.Signed memory later = by(manager, owner.editDigest(0, DEVICE, next, false, UNTIL + 1), UNTIL + 1);
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        owner.edit(0, DEVICE, next, later, possession, 0);
        vm.warp(UNTIL + 1);
        vm.expectRevert(FlatOwner.Expired.selector);
        owner.edit(0, DEVICE, next, grant, possession, 0);
        vm.warp(NOW);

        reach(p);
        owner.edit(0, DEVICE, next, grant, possession, 0);
        console.log("edit as one transaction: gas", vm.lastCallGas().gasTotalUsed);
        assertEq(owner.rowAt(DEVICE).key.material, keccak256(pk));
        assertEq(owner.rowAt(DEVICE).key.profile, p.id());
    }

    /// The Safe's contract signature before the proof: the row, the selector of a transaction's first leaf, the
    /// ten SafeTx words and the proof's length. 416 bytes.
    function envelopeHead(SafeTx memory t, uint256 size) internal pure returns (bytes memory) {
        return bytes.concat(abi.encode(DEVICE, uint8(0)), SafeHarness.words(t), abi.encode(size));
    }

    function envelope(SafeTx memory t, bytes memory proof) internal pure returns (bytes memory) {
        return bytes.concat(envelopeHead(t, proof.length), proof);
    }

    /// A Safe transaction's fields as the core reads them (safe::decode_tx in core/src/safe.rs): the operation is
    /// one byte, and the data comes last.
    function fields(SafeTx memory t) internal pure returns (bytes memory) {
        return abi.encodePacked(
            t.to,
            t.value,
            t.operation,
            t.safeTxGas,
            t.baseGas,
            t.gasPrice,
            t.gasToken,
            t.refundReceiver,
            t.nonce,
            t.data
        );
    }

    /// The device's approval of a Safe transaction: the member's digest and the fixture's proof. The fixture
    /// records the inputs of the digest and the head of the envelope that the Safe is given.
    function approval(SafeTx memory t, bytes memory pk, string memory what)
        internal
        returns (bytes32 digest, bytes memory proof)
    {
        digest = owner.approvalDigest(FlatOwner.Vote(DEVICE, address(safe), safe.hash(t), false, t.nonce, 0));
        string[] memory names = new string[](4);
        bytes[] memory values = new bytes[](4);
        (names[0], values[0]) = ("context", contextOf(DEVICE));
        (names[1], values[1]) = ("safe", abi.encodePacked(address(safe)));
        (names[2], values[2]) = ("tx", fields(t));
        (names[3], values[3]) = ("head", envelopeHead(t, PROOF_BYTES));
        proof = bytes.concat(pk, signature(perSafe(what), digest, names, values));
    }

    /// Safe's own LeanSphincsSigner gives the same verifier a Safe transaction hash followed by eight zero bytes,
    /// and one key could sit there and here. A signature of the Safe's hash is valid for that signer and no
    /// approval for the member, whose digest is another hash.
    function refuseSafeHash(Profile memory p, SafeTx memory t, bytes memory pk, bytes32 digest) internal {
        bytes32 safeHash = safe.hash(t);
        bytes memory foreign = signature(perSafe("device/safe-hash"), safeHash);
        if (stale) return;
        assertNotEq(safeHash, digest);
        assertTrue(ILeanSphincs(p.dependency).verify(pk, messageOf(safeHash), foreign));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        safe.exec(t, pack(envelope(t, bytes.concat(pk, foreign))));
    }

    /// 3. That credential alone approves a payment from the Safe. Verification gas and calldata cost, apart.
    function pay(Profile memory p, bytes memory pk, bytes memory possession) internal {
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 0);
        (bytes32 digest, bytes memory proof) = approval(t, pk, "device/approval");
        refuseSafeHash(p, t, pk, digest);
        if (stale) return;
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
}

/// The rehearsal on a Safe of one release.
abstract contract LeanSphincs160RehearsalTest is LeanSphincs160RehearsalFixture {
    using SafeHarness for ISafe;
    using Profiles for Profile;

    function admitInstallPay(StatelessKey memory manager) private returns (Profile memory p, bytes memory pk) {
        candidate(manager);
        p = admit(manager);
        pk = publicKey("device");
        pay(p, pk, install(manager, p, pk));
    }

    function unchanged(address member) private view {
        assertEq(address(owner), member);
        assertEq(safe.getOwners().length, 1);
        assertEq(safe.getOwners()[0], member);
        assertEq(safe.getThreshold(), 1);
    }

    function test_admitInstallPay() public {
        StatelessKey memory manager = key("leanSPHINCS:160 rehearsal manager");
        candidate(manager);
        address member = address(owner);
        Profile memory p = admit(manager);
        bytes memory pk = publicKey("device");
        pay(p, pk, install(manager, p, pk));
        if (finish()) return;
        // The member, the Safe's owner and its threshold are what they were.
        unchanged(member);
    }

    /// After the same three steps a key of the experimental profile becomes the member's manager. It retires the
    /// first profile with a statement that carries a deadline, and the Safe still pays: the member then has no
    /// key of a 16-byte set left.
    function test_managerOfTheNewProfileRetiresTheFirst() public {
        StatelessKey memory manager = key("leanSPHINCS:160 rehearsal manager");
        (Profile memory p, bytes memory device) = admitInstallPay(manager);
        address member = address(owner);

        // 4. The manager's row moves to a key of the experimental profile, with that key's proof of possession.
        bytes memory pk = publicKey("manager");
        assertNotEq(keccak256(pk), keccak256(device));
        FlatOwner.Key memory incoming =
            FlatOwner.Key(p.id(), keccak256(pk), address(0), 0, 0, owner.MANAGE() | owner.ROTATE());
        bytes memory possession = bytes.concat(
            pk,
            statement(
                "manager/possession",
                owner.editDigest(0, 0, incoming, true, UNTIL),
                0,
                FlatOwner.Op.Possess,
                abi.encode(uint128(0), owner.head(0), incoming, UNTIL)
            )
        );
        reach(p);
        owner.edit(0, 0, incoming, by(manager, owner.editDigest(0, 0, incoming, false, UNTIL), UNTIL), possession, 0);
        assertEq(owner.rowAt(0).key.profile, p.id());
        assertEq(owner.rowAt(0).key.material, keccak256(pk));

        // 5. The new manager retires the first profile. Its statement signs the deadline: after it, or with
        // another deadline, the statement is refused.
        bytes32 first = reusable.id();
        FlatOwner.Signed memory retire = FlatOwner.Signed(
            UNTIL,
            bytes.concat(
                pk,
                statement(
                    "manager/retire",
                    owner.configureDigest(0, first, false, UNTIL),
                    0,
                    FlatOwner.Op.Configure,
                    abi.encode(first, false, UNTIL)
                )
            )
        );
        if (!stale) {
            vm.warp(UNTIL + 1);
            vm.expectRevert(FlatOwner.Expired.selector);
            owner.configure(0, reusable, false, retire, 0);
            vm.warp(NOW);
            retire.deadline = UNTIL + 1;
            vm.expectRevert(FlatOwner.InvalidProof.selector);
            owner.configure(0, reusable, false, retire, 0);
            retire.deadline = UNTIL;
            // The earlier manager's key no longer signs for the row.
            FlatOwner.Signed memory old = by(manager, owner.configureDigest(0, first, false, UNTIL), UNTIL);
            vm.expectRevert(FlatOwner.InvalidProof.selector);
            owner.configure(0, reusable, false, old, 0);
        }
        assertTrue(owner.active(first));
        vm.warp(UNTIL);
        owner.configure(0, reusable, false, retire, 0);
        console.log("configure by the new manager as one transaction: gas", vm.lastCallGas().gasTotalUsed);
        assertFalse(owner.active(first));
        assertTrue(owner.retired(first));
        assertTrue(owner.active(p.id()));

        // 6. The device's credential, installed before, pays again.
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, 1);
        (, bytes memory proof) = approval(t, device, "device/approval-after");
        if (finish()) return;
        assertTrue(safe.exec(t, pack(envelope(t, proof))));
        assertEq(RECIPIENT.balance, 2);
        assertEq(safe.nonce(), 2);
        unchanged(member);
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
