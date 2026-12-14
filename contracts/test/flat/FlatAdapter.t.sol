// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {IFlatVerifier, LeanSphincsProfile} from "../../src/flat/Profiles.sol";

/// Accept only the complete packed message. Vary the reply independently.
contract PackedVerifierProbe {
    bytes32 private immutable expected;
    uint256 private size = 32;
    uint256 private word = 1;
    bool private failed;

    constructor(bytes memory message) {
        expected = keccak256(message);
    }

    function reply(uint256 n, uint256 value, bool fail) external {
        size = n;
        word = value;
        failed = fail;
    }

    fallback() external {
        require(msg.data.length == 4724 && keccak256(msg.data) == expected);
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

contract FlatAdapterTest is Test {
    IFlatVerifier private immutable adapter = new LeanSphincsProfile();

    function testFuzz_forwardsExactBytes(bytes32 key, bytes32 digest, bytes32 first, bytes32 last) external {
        bytes memory proof = new bytes(4660);
        assembly ("memory-safe") {
            mstore(add(proof, 32), first)
            mstore(add(proof, 4660), last)
        }
        address verifier = address(new PackedVerifierProbe(abi.encodePacked(key, digest, proof)));
        assertTrue(adapter.verify(verifier, 0, key, digest, 0, 0, proof));

        // A gap before the dynamic argument and nonzero trailing data must stay outside the packed message.
        bytes memory data = bytes.concat(
            IFlatVerifier.verify.selector,
            abi.encode(verifier, 0, key, digest, 0, 0, 256, type(uint256).max, proof.length),
            proof,
            bytes32(type(uint256).max)
        );
        (bool ok, bytes memory result) = address(adapter).staticcall(data);
        assertTrue(ok);
        assertEq(result, abi.encode(true));
    }

    function test_onlyExactSuccessWord() external {
        bytes memory proof = new bytes(4660);
        // key = 1 makes an empty reply particularly important. The output window starts on the key.
        PackedVerifierProbe probe = new PackedVerifierProbe(abi.encodePacked(bytes32(uint256(1)), bytes32(0), proof));
        assertTrue(verify(probe, proof));
        probe.reply(32, 1, true);
        assertFalse(verify(probe, proof));
        probe.reply(32, 0, false);
        assertFalse(verify(probe, proof));
        probe.reply(32, 2, false);
        assertFalse(verify(probe, proof));
        uint256[4] memory sizes = [uint256(0), 31, 33, 65536];
        for (uint256 i = 0; i < sizes.length; ++i) {
            probe.reply(sizes[i], 1, false);
            assertFalse(verify(probe, proof));
        }
    }

    function verify(PackedVerifierProbe probe, bytes memory proof) private view returns (bool) {
        return adapter.verify(address(probe), 0, bytes32(uint256(1)), 0, 0, 0, proof);
    }

    function test_rejectsWrongShape() external {
        address verifier = makeAddr("always returns one");
        vm.mockCall(verifier, bytes(""), abi.encode(true));
        bytes memory proof = new bytes(4660);
        assertTrue(adapter.verify(verifier, 0, 0, 0, 0, 0, proof));
        assertFalse(adapter.verify(verifier, "params", 0, 0, 0, 0, proof));
        assertFalse(adapter.verify(verifier, 0, 0, 0, 1, 0, proof));
        assertFalse(adapter.verify(verifier, 0, 0, 0, 0, 1, proof));
        assertFalse(adapter.verify(verifier, 0, 0, 0, 0, 0, new bytes(4659)));
        assertFalse(adapter.verify(verifier, 0, 0, 0, 0, 0, new bytes(4661)));
    }
}
