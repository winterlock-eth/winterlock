// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {IFlatVerifier, LeanSphincsProfile} from "../../src/flat/Profiles.sol";

/// Only a fallback can receive arbitrary packed keys without interpreting
/// their first four bytes as a Solidity function selector.
contract PackedVerifierProbe {
    bytes32 private immutable expected;
    uint256 private immutable size;
    uint256 private immutable word;
    bool private immutable failed;

    constructor(bytes memory message, uint256 n, uint256 value, bool fail) {
        expected = keccak256(message);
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

    function test_keyPrefixIsData() external {
        // Regression for a packed key beginning with the old probe's reply selector.
        this.testFuzz_forwardsExactBytes(
            0xa6aa958a00000000000000000000000000000000000000000000000000000001,
            bytes32(uint256(0x1d5c)),
            bytes32(uint256(0x74)),
            0x62203e2032360000000000000000000000000000000000000000000000000000
        );
    }

    function testFuzz_forwardsExactBytes(bytes32 key, bytes32 digest, bytes32 first, bytes32 last) external {
        bytes memory proof = new bytes(4660);
        assembly ("memory-safe") {
            mstore(add(proof, 32), first)
            mstore(add(proof, 4660), last)
        }
        address verifier = address(new PackedVerifierProbe(abi.encodePacked(key, digest, proof), 32, 1, false));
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
        assertTrue(verify(proof, 32, 1, false));
        assertFalse(verify(proof, 32, 1, true));
        assertFalse(verify(proof, 32, 0, false));
        assertFalse(verify(proof, 32, 2, false));
        uint256[4] memory sizes = [uint256(0), 31, 33, 65536];
        for (uint256 i = 0; i < sizes.length; ++i) {
            assertFalse(verify(proof, sizes[i], 1, false));
        }
    }

    function verify(bytes memory proof, uint256 size, uint256 word, bool fail) private returns (bool) {
        bytes memory message = abi.encodePacked(bytes32(uint256(1)), bytes32(0), proof);
        PackedVerifierProbe probe = new PackedVerifierProbe(message, size, word, fail);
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
