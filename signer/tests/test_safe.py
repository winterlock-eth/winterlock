"""Safe transactions and signature blobs, ABI helpers, and the gas account's transactions."""
import unittest

from winterlock_signer import abi, ethtx
from winterlock_signer.eip712 import TypedData
from winterlock_signer.keccak import keccak256
from winterlock_signer.safe import SafeTx, contract_signature, decode, pack, parse_signature

SAFE = "0x5B81D3ce1Ca48be48F154D8AD060Cf9f883E86B2"
A, B = "0x00000000000000000000000000000000000000AA", "0x00000000000000000000000000000000000000BB"


class Encoding(unittest.TestCase):
    def test_checksum(self):
        self.assertEqual(abi.checksum("0x5b81d3ce1ca48be48f154d8ad060cf9f883e86b2"), SAFE)
        with self.assertRaises(ValueError):
            abi.address("0x5B81D3ce1Ca48be48F154D8AD060Cf9f883E86b2".replace("B81", "b81"))

    def test_abi_encode_dynamic(self):
        enc = abi.encode(["uint256", "bytes", "address[]"], [7, b"\x01\x02", [A, B]])
        self.assertEqual(abi.dec_uint(enc, 0), 7)
        self.assertEqual(abi.dec_bytes(enc, 1), b"\x01\x02")
        self.assertEqual(abi.dec_addresses(enc, 2), [abi.checksum(A), abi.checksum(B)])

    def test_transaction_hash_as_typed_data(self):
        tx = SafeTx(to=A, value=13, data=b"payload", operation=1, safe_tx_gas=21,
                    base_gas=22, gas_price=23, gas_token=B, refund_receiver=A, nonce=3)
        fields = [("to", "address"), ("value", "uint256"), ("data", "bytes"), ("operation", "uint8"),
                  ("safeTxGas", "uint256"), ("baseGas", "uint256"), ("gasPrice", "uint256"),
                  ("gasToken", "address"), ("refundReceiver", "address"), ("nonce", "uint256")]
        data = {"primaryType": "SafeTx", "message": tx.to_json(),
                "domain": {"chainId": 31337, "verifyingContract": SAFE},
                "types": {"SafeTx": [{"name": name, "type": t} for name, t in fields]}}
        self.assertEqual(tx.hash(31337, SAFE), TypedData(data).hash())
        self.assertNotEqual(tx.hash(31337, B), tx.hash(31337, SAFE))


class Signatures(unittest.TestCase):
    def test_pack_orders_owners(self):
        da, db = b"\xaa" * 3, b"\xbb" * 5
        blob = pack([(B, db, True), (A, da, True)])
        self.assertEqual(blob[12:32], abi.h2b(A))  # lowest owner first
        self.assertEqual(int.from_bytes(blob[32:64], "big"), 130)
        self.assertEqual(blob[64], 0)
        self.assertEqual(blob[130:162], abi.word(3))
        with self.assertRaises(ValueError):
            pack([(A, da, True), (A, db, True)])

    def test_standalone_roundtrip(self):
        s = contract_signature(A, b"\x01" * 40)
        self.assertEqual(parse_signature(s), (abi.checksum(A), b"\x01" * 40, True))
        self.assertEqual(parse_signature(b"\x02" * 65), (None, b"\x02" * 65, False))

    def test_safe_tx_json_roundtrip(self):
        t = SafeTx(to=A, value=5, data=b"\x12\x34", nonce=9)
        self.assertEqual(SafeTx.from_json(t.to_json()), t)
        self.assertEqual(t.hash(1, SAFE), keccak256(t.preimage(1, SAFE)))
        self.assertNotEqual(t.hash(1, SAFE), t.hash(11155111, SAFE))


class Decoding(unittest.TestCase):
    def test_amounts_are_exact(self):
        from winterlock_signer.safe import fmt_eth
        self.assertEqual(fmt_eth(10**17), "0.1 ETH (100,000,000,000,000,000 wei)")  # a float gives 0.100000000000000006
        self.assertEqual(fmt_eth(0), "0 ETH (0 wei)")
        self.assertEqual(fmt_eth(3 * 10**18 + 1), "3.000000000000000001 ETH (3,000,000,000,000,000,001 wei)")

    def test_kinds(self):
        lines, warn = decode(SafeTx(to=A, value=10**15), SAFE)
        self.assertIn("0.001 ETH", lines[0])
        lines, _ = decode(SafeTx(to=SAFE, nonce=4), SAFE)
        self.assertIn("Cancel", lines[0])
        data = abi.calldata("transfer(address,uint256)", ["address", "uint256"], [B, 12345])
        lines, _ = decode(SafeTx(to=A, data=data), SAFE)
        self.assertIn("ERC-20 transfer", lines[0])
        self.assertIn("12,345", lines[0])
        data = abi.calldata("enableModule(address)", ["address"], [B])
        _, warn = decode(SafeTx(to=SAFE, data=data), SAFE)
        self.assertTrue(any("controls this Safe" in w for w in warn))
        _, warn = decode(SafeTx(to=A, data=b"\x01\x02\x03\x04", operation=1), SAFE)
        self.assertTrue(any("DELEGATECALL" in w for w in warn))
        inner = bytes([0]) + abi.h2b(A) + abi.word(1) + abi.word(0)
        ms = abi.calldata("multiSend(bytes)", ["bytes"], [inner + inner])
        lines, _ = decode(SafeTx(to=B, data=ms, operation=1), SAFE)
        self.assertEqual(sum(x.strip().startswith("Send") for x in lines), 2)


class GasAccount(unittest.TestCase):
    def test_known_address(self):
        # anvil's first default account
        acct = ethtx.Account("0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80")
        self.assertEqual(acct.address, "0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266")
        self.assertNotIn("ac0974", repr(acct))

    def test_rlp(self):
        self.assertEqual(ethtx.rlp(b""), b"\x80")
        self.assertEqual(ethtx.rlp(0), b"\x80")
        self.assertEqual(ethtx.rlp(127), b"\x7f")
        self.assertEqual(ethtx.rlp(1024), b"\x82\x04\x00")
        self.assertEqual(ethtx.rlp([]), b"\xc0")
        self.assertEqual(ethtx.rlp(b"\x00" * 56)[:2], b"\xb8\x38")

    def test_low_s(self):
        for i in range(5):
            _, r, s = ethtx.sign_hash(12345 + i, keccak256(bytes([i])))
            self.assertLessEqual(s, ethtx.N // 2)


if __name__ == "__main__":
    unittest.main()
