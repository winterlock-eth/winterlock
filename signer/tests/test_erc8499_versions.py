"""Check the shared Rust fixtures with the Python HBKD reference. All inputs are public test data."""
import json
import unittest
from pathlib import Path

from winterlock_signer import hbkd


VECTORS = Path(__file__).resolve().parents[2] / "core/tests/vectors/erc8499_versions.json"


def evm(root, version):
    if version == "direct":
        return root
    if version == "subroot":
        return hbkd.hkdf_expand(root, bytes([4, 0, 64, 9]) + b"slip44:60", 64)
    raise ValueError(version)


class DerivationVersions(unittest.TestCase):
    def test_published_seeds(self):
        for version, suite in json.loads(VECTORS.read_text()).items():
            with self.subTest(version=version):
                k = evm(hbkd.winterlock_root(bytes(32)), version)
                case = suite["cases"][0]
                self.assertEqual(hbkd.stateless_seed(k, "example.org/stateless/v1", 32, 1).hex(),
                                 case["stateless, account 1"])
                self.assertEqual(hbkd.app_secret(k, "example.app.gas", 48).hex(), case["app secret, L = 48"])
                for slh in suite["slh"]:
                    self.assertEqual(b"".join(hbkd.slh_dsa_seeds(k, slh["key type"])).hex(), slh["seed"])

    def test_device_tree_seeds(self):
        # The context comes from AdminOwner, which differs from the older Python owner format.
        for version, suite in json.loads(VECTORS.read_text()).items():
            device = evm(hbkd.root(bytes([7]) * 32), version)
            for chain in ("1", "10", "42161"):
                with self.subTest(version=version, chain=chain):
                    case = suite["winterlock"][chain]
                    context = bytes.fromhex(case["context"].removeprefix("0x"))
                    seed = hbkd.stateful_seed(device, "winterlock.eth/wots-d6-keccak/tree-h10", 32,
                                              context, bytes([0xa5]) * 32)
                    self.assertEqual("0x" + seed.hex(), case["tree"])
