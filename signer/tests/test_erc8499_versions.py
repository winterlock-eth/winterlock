"""Check the shared Rust fixtures with the Python HBKD reference. All inputs are public test data."""
import json
import unittest
from pathlib import Path

from mnemonic import Mnemonic

from winterlock_signer import erc8499, hbkd
from winterlock_signer.keccak import keccak256 as keccak


VECTORS = Path(__file__).resolve().parents[2] / "core/tests/vectors/erc8499_versions.json"


def evm(root, version):
    if version == "direct":
        return root
    if version == "subroot":
        return hbkd.hkdf_expand(root, bytes([4, 0, 64, 9]) + b"slip44:60", 64)
    raise ValueError(version)


def flat_examples(version, key):
    # Independent encoding of the member init code and Flat D6 placement.
    manifest = json.loads((VECTORS.parents[3] / "contracts/flat-owner.json").read_text())
    member = manifest["member"]
    init = bytes.fromhex(member["initCodePrefix"][2:] + key[2:])
    owner = keccak(b"\xff" + bytes.fromhex(manifest["deployer"][2:] + member["salt"][2:]) + keccak(init))[-20:]
    device = evm(hbkd.root(bytes([7]) * 32), version)
    salt = bytes([0xa5]) * 32

    def word(n):
        return n.to_bytes(32, "big")

    result = {"owner": "0x" + owner.hex()}
    for chain in (1, 10, 42161):
        domain = keccak(keccak(b"Winterlock.flat.v1") + word(chain) + owner.rjust(32, b"\0") + b"\x11" * 32)
        context = keccak(keccak(b"Winterlock.D6.place.v1") + domain + word(1) + b"\x55" * 32 +
                         word(2) + bytes(12) + b"\x22" * 20 + word(0) + word(10))
        public = keccak(keccak(b"Winterlock.D6.public.v1") + context + salt)[:16]
        secret = hbkd.stateful_seed(device, "winterlock.eth/wots-d6-keccak/tree-h10", 32, context, salt)
        result[str(chain)] = {"context": "0x" + context.hex(), "public": "0x" + public.hex(),
                              "tree": "0x" + secret.hex()}
    return result


def member(key):
    manifest = json.loads((VECTORS.parents[3] / "contracts/flat-owner.json").read_text())
    init = bytes.fromhex(manifest["member"]["initCodePrefix"][2:] + key[2:])
    return "0x" + keccak(b"\xff" + bytes.fromhex(manifest["deployer"][2:] + manifest["member"]["salt"][2:]) +
                         keccak(init))[-20:].hex()


class DerivationVersions(unittest.TestCase):
    def test_manager_keys(self):
        """Seeds from the words of 12 and 24, and the members of the keys that lsfk makes from them
        (signer/tools/lsfk_vectors.py names it and its commit: `lsfk kat F_SEED 13 MESSAGE`)."""
        for version, suite in json.loads(VECTORS.read_text()).items():
            managers = suite["winterlock"]["managers"]
            self.assertEqual([len(bytes.fromhex(m["entropy"][2:])) for m in managers], [16, 32, 32])
            for m in managers:
                with self.subTest(version=version, entropy=m["entropy"]):
                    words = Mnemonic("english").to_mnemonic(bytes.fromhex(m["entropy"][2:])).split()
                    root = evm(hbkd.root(hbkd.bip39_seed(words, "")), version)
                    seed = hbkd.stateless_seed(root, "winterlock.eth/leanSPHINCS-f-keccak/b13", 32)
                    self.assertEqual("0x" + seed.hex(), m["f_seed"])
                    self.assertEqual(member(m["key"]), m["owner"])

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

    def test_winterlock_seeds(self):
        suites = json.loads(VECTORS.read_text())
        self.assertEqual(set(suites), {"direct", "subroot"})
        for version, suite in suites.items():
            w = suite["winterlock"]
            phrase = evm(erc8499.phrase_root(bytes(32)), version)
            device = evm(erc8499.device_root(bytes([7]) * 32), version)
            with self.subTest(version=version):
                self.assertEqual("0x" + erc8499.stateless_key_seed(phrase).hex(), w["member_b10_seed"])
                self.assertEqual("0x" + erc8499.stateless_key_seed(device).hex(), w["device_b10_seed"])
                self.assertEqual("0x" + erc8499.gas_key(phrase).hex(), w["gas"])
                for chain in ("1", "10", "42161"):
                    context = bytes.fromhex(w[chain]["context"][2:])
                    seed = erc8499.tree_secret_seed(device, context, bytes([0xa5]) * 32, 10)
                    self.assertEqual("0x" + seed.hex(), w[chain]["tree"])

    def test_device_tree_seeds(self):
        for version, suite in json.loads(VECTORS.read_text()).items():
            winterlock = suite["winterlock"]
            for field, value in flat_examples(version, winterlock["key"]).items():
                with self.subTest(version=version, field=field):
                    self.assertEqual(value, winterlock[field])
