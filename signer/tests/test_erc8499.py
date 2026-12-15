"""Winterlock's keys under ERC-8499 (erc8499.py): the ERC's own test values where they meet Winterlock's, each value
from the ERC's primitives by hand, and the separation of phrase, device and tree seeds."""
import os
import unittest

from winterlock_signer import erc8499, hbkd, phrase
from winterlock_signer.ethtx import Account
from winterlock_signer.keccak import keccak256

from .test_hbkd import ABANDON, ERC, KEY_TYPE as ERC_KEY_TYPE, h

KEY_TYPE = "winterlock.eth/leanSPHINCS-keccak/b10"
# the zero seed's member key seed: the ERC's first phrase, account 0, under KEY_TYPE (the ERC's reference code gives the
# same)
ZERO_MEMBER_SEED = "eec0996b811c40a48fea0a279d0cec8f539040b3f9dce283bcb6bd950bb73d36"

SEED = keccak256(b"winterlock erc8499 test seed")


class TheErcsValues(unittest.TestCase):
    def test_key_types_name_their_definer(self):
        """A key type the ERC doesn't define starts with its definer's name and `/`: Winterlock's start with
        winterlock.eth/"""
        self.assertEqual(erc8499.KEY_TYPE, KEY_TYPE)
        self.assertEqual(erc8499.TREE_KEY_TYPE, "winterlock.eth/wots-d6-keccak/tree-h")
        for kt in (erc8499.KEY_TYPE, erc8499.TREE_KEY_TYPE + "1"):
            self.assertTrue(kt.startswith("winterlock.eth/"), kt)
            self.assertTrue(hbkd.is_key_type(kt), kt)
        # the gas key's label is an application label, not a key type, and is namespaced too
        self.assertEqual(erc8499.GAS_LABEL, "winterlock.eth/gas")

    def test_zero_seed(self):
        """The all-zero seed is the ERC's first phrase ("abandon" 23 times, "art"), so its root is the ERC's; its member
        key's seed is that root's stateless seed of account 0 under Winterlock's key type, not the ERC's example"""
        self.assertEqual(" ".join(phrase.to_phrase(bytes(32))), ABANDON)
        root = erc8499.phrase_root(bytes(32))
        self.assertEqual(root, h(ERC[0][3]))
        self.assertEqual(erc8499.stateless_key_seed(root), h(ZERO_MEMBER_SEED))
        self.assertEqual(hbkd.stateless_seed(root, ERC_KEY_TYPE, 32), h(ERC[0][4]))
        self.assertNotEqual(h(ZERO_MEMBER_SEED), h(ERC[0][4]))


class ByHand(unittest.TestCase):
    def test_phrase_root(self):
        words = phrase.to_phrase(SEED)
        self.assertEqual(erc8499.phrase_root(SEED), hbkd.root(hbkd.bip39_seed(words, "")))

    def test_device_root(self):
        r = os.urandom(32)
        self.assertEqual(erc8499.device_root(r), hbkd.hkdf_extract(b"HBKD/v1", r))
        for n in (0, 31, 33, 64):
            with self.assertRaises(ValueError):
                erc8499.device_root(bytes(n))

    def test_stateless_key(self):
        root = erc8499.phrase_root(SEED)
        info = bytes([1]) + bytes(4) + (32).to_bytes(2, "big") + bytes([len(KEY_TYPE)]) + KEY_TYPE.encode()
        self.assertEqual(erc8499.stateless_key_seed(root), hbkd.hkdf_expand(root, info, 32))
        key = erc8499.stateless_key(root)
        self.assertEqual(key.seed, erc8499.stateless_key_seed(root))
        self.assertEqual(key.b, 10)
        self.assertEqual(len(key.public_key), 32)

    def test_tree_secret(self):
        root = erc8499.device_root(keccak256(b"device"))
        context = keccak256(b"test placement")
        salt = keccak256(b"test instance")
        kt = b"winterlock.eth/wots-d6-keccak/tree-h10"
        info = bytes([2]) + bytes(4) + (32).to_bytes(2, "big") + bytes([len(kt)]) + kt + context + salt
        base = erc8499.tree_secret_seed(root, context, salt, 10)
        self.assertEqual(base, hbkd.hkdf_expand(root, info, 32))
        self.assertNotEqual(base, erc8499.tree_secret_seed(root, context, salt, 11))
        self.assertNotEqual(base, erc8499.tree_secret_seed(root, bytes(32), salt, 10))
        self.assertNotEqual(base, erc8499.tree_secret_seed(root, context, bytes(32), 10))
        for bad in (bytes(31), bytes(33)):
            with self.assertRaises(ValueError):
                erc8499.tree_secret_seed(root, bad, salt, 10)
            with self.assertRaises(ValueError):
                erc8499.tree_secret_seed(root, context, bad, 10)

    def test_tree_key_types(self):
        self.assertEqual(erc8499.tree_key_type(1), "winterlock.eth/wots-d6-keccak/tree-h1")
        self.assertEqual(erc8499.tree_key_type(40), "winterlock.eth/wots-d6-keccak/tree-h40")
        for bad in (0, 41, -1, 10.0, "10", None, True):
            with self.assertRaises(ValueError):
                erc8499.tree_key_type(bad)
        for height in range(1, 41):
            self.assertTrue(hbkd.is_key_type(erc8499.tree_key_type(height)))

    def test_gas_key(self):
        root = erc8499.phrase_root(SEED)
        label = b"winterlock.eth/gas"
        info = bytes([3]) + bytes(4) + (32).to_bytes(2, "big") + bytes([len(label)]) + label
        key = erc8499.gas_key(root)
        self.assertEqual(key, hbkd.hkdf_expand(root, info, 32))
        Account(key.hex())  # a secp256k1 private key

    def test_member_and_device_keys_of_one_input_differ(self):
        """The same 32 bytes as a phrase's seed and as a device's random input give two roots"""
        phrase_root = erc8499.phrase_root(SEED)
        device_root = erc8499.device_root(SEED)
        self.assertNotEqual(phrase_root, device_root)
        self.assertNotEqual(erc8499.stateless_key_seed(phrase_root), erc8499.stateless_key_seed(device_root))


if __name__ == "__main__":
    unittest.main()
