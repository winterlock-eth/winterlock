"""Python reference for Winterlock's direct ERC-8499 test vectors.

A 24-word BIP-39 phrase (no passphrase) and a device's 32 random bytes take
different paths to HBKD roots. The caller chooses the derivation version and
supplies the 32-byte placement context and fresh instance salt for each D6 tree.
The application labels and key types below use account 0. No address or signing
policy is implied by a derived key. Never restore a one-time tree from a phrase.
"""
from . import hbkd, leansphincs, wots

KEY_TYPE = "winterlock.eth/leanSPHINCS-keccak/b10"
TREE_KEY_TYPE = "winterlock.eth/wots-d6-keccak/tree-h"  # + the height in decimal
GAS_LABEL = "winterlock.eth/gas"
ACCOUNT = 0
STATELESS_B = 10
SEED_LEN = 32

_SECP256K1_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

assert leansphincs.DEFAULT_B == STATELESS_B


def phrase_root(seed: bytes) -> bytes:
    """The root of a recovery phrase, from its seed (the phrase's BIP-39 entropy): PBKDF2 over the 24 words, no
    passphrase, then HKDF-Extract"""
    return hbkd.winterlock_root(seed, "")


def device_root(random_bytes: bytes) -> bytes:
    """A device's random root from the 32 random bytes it keeps"""
    if len(random_bytes) != 32:
        raise ValueError("a device's random input is 32 bytes")
    return hbkd.root(random_bytes)


def stateless_key_seed(root: bytes) -> bytes:
    """The leanSphincs seed of the root's stateless key: the member key of a phrase root, the device key of a device
    root"""
    return hbkd.stateless_seed(root, KEY_TYPE, SEED_LEN, ACCOUNT)


def stateless_key(root: bytes) -> leansphincs.Key:
    return leansphincs.Key(stateless_key_seed(root), STATELESS_B)


def tree_key_type(height: int) -> str:
    if type(height) is not int or not 1 <= height <= wots.MAX_HEIGHT:
        raise ValueError(f"a tree is 1 to {wots.MAX_HEIGHT} high")
    return f"{TREE_KEY_TYPE}{height}"


def tree_secret_seed(root: bytes, context: bytes, salt: bytes, height: int) -> bytes:
    """Derive a D6 test tree's secret seed from its context and instance salt."""
    return hbkd.stateful_seed(root, tree_key_type(height), SEED_LEN, context, salt, ACCOUNT)


def gas_key(root: bytes) -> bytes:
    """The gas account's private key of a phrase root"""
    key = hbkd.app_secret(root, GAS_LABEL, SEED_LEN, ACCOUNT)
    if not 1 <= int.from_bytes(key, "big") < _SECP256K1_N:
        raise ValueError("the gas key isn't a secp256k1 private key")
    return key
