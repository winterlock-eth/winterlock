"""Reference key log and D6 index, retry and durability rules without a chain."""
import json
import os
import stat
import tempfile
import unittest
from unittest import mock

from winterlock_signer import erc8499, wots
from winterlock_signer.abi import b2h, read_file
from winterlock_signer.keylog import KeyLog, LogCorrupt, Refused, _chk, capacity, encode, head, key_index
from winterlock_signer.keccak import keccak256
from winterlock_signer.safe import SafeTx

CHAIN = 31337
SAFE = "0x5B81D3ce1Ca48be48F154D8AD060Cf9f883E86B2"
TO = "0x000000000000000000000000000000000000dEaD"


class Index(unittest.TestCase):
    def test_two_leaves_per_nonce(self):
        self.assertEqual(capacity(10), 512)
        self.assertEqual(key_index(9, 5, 1, 4), 9)
        for height in (1, 10, 40, 64):
            start = 5
            last = start + capacity(height) - 1
            self.assertEqual(key_index(start, start, 0, height), 0)
            self.assertEqual(key_index(last, start, 1, height), (1 << height) - 1)
            for outside in (start - 1, last + 1):
                with self.assertRaises(ValueError):
                    key_index(outside, start, 0, height)

    def test_reject_invalid_values(self):
        for bad in (0, 65, True, 2.5):
            with self.assertRaises(ValueError):
                capacity(bad)
        for bad in (-1, 2, 0.5):
            with self.assertRaises(ValueError):
                key_index(0, 0, bad, 2)
        for bad in (-1, 1 << 64, 0.5):
            with self.assertRaises(ValueError):
                key_index(bad, bad, 0, 1)


class KeyLogBasics(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.path = os.path.join(self.dir.name, "keylog.jsonl")
        self.tree = {"t": "tree", "chain": CHAIN, "safe": SAFE, "root": "0x" + "ab" * 24, "start": 5, "height": 4}

    def tearDown(self):
        self.dir.cleanup()

    def test_persists_and_reloads(self):
        log = KeyLog(self.path)
        log.append(self.tree)
        log.record_sign(CHAIN, SAFE, self.tree, 6, 0, "0x" + "11" * 32)
        log.close()
        self.assertEqual(stat.S_IMODE(os.stat(self.path).st_mode), 0o600)
        log = KeyLog(self.path)
        self.assertEqual(log.used(CHAIN, SAFE, self.tree["root"], 2)["hash"], "0x" + "11" * 32)
        log.close()

    def test_one_hash_per_key(self):
        log = KeyLog(self.path)
        log.record_sign(CHAIN, SAFE, self.tree, 6, 0, "0x" + "11" * 32)
        log.record_sign(CHAIN, SAFE, self.tree, 6, 0, "0x" + "11" * 32)  # the same hash again: allowed
        with self.assertRaises(Refused):
            log.record_sign(CHAIN, SAFE, self.tree, 6, 0, "0x" + "22" * 32)
        self.assertEqual(len(log.signs()), 1)
        log.close()

    def test_hex_spelling_cannot_free_a_used_leaf(self):
        log = KeyLog(self.path)
        self.addCleanup(log.close)
        digest = "0x" + "ef" * 32
        first = log.record_sign(CHAIN, SAFE, self.tree, 6, 0, digest)
        alternate = dict(self.tree, root=self.tree["root"][2:].upper())
        self.assertEqual(log.pick_slot(CHAIN, SAFE.lower(), alternate, 6, digest.upper()), (0, True))
        with self.assertRaises(Refused):
            log.record_sign(CHAIN, SAFE[2:], alternate, 6, 0, "0x" + "23" * 32)
        # Reopening must detect the same duplicate even if both checksums are intact.
        log.close()
        duplicate = dict(first, root=alternate["root"])
        duplicate["chk"] = _chk(duplicate)
        with open(self.path, "ab") as f:
            f.write(encode(duplicate) + b"\n")
        with self.assertRaises(LogCorrupt):
            KeyLog(self.path)

    def test_slots(self):
        log = KeyLog(self.path)
        h1, h2, h3 = ("0x" + c * 32 for c in ("11", "22", "33"))
        self.assertEqual(log.pick_slot(CHAIN, SAFE, self.tree, 6, h1), (0, False))
        log.record_sign(CHAIN, SAFE, self.tree, 6, 0, h1)
        self.assertEqual(log.pick_slot(CHAIN, SAFE, self.tree, 6, h1), (0, True))
        self.assertEqual(log.pick_slot(CHAIN, SAFE, self.tree, 6, h2), (1, False))
        log.record_sign(CHAIN, SAFE, self.tree, 6, 1, h2)
        self.assertEqual(log.pick_slot(CHAIN, SAFE, self.tree, 6, h2), (1, True))
        with self.assertRaises(Refused):
            log.pick_slot(CHAIN, SAFE, self.tree, 6, h3)
        # other nonces, trees, Safes and chains are independent
        self.assertEqual(log.pick_slot(CHAIN, SAFE, self.tree, 7, h3), (0, False))
        self.assertEqual(log.pick_slot(CHAIN, SAFE, dict(self.tree, root="0x" + "cd" * 24), 6, h3), (0, False))
        self.assertEqual(log.pick_slot(1, SAFE, self.tree, 6, h3), (0, False))
        with self.assertRaises(ValueError):
            log.pick_slot(CHAIN, SAFE, self.tree, 4, h3)  # before the tree's start
        with self.assertRaises(ValueError):
            log.pick_slot(CHAIN, SAFE, self.tree, 13, h3)  # past its 8 nonces
        log.close()

    def test_a_key_recorded_twice_refuses(self):
        # as a failed fsync could once leave it: the same key with two hashes, or with one hash twice
        for second in ("0x" + "22" * 32, "0x" + "11" * 32):
            lines = []
            for h in ("0x" + "11" * 32, second):
                rec = {"t": "sign", "chain": CHAIN, "safe": SAFE, "root": self.tree["root"], "start": 5, "nonce": 6,
                       "slot": 0, "key": 2, "hash": h, "at": "2026-12-09T00:00:00Z"}
                rec["chk"] = _chk(rec)
                lines.append(encode(rec) + b"\n")
            with open(self.path, "wb") as f:
                f.write(b"".join(lines))
            with self.assertRaises(LogCorrupt):
                KeyLog(self.path)

    def test_a_failed_write_stops_the_log(self):
        h1, h2 = "0x" + "11" * 32, "0x" + "22" * 32
        log = KeyLog(self.path)
        log.append(self.tree)
        # the line reaches the file, its fsync fails
        with mock.patch("winterlock_signer.keylog.os.fsync", side_effect=OSError(5, "Input/output error")):
            with self.assertRaises(OSError):
                log.record_sign(CHAIN, SAFE, self.tree, 6, 0, h1)
        self.assertIsNone(log.used(CHAIN, SAFE, self.tree["root"], 2))
        # the same open log records nothing more: not another hash with that key, nor anything else
        for slot, h in ((0, h2), (1, h2), (0, h1)):
            with self.assertRaises(Refused):
                log.record_sign(CHAIN, SAFE, self.tree, 6, slot, h)
        with self.assertRaises(Refused):
            log.append(self.tree)
        log.close()
        # opened again, it has the line: h1 keeps key 2, h2 gets the nonce's other key
        log = KeyLog(self.path)
        self.assertEqual(log.pick_slot(CHAIN, SAFE, self.tree, 6, h1), (0, True))
        self.assertEqual(log.pick_slot(CHAIN, SAFE, self.tree, 6, h2), (1, False))
        log.record_sign(CHAIN, SAFE, self.tree, 6, 1, h2)
        log.close()
        reader = KeyLog(self.path, lock=False)
        self.addCleanup(reader.close)
        self.assertEqual(len(reader.signs()), 2)
        with self.assertRaises(Refused):
            reader.record_sign(CHAIN, SAFE, self.tree, 7, 0, h1)

    def test_torn_tail_is_cut(self):
        log = KeyLog(self.path)
        log.record_sign(CHAIN, SAFE, self.tree, 6, 0, "0x" + "11" * 32)
        log.close()
        with open(self.path, "ab") as f:
            f.write(b'{"t":"sign","chain":')
        log = KeyLog(self.path)
        self.assertEqual(len(log.records), 1)
        self.assertTrue(log.warnings)
        log.record_sign(CHAIN, SAFE, self.tree, 7, 0, "0x" + "22" * 32)
        log.close()
        log = KeyLog(self.path)
        self.addCleanup(log.close)
        self.assertEqual(len(log.records), 2)

    def test_corruption_refuses(self):
        log = KeyLog(self.path)
        log.record_sign(CHAIN, SAFE, self.tree, 6, 0, "0x" + "11" * 32)
        log.close()
        rec = json.loads(read_file(self.path))
        rec["hash"] = "0x" + "22" * 32  # edited: the checksum no longer matches
        with open(self.path, "w") as f:
            f.write(json.dumps(rec) + "\n")
        with self.assertRaises(LogCorrupt):
            KeyLog(self.path)

    def test_lock(self):
        a = KeyLog(self.path)
        with self.assertRaises(Refused):
            KeyLog(self.path)
        a.close()
        KeyLog(self.path).close()

    def test_safe_tx_retry_and_replacement_after_restart(self):
        secret = keccak256(b"test tree")
        tree = wots.Tree.create(123, secret, 4)
        rec = dict(self.tree, root=b2h(tree.root))
        nonce = rec["start"] + 2
        digest = SafeTx(to=TO, value=1, nonce=nonce).hash(CHAIN, SAFE)
        log = KeyLog(self.path)
        self.addCleanup(log.close)
        self.assertEqual(log.pick_slot(CHAIN, SAFE, rec, nonce, b2h(digest)), (0, False))
        use = log.record_sign(CHAIN, SAFE, rec, nonce, 0, b2h(digest))
        self.assertEqual(use["key"], 4)
        committed = head(log.records)
        log.close()

        # A crash after the append cannot free this leaf for a different transaction.
        log = KeyLog(self.path)
        self.addCleanup(log.close)
        self.assertEqual(head(log.records), committed)
        self.assertEqual(log.pick_slot(CHAIN, SAFE, rec, nonce, b2h(digest)), (0, True))
        retry = log.record_sign(CHAIN, SAFE, rec, nonce, 0, b2h(digest))
        self.assertEqual(retry, use)
        self.assertEqual(len(log.signs()), 1)
        index = retry["key"]
        signature = wots.sign(tree.seed, secret, index, digest, wots.Prf.SIGNER)
        self.assertEqual(wots.verify_root(tree.seed, index, digest, signature, tree.path(index)), tree.root)

        replacement = b2h(SafeTx(to=SAFE, nonce=nonce).hash(CHAIN, SAFE))
        with self.assertRaises(Refused):
            log.record_sign(CHAIN, SAFE, rec, nonce, 0, replacement)
        self.assertEqual(log.pick_slot(CHAIN, SAFE, rec, nonce, replacement), (1, False))
        self.assertEqual(log.record_sign(CHAIN, SAFE, rec, nonce, 1, replacement)["key"], 5)
        self.assertNotEqual(head(log.records), committed)
        third = b2h(SafeTx(to=TO, value=2, nonce=nonce).hash(CHAIN, SAFE))
        with self.assertRaises(Refused):
            log.pick_slot(CHAIN, SAFE, rec, nonce, third)
        self.assertEqual(len(log.signs()), 2)

    def test_distinct_instances_have_independent_roots(self):
        device = erc8499.device_root(keccak256(b"test device"))
        context = keccak256(b"test placement")
        # Fixed test inputs stand in for independent random instance salts.
        secrets = [erc8499.tree_secret_seed(device, context, bytes([i]) * 32, 2) for i in (1, 2)]
        self.assertNotEqual(secrets[0], secrets[1])
        a, b = [wots.Tree.create(123, secret, 2) for secret in secrets]
        self.assertNotEqual(a.root, b.root)


if __name__ == "__main__":
    unittest.main()
