"""Check the WOTS and leanSphincs primitives against the Solidity reference signers."""
import json
import os
import unittest

from winterlock_signer import leansphincs, wots
from winterlock_signer.abi import h2b

with open(os.path.join(os.path.dirname(__file__), "vectors", "solidity.json")) as _f:
    V = json.load(_f)
TEST = wots.Prf.TEST


class WotsAgainstSolidity(unittest.TestCase):
    def test_leaves(self):
        self.assertEqual(len(V["wots"]["leaf"]), 3)
        for x in V["wots"]["leaf"]:
            self.assertEqual(wots.leaf(int(x["seed"], 16), h2b(x["skSeed"]), x["keyIndex"], TEST)[:24],
                             h2b(x["leaf"])[:24])

    def test_signatures(self):
        self.assertEqual(len(V["wots"]["sign"]), 4)
        for x in V["wots"]["sign"]:
            sig = wots.sign(int(x["seed"], 16), h2b(x["skSeed"]), x["keyIndex"], h2b(x["message"]), TEST)
            self.assertEqual(sig, h2b(x["sig"]))
            self.assertEqual(len(sig), wots.SIG_BYTES)

    def test_trees_and_paths(self):
        self.assertEqual(len(V["wots"]["tree"]), 4)
        for x in V["wots"]["tree"]:
            t = wots.Tree.create(int(x["seed"], 16), h2b(x["skSeed"]), x["height"], x["k"], TEST, workers=1)
            self.assertEqual(t.root, h2b(x["root"])[:24])
            self.assertEqual(t.path(x["index"]), h2b(x["path"]))


class StatelessAgainstSolidity(unittest.TestCase):
    def test_keys_and_signatures(self):
        self.assertEqual([(x["b"], len(x["signatures"])) for x in V["stateless"]], [(10, 2), (10, 2), (8, 1)])
        for x in V["stateless"]:
            k = leansphincs.Key(h2b(x["seed"]), x["b"], workers=1)
            self.assertEqual(k.public_key, h2b(x["publicKey"]))
            for s in x["signatures"]:
                self.assertEqual(k.sign(h2b(s["message"])), h2b(s["sig"]))


if __name__ == "__main__":
    unittest.main()
