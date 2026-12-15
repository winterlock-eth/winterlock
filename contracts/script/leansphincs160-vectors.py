#!/usr/bin/env python3
"""Test vectors for LeanSphincs160Profile (contracts/src/flat/LeanSphincs160Profile.sol), the experimental
adapter for Ethereum's leanSPHINCS reference verifier, 20-byte parameter set ("leanSPHINCS:160-v1").

Every key and signature this script makes comes from upstream's Python reference signer, vendored unchanged at
contracts/vendor/lean-sphincs/evm/sphincs.py (ethereum/lean-sphincs at COMMIT). Seeds and digests are public
test values. Never use these keys for anything but tests.

Run from anywhere, with -I so that Python loads nothing from the current directory:

    python3 -I contracts/script/leansphincs160-vectors.py adapter
        writes test/fixtures/leansphincs-160-adapter.json: signatures of `digest || 8 zero bytes`, the message
        form of the adapter, and one signature of a message with a non-zero tail, which the adapter must refuse
    python3 -I contracts/script/leansphincs160-vectors.py rehearsal [LABEL=0xDIGEST ...]
        writes test/fixtures/leansphincs-160-rehearsal.json: the public key of the rehearsal's device and its
        signatures of the digests that test/flat/LeanSphincs160.t.sol computes for its local Safe payment. A
        LABEL=0xDIGEST adds a signature or replaces the one of that label, and the others are signed again as they
        are. The test prints the arguments it needs when a digest differs from the file's.
    python3 -I contracts/script/leansphincs160-vectors.py upstream TEST_20 TEST_18
        writes test/fixtures/leansphincs-160-upstream.json from two downloaded copies of upstream's generated
        evm/test/LeanSphincs.t.sol: at COMMIT (the ten valid vectors of the 20-byte set) and at COMMIT_18 (one valid
        vector of the older 18-byte set, which the adapter must refuse). The script checks both files' SHA-256.
    python3 -I contracts/script/leansphincs160-vectors.py check
        makes the adapter and rehearsal vectors again and compares them with the files: signing is deterministic

The reference signer's own Keccak is slow (minutes per key). With pycryptodome installed the script uses its
Keccak-256 instead, as upstream's evm/gen.py does, after checking that the two agree.
"""

import hashlib
import importlib.util
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SIGNER = os.path.join(HERE, "..", "vendor", "lean-sphincs", "evm", "sphincs.py")
FIXTURES = os.path.join(HERE, "..", "test", "fixtures")

UPSTREAM = "https://github.com/ethereum/lean-sphincs"
COMMIT = "27c690a43fef4df2077002ab50bbbd0fd5c79f49"
COMMIT_18 = "e03316dff00781c6e11a9ddaba15d3f6b63a87d5"
SIGNER_SHA256 = "b80cd4b8a990767db7bfa9fcf3c1fdc6f36070d5d39475e4860624407c115fa6"
TEST_20_SHA256 = "b2164bb9356582df576a12c7a04f98b29e17da8577120bf967eeec28b377abc5"
TEST_18_SHA256 = "99dcd73810fea1e872decee78fec5b56ed32525eda7f4eb3f33c34e5305abcb7"

LABEL = b"winterlock.eth test only: leanSPHINCS:160-v1 "


def sha256_of(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def load_signer():
    """Upstream's reference signer, loaded by path. The file has no imports and does no input or output."""
    if sha256_of(SIGNER) != SIGNER_SHA256:
        raise SystemExit("contracts/vendor/lean-sphincs/evm/sphincs.py is not upstream's file at " + COMMIT)
    sys.dont_write_bytecode = True  # no __pycache__ next to the vendored file
    spec = importlib.util.spec_from_file_location("lean_sphincs_reference", SIGNER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert (module.N, module.MSG_LEN, module.SIG, module.CONTEXT) == (20, 40, 6772, b"leanSPHINCS:160-v1")
    try:
        from Crypto.Hash import keccak
    except ImportError:
        print("pycryptodome is missing: using the reference signer's own Keccak, minutes per key", file=sys.stderr)
        return module
    fast = lambda data: keccak.new(digest_bits=256, data=data).digest()
    shake = lambda data, length: hashlib.shake_256(data).digest(length)
    for size in (0, 1, 62, 135, 136, 137, 272, 400):
        data = bytes(i % 251 for i in range(size))
        assert fast(data) == module.keccak256(data) and shake(data, 300) == module.shake256(data, 300)
    # the signer's functions look these two names up at every call
    module.keccak256, module.shake256 = fast, shake
    return module


def test_value(label):
    return hashlib.sha256(LABEL + label.encode()).digest()


def h(data):
    return "0x" + data.hex()


def word(data):
    """Bytes at the start of a 32-byte word."""
    return h(data.ljust(32, bytes(1)))


class Keys:
    def __init__(self, signer):
        self.signer, self.made = signer, {}

    def get(self, label):
        if label not in self.made:
            seed = test_value("key " + label)
            self.made[label] = (seed, *self.signer.keygen(seed, self.signer.STANDARD))
        return self.made[label]

    def sign(self, label, message):
        seed, pk, sk = self.get(label)
        sig = self.signer.sign(sk, message)
        if sig is None or not self.signer.verify(pk, message, sig):
            raise SystemExit("the reference signer made no valid signature")
        return seed, pk, sig


def header(text):
    return {
        "description": text,
        "scheme": "leanSPHINCS:160-v1",
        "upstream": UPSTREAM,
        "commit": COMMIT,
        "signer": "evm/sphincs.py, SHA-256 " + SIGNER_SHA256 + ", signing profile STANDARD (b = 10)",
    }


def adapter(signer):
    keys = Keys(signer)
    cases = [
        ("key 0, digest 0", "0", test_value("digest 0")),
        ("key 1, digest 1", "1", test_value("digest 1")),
        ("key 1, digest of 32 zero bytes", "1", bytes(32)),
        ("key 1, digest of 32 bytes 0xff", "1", bytes([255]) * 32),
    ]
    out = header("Signatures of digest || 8 zero bytes, the 40-byte message LeanSphincs160Profile verifies. "
                 "Made by contracts/script/leansphincs160-vectors.py with upstream's reference signer. "
                 "pk is PK.seed || PK.root. Public test seeds: never use these keys.")
    out["vectors"] = []
    for label, key, digest in cases:
        seed, pk, sig = keys.sign(key, digest + bytes(8))
        out["vectors"].append({"label": label, "seed": h(seed), "pk": h(pk), "digest": h(digest), "sig": h(sig)})
    # the same digest as vector 0 under the same key, followed by a tail that is not zero: valid for the
    # verifier, not for the adapter
    digest, tail = test_value("digest 0"), bytes.fromhex("0000000000000001")
    seed, pk, sig = keys.sign("0", digest + tail)
    out["tail"] = [{"label": "key 0, digest 0, tail 0x0000000000000001", "seed": h(seed), "pk": h(pk),
                    "m0": h(digest), "m1": word(tail), "sig": h(sig)}]
    return out


def rehearsal(signer, digests):
    keys = Keys(signer)
    out = header("Signatures of the digests test/flat/LeanSphincs160.t.sol computes for its local Safe payment "
                 "(proof of possession, then the payment approval), each as digest || 8 zero bytes. The digests "
                 "depend on the test's addresses and chain: when they change, the test prints the new ones and "
                 "contracts/script/leansphincs160-vectors.py signs them. Public test seed: never use this key.")
    seed, pk, _ = keys.get("rehearsal device")
    out["seed"], out["pk"], out["signatures"] = h(seed), h(pk), []
    for label, digest in sorted(digests.items()):
        _, _, sig = keys.sign("rehearsal device", digest + bytes(8))
        out["signatures"].append({"label": label, "digest": h(digest), "sig": h(sig)})
    return out


CHECK = re.compile(r'check\("(\w+)", (0x[0-9a-f]{64}), (0x[0-9a-f]{64}), (0x[0-9a-f]{64}), (0x[0-9a-f]{64}),\s*'
                   r'hex"([0-9a-f]*)"\);')


def valid_vectors(path, expected):
    if sha256_of(path) != expected:
        raise SystemExit(path + " is not upstream's generated test file")
    found = CHECK.findall(open(path).read())
    return [{"label": label, "P": P, "root": root, "m0": m0, "m1": m1, "sig": "0x" + sig}
            for label, P, root, m0, m1, sig in found]


def upstream(signer, test_20, test_18):
    vectors = valid_vectors(test_20, TEST_20_SHA256)
    assert len(vectors) == 10
    for v in vectors:
        raw = {k: bytes.fromhex(v[k][2:]) for k in ("P", "root", "m0", "m1", "sig")}
        assert not any(raw["P"][20:]) and not any(raw["root"][20:]) and not any(raw["m1"][8:])
        assert signer.verify(raw["P"][:20] + raw["root"][:20], raw["m0"] + raw["m1"][:8], raw["sig"])
    old = valid_vectors(test_18, TEST_18_SHA256)[0]
    assert len(old["sig"]) == 2 + 2 * 5646 and old["P"].endswith("00" * 14) and old["root"].endswith("00" * 14)
    return {
        "description": "The valid vectors of upstream's generated Foundry test evm/test/LeanSphincs.t.sol, copied "
                       "by contracts/script/leansphincs160-vectors.py. P, root, m0 and m1 are the words of "
                       "verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig). The messages are any "
                       "40 bytes: m1 is not zero, so these do not have the adapter's message form.",
        "scheme": "leanSPHINCS:160-v1",
        "upstream": UPSTREAM,
        "commit": COMMIT,
        "source": "evm/test/LeanSphincs.t.sol, SHA-256 " + TEST_20_SHA256,
        "vectors": vectors,
        "eighteen": {
            "description": "One valid vector of the older 18-byte parameter set (public key 36 bytes, message 36 "
                           "bytes, signature 5,646 bytes), which EIP-8141 pinned on 14 December 2026. "
                           "LeanSphincs160Profile must refuse it.",
            "commit": COMMIT_18,
            "source": "evm/test/LeanSphincs.t.sol, SHA-256 " + TEST_18_SHA256,
            **old,
        },
    }


def path_of(name):
    return os.path.join(FIXTURES, "leansphincs-160-" + name + ".json")


def write(name, value):
    open(path_of(name), "w").write(json.dumps(value, indent=1) + "\n")
    print("wrote", os.path.relpath(path_of(name), os.path.join(HERE, "..")))


def recorded_digests():
    if not os.path.exists(path_of("rehearsal")):
        return {}
    return {s["label"]: bytes.fromhex(s["digest"][2:]) for s in json.load(open(path_of("rehearsal")))["signatures"]}


def main(args):
    if not args or args[0] not in ("adapter", "rehearsal", "upstream", "check"):
        raise SystemExit(__doc__)
    signer = load_signer()
    if args[0] == "adapter" and len(args) == 1:
        write("adapter", adapter(signer))
    elif args[0] == "rehearsal":
        digests = recorded_digests()
        for item in args[1:]:
            label, _, value = item.rpartition("=")
            if not label or not re.fullmatch(r"0x[0-9a-fA-F]{64}", value):
                raise SystemExit("expected LABEL=0x followed by 64 hexadecimal digits, got " + item)
            digests[label] = bytes.fromhex(value[2:])
        write("rehearsal", rehearsal(signer, digests))
    elif args[0] == "upstream" and len(args) == 3:
        write("upstream", upstream(signer, args[1], args[2]))
    elif args[0] == "check" and len(args) == 1:
        made = {"adapter": adapter(signer), "rehearsal": rehearsal(signer, recorded_digests())}
        stale = [name for name, value in made.items() if json.load(open(path_of(name))) != value]
        if stale:
            raise SystemExit("stale fixtures: " + ", ".join(stale))
        print("the adapter and rehearsal fixtures are what the reference signer makes")
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
