#!/usr/bin/env python3
"""Test vectors for LeanSphincs160Profile (contracts/src/flat/LeanSphincs160Profile.sol), the experimental
adapter for Ethereum's standalone leanSPHINCS verifier, 20-byte parameter set ("leanSPHINCS:160-v1").

Every key and signature this script makes comes from upstream's Python reference signer, vendored unchanged at
contracts/vendor/lean-sphincs/evm/sphincs.py (ethereum/lean-sphincs at COMMIT, tag v0.2). Seeds and digests are
public test values. Never use these keys for anything but tests.

Run from anywhere, with -I so that Python loads nothing from the current directory:

    python3 -I contracts/script/leansphincs160-vectors.py adapter
        writes test/fixtures/leansphincs-160-adapter.json: signatures of `digest || 8 zero bytes`, the message
        form of the adapter, and one signature of a message with a non-zero tail, which the adapter must refuse
    python3 -I contracts/script/leansphincs160-vectors.py rehearsal [LABEL=0xDIGEST[,NAME=0xBYTES ...] ...]
        writes test/fixtures/leansphincs-160-rehearsal.json: the public keys of the rehearsal's device and manager
        and their signatures of the digests that test/flat/LeanSphincs160.t.sol computes for its local Safes. A
        label starts with the key's name: `device/...` or `manager/...`. A LABEL=0xDIGEST adds a signature or
        replaces the one of that label, and the others are signed again as they are. The test prints the
        arguments it needs when a digest differs from the file's.
        For a statement of the member the test also names what the digest is made of, as NAME=0xBYTES after the
        digest. The script does not read these bytes: it keeps them in the entry (INPUTS below).
    python3 -I contracts/script/leansphincs160-vectors.py exit [LABEL=0xDIGEST ...]
        writes test/fixtures/leansphincs-160-exit.json in the same way for test/flat/LeanSphincs160Exit.t.sol: the
        public key of that test's device and its signatures. Every label starts with `device/`.
    python3 -I contracts/script/leansphincs160-vectors.py upstream TEST_20 TEST_18
        writes test/fixtures/leansphincs-160-upstream.json from two copies of upstream's generated
        evm/test/LeanSphincs.t.sol: at COMMIT (the ten valid vectors of the 20-byte set) and at COMMIT_18 (one valid
        vector of the older 18-byte set, which the adapter must refuse). The script checks both files' SHA-256.
    python3 -I contracts/script/leansphincs160-vectors.py check
        makes the adapter, rehearsal and exit vectors again and compares them with the files: signing is
        deterministic

The reference signer's own Keccak is slow (minutes per key). With pycryptodome installed the script uses its
Keccak-256 and hashlib's SHAKE256 instead, after checking that they agree with the reference signer's.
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
COMMIT = "395169fc92c7c378aa7f39ef9c06af38a2ace67c"
COMMIT_18 = "e03316dff00781c6e11a9ddaba15d3f6b63a87d5"
SIGNER_SHA256 = "d6fab46e5a78d1fffe5c4c21644849a7136e82b73b13c361567d2594a171f27e"
TEST_20_SHA256 = "ed1b4a00c1a1e1b97aae2e8757c9e2a2cc478b469844baf2b54a3390cc2f3b8a"
TEST_18_SHA256 = "99dcd73810fea1e872decee78fec5b56ed32525eda7f4eb3f33c34e5305abcb7"

LABEL = b"winterlock.eth test only: leanSPHINCS:160-v1 "
# What the Forge tests record next to a digest of the member, so that the core's signer can make the digest and
# the proof again from the same inputs (core/tests/flat_owner_160.rs).
INPUTS = (
    " An entry of a statement of the member also records what its digest is made of. context is abi.encode(chain, "
    "member, plan hash, the signer's row, the signer's stamp). A management statement has op (one byte) and body "
    "(its static ABI tuple, the deadline last). An approval has safe (20 bytes), tx (the Safe transaction's "
    "fields: to, value, operation as one byte, safeTxGas, baseGas, gasPrice, gasToken, refundReceiver, nonce, "
    "data) and head (the 416 bytes of the Safe's contract signature before the proof: row, selector, the ten "
    "SafeTx words and the proof's length). An entry without them is a signature of a Safe transaction hash itself."
)
# The fixtures of signed digests: for each, the names of its keys and what the signatures are of.
SIGNED = {
    "rehearsal": (
        ("device", "manager"),
        "Signatures of the digests test/flat/LeanSphincs160.t.sol computes for its local Safes (proofs of "
        "possession, payment approvals, a manager's statements, and under safe-hash a Safe transaction "
        "hash itself, which the member must refuse), each as digest || 8 zero bytes.",
    ),
    "exit": (
        ("device",),
        "Signatures of the digests test/flat/LeanSphincs160Exit.t.sol computes for its local Safes, each as "
        "digest || 8 zero bytes. One key signs a member's digests (a proof of possession, the approval of a "
        "payment, the approval of the swapOwner call that replaces the member by Safe's LeanSphincsSigner for "
        "the same public key, and an approval that comes too late) and, under device/payment, a Safe "
        "transaction hash itself, which that signer takes.",
    ),
}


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
                    "message": h(digest + tail), "sig": h(sig)}]
    return out


def signed(signer, name, entries):
    names, what = SIGNED[name]
    keys = Keys(signer)
    out = header(what + " A label starts with the name of the key that signs. The digests depend on the test's "
                 "addresses, chain and deadlines: when they change, the test prints the new ones and "
                 "contracts/script/leansphincs160-vectors.py signs them. Public test seeds: never use these keys."
                 + INPUTS)
    out["keys"] = {}
    for key in names:
        seed, pk, _ = keys.get(name + " " + key)
        out["keys"][key] = {"seed": h(seed), "pk": h(pk)}
    out["signatures"] = []
    for label, (digest, inputs) in sorted(entries.items()):
        _, _, sig = keys.sign(name + " " + key_of(name, label), digest + bytes(8))
        out["signatures"].append({"label": label, "digest": h(digest), **inputs, "sig": h(sig)})
    return out


def key_of(name, label):
    key = label.split("/")[0]
    if key not in SIGNED[name][0]:
        raise SystemExit("a label starts with " + "/ or ".join(SIGNED[name][0]) + "/, got " + label)
    return key


# evm/test/LeanSphincs.t.sol at COMMIT: check("label", hex"pk", hex"message", hex"sig"), and for the first vector a
# function that returns the three.
CHECK_20 = re.compile(r'check\("(\w+)", hex"([0-9a-f]*)", hex"([0-9a-f]*)",\s*hex"([0-9a-f]*)"\);')
FIRST_20 = re.compile(r'function pythonKey0_0\(\)[^{]*\{\s*pk = hex"([0-9a-f]*)";\s*message = hex"([0-9a-f]*)";\s*'
                      r'sig = hex"([0-9a-f]*)";\s*\}')
# The same file at COMMIT_18: check("label", P, root, m0, m1, hex"sig") with each value alone in a word.
CHECK_18 = re.compile(r'check\("(\w+)", (0x[0-9a-f]{64}), (0x[0-9a-f]{64}), (0x[0-9a-f]{64}), (0x[0-9a-f]{64}),\s*'
                      r'hex"([0-9a-f]*)"\);')


def read_test(path, expected):
    if sha256_of(path) != expected:
        raise SystemExit(path + " is not upstream's generated test file")
    return open(path).read()


def upstream(signer, test_20, test_18):
    text = read_test(test_20, TEST_20_SHA256)
    first = FIRST_20.search(text)
    assert first and 'check("python_key0_0", pk, message, sig);' in text
    found = [("python_key0_0", *first.groups())] + CHECK_20.findall(text)
    vectors = [{"label": label, "pk": "0x" + pk, "message": "0x" + message, "sig": "0x" + sig}
               for label, pk, message, sig in found]
    assert len(vectors) == 10 and len({v["label"] for v in vectors}) == 10
    for v in vectors:
        raw = {k: bytes.fromhex(v[k][2:]) for k in ("pk", "message", "sig")}
        assert (len(raw["pk"]), len(raw["message"]), len(raw["sig"])) == (40, 40, 6772)
        assert signer.verify(raw["pk"], raw["message"], raw["sig"])
    label, P, root, m0, m1, sig = CHECK_18.findall(read_test(test_18, TEST_18_SHA256))[0]
    assert len(sig) == 2 * 5646 and P.endswith("00" * 14) and root.endswith("00" * 14) and m1.endswith("00" * 28)
    return {
        "description": "The valid vectors of upstream's generated Foundry test evm/test/LeanSphincs.t.sol, copied "
                       "by contracts/script/leansphincs160-vectors.py. pk, message and sig are the arguments of "
                       "verify(bytes pk, bytes message, bytes sig). The messages are any 40 bytes: their last "
                       "eight bytes are not zero, so these do not have the adapter's message form.",
        "scheme": "leanSPHINCS:160-v1",
        "upstream": UPSTREAM,
        "commit": COMMIT,
        "source": "evm/test/LeanSphincs.t.sol, SHA-256 " + TEST_20_SHA256,
        "vectors": vectors,
        "eighteen": {
            "description": "One valid vector of the older 18-byte parameter set (public key 36 bytes, message 36 "
                           "bytes, signature 5,646 bytes), which upstream used until 14 December 2026. "
                           "LeanSphincs160Profile must refuse it.",
            "commit": COMMIT_18,
            "source": "evm/test/LeanSphincs.t.sol, SHA-256 " + TEST_18_SHA256,
            "label": label,
            "pk": "0x" + P[2:38] + root[2:38],
            "message": "0x" + m0[2:] + m1[2:10],
            "sig": "0x" + sig,
        },
    }


def path_of(name):
    return os.path.join(FIXTURES, "leansphincs-160-" + name + ".json")


def write(name, value):
    open(path_of(name), "w").write(json.dumps(value, indent=1) + "\n")
    print("wrote", os.path.relpath(path_of(name), os.path.join(HERE, "..")))


# An entry's own names. Every other name is an input that the test recorded.
FIXED = ("label", "digest", "sig")


def recorded(name):
    """The file's entries: for each label its digest and the inputs recorded with it."""
    if not os.path.exists(path_of(name)):
        return {}
    return {s["label"]: (bytes.fromhex(s["digest"][2:]), {k: v for k, v in s.items() if k not in FIXED})
            for s in json.load(open(path_of(name)))["signatures"]}


def entry(name, item):
    """LABEL=0xDIGEST[,NAME=0xBYTES ...] as a label, its digest and its inputs."""
    first, *rest = item.split(",")
    label, _, value = first.rpartition("=")
    if not label or not re.fullmatch(r"0x[0-9a-fA-F]{64}", value):
        raise SystemExit("expected LABEL=0x followed by 64 hexadecimal digits, got " + first)
    key_of(name, label)
    inputs = {}
    for field in rest:
        match = re.fullmatch(r"([a-z]+)=(0x(?:[0-9a-f]{2})*)", field)
        if not match or match[1] in FIXED or match[1] in inputs:
            raise SystemExit("expected NAME=0x followed by bytes in lower case, got " + field[:80])
        inputs[match[1]] = match[2]
    return label, (bytes.fromhex(value[2:]), inputs)


def main(args):
    if not args or args[0] not in ("adapter", *SIGNED, "upstream", "check"):
        raise SystemExit(__doc__)
    signer = load_signer()
    if args[0] == "adapter" and len(args) == 1:
        write("adapter", adapter(signer))
    elif args[0] in SIGNED:
        entries = recorded(args[0])
        entries.update(entry(args[0], item) for item in args[1:])
        write(args[0], signed(signer, args[0], entries))
    elif args[0] == "upstream" and len(args) == 3:
        write("upstream", upstream(signer, args[1], args[2]))
    elif args[0] == "check" and len(args) == 1:
        made = {"adapter": adapter(signer)}
        for name in SIGNED:
            made[name] = signed(signer, name, recorded(name))
        stale = [name for name, value in made.items() if json.load(open(path_of(name))) != value]
        if stale:
            raise SystemExit("stale fixtures: " + ", ".join(stale))
        print("the adapter, rehearsal and exit fixtures are what the reference signer makes")
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
