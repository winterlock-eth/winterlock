#!/usr/bin/env python3
"""Known answers for the core's experimental leanSPHINCS:160-v1 signer (core/src/leansphincs160.rs) from upstream's
Python reference signer, which the core must match byte for byte.

Every key and signature here comes from the reference signer, vendored unchanged at
contracts/vendor/lean-sphincs/evm/sphincs.py (ethereum/lean-sphincs at COMMIT, tag v0.2). Upstream is under audit
and may change. Every input is a fixed public test value: no randomness, so a file only changes when the reference
signer does. Never use these keys for anything but tests.

Run from anywhere, with -I so that Python loads nothing from the current directory:

    python3 -I signer/tools/leansphincs160_vectors.py standard [OUT_DIR]
        writes leansphincs160.json: five keys of the standard profile (b = 10), among them the seeds of 32 zero
        bytes and of 32 bytes 0xff, and four signatures of each. About a minute with pycryptodome.
    python3 -I signer/tools/leansphincs160_vectors.py automated [OUT_DIR]
        writes leansphincs160_automated.json: one key of the automated profile (b = 20) and two signatures. The
        key is 2^20 one-time keys: about two hours with pycryptodome and about 1 GB of memory.

OUT_DIR is core/tests/vectors unless given. To compare with the files in the repository, write to a temporary
directory and `cmp`.

For each key a file holds the seed, the public key (PK.seed || PK.root), the keccak256 of each level of the kept
part of the top tree (level 0, its 2^b leaves, first), and the surrogates. For each signature it holds the message,
the full signature, and what this script reads from the two: the index of the hypertree leaf, the FORS indices, the
number of randomizers tried and the three WOTS+C counters.

The reference signer's own Keccak is slow. With pycryptodome installed the script uses its Keccak-256 and hashlib's
SHAKE256 instead, after checking that they agree with the reference signer's.
"""

import hashlib
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
SIGNER = os.path.join(ROOT, "contracts", "vendor", "lean-sphincs", "evm", "sphincs.py")

UPSTREAM = "https://github.com/ethereum/lean-sphincs"
COMMIT = "395169fc92c7c378aa7f39ef9c06af38a2ace67c"
SIGNER_SHA256 = "d6fab46e5a78d1fffe5c4c21644849a7136e82b73b13c361567d2594a171f27e"

LABEL = b"winterlock.eth test only: leanSPHINCS:160-v1 core vector "
# The reference signer's own check signs this message with the seed of 32 zero bytes and prints this public key.
SELF_TEST_PK = "7738fcd7f59fb18e3bbc9fd651c118d08f24fa60061fe4e5792cf79cf3fd4b17397b1206a7a180c2"


def load_signer():
    """Upstream's reference signer, loaded by path. The file has no imports and does no input or output."""
    if hashlib.sha256(open(SIGNER, "rb").read()).hexdigest() != SIGNER_SHA256:
        raise SystemExit("contracts/vendor/lean-sphincs/evm/sphincs.py is not upstream's file at " + COMMIT)
    sys.dont_write_bytecode = True  # no __pycache__ next to the vendored file
    spec = importlib.util.spec_from_file_location("lean_sphincs_reference", SIGNER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert (module.N, module.MSG_LEN, module.SIG, module.CONTEXT) == (20, 40, 6772, b"leanSPHINCS:160-v1")
    assert (module.STANDARD, module.AUTOMATED, module.LAYERS) == (10, 20, (5, 5, 20))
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


def value(label, size):
    """A public test value of `size` bytes."""
    return hashlib.shake_256(LABEL + label.encode()).digest(size)


def h(data):
    return "0x" + data.hex()


def key_entry(signer, b, label, seed, messages):
    pk, sk = signer.keygen(seed, b)
    _, P, prf, root, _, kept, surrogates = sk
    assert pk == P + root and len(kept) == b + 1 and len(surrogates) == signer.LAYERS[2] - b
    at = signer.N + signer.K * (signer.A + 1) * signer.N    # where the first layer's signature starts
    signatures = []
    for name, m in messages:
        sig = signer.sign(sk, m)
        if sig is None or not signer.verify(pk, m, sig):
            raise SystemExit("the reference signer made no valid signature")
        R = sig[:signer.N]
        index, indices = signer.digest(R, P, root, m)
        r0 = int.from_bytes(signer.keccak256(prf + P + signer.FRAME + m)[:signer.N], "big")
        counters, offset = [], at
        for height in signer.LAYERS:
            counters.append(int.from_bytes(sig[offset:offset + 4], "big"))
            offset += 4 + signer.V * signer.N + height * signer.N
        assert offset == signer.SIG
        signatures.append({
            "label": name, "message": h(m), "index": index, "fors_indices": indices,
            "tries": (int.from_bytes(R, "big") - r0) % 2**(8 * signer.N) + 1, "counters": counters, "sig": h(sig),
        })
    return {
        "label": label, "seed": h(seed), "pk": h(pk),
        "kept": [h(signer.keccak256(b"".join(level))) for level in kept],
        "surrogates": h(b"".join(surrogates)),
        "signatures": signatures,
    }


def document(signer, profile, b, keys):
    return {
        "description": "Keys and signatures of upstream's Python reference signer for the core's experimental "
                       "leanSPHINCS:160-v1 signer (core/src/leansphincs160.rs), which must make the same bytes. "
                       "Made by signer/tools/leansphincs160_vectors.py. Public test seeds: never use these keys.",
        "scheme": signer.CONTEXT.decode(),
        "upstream": UPSTREAM,
        "commit": COMMIT,
        "signer": "evm/sphincs.py, SHA-256 " + SIGNER_SHA256,
        "reproduce": "python3 -I signer/tools/leansphincs160_vectors.py " + profile,
        "pk": "PK.seed || PK.root, 20 bytes each",
        "kept": "keccak256 of each level of the kept part of the top tree, its nodes one after the other: "
                "level 0 (the 2^b leaves) first, the root of the kept part last",
        "tries": "computed here from the randomizer: R = R_0 + (tries - 1) modulo 2^160",
        "counters": "the WOTS+C counters of the three layers, bottom layer first, read from the signature",
        "profile": profile,
        "b": b,
        "keys": keys,
    }


def standard(signer):
    seeds = [("seed of 32 zero bytes", bytes(32)), ("seed of 32 bytes 0xff", bytes([255]) * 32)]
    seeds += [(f"seed {i}", value(f"seed {i}", 32)) for i in range(2, 5)]
    keys = []
    for i, (label, seed) in enumerate(seeds):
        messages = [(f"message {i}.{j}", value(f"message {i}.{j}", 40)) for j in range(3)]
        if i == 0:
            messages[0] = ("the reference signer's own check: bytes 0 to 39", bytes(range(40)))
            messages[1] = ("40 zero bytes", bytes(40))
            messages[2] = ("40 bytes 0xff", bytes([255]) * 40)
        if i == 1:
            messages[0] = ("40 zero bytes", bytes(40))
            messages[1] = ("40 bytes 0xff", bytes([255]) * 40)
        # the member's form: a 32-byte digest, then eight zero bytes
        messages.append((f"digest {i} || 8 zero bytes", value(f"digest {i}", 32) + bytes(8)))
        keys.append(key_entry(signer, signer.STANDARD, label, seed, messages))
        print(f"key {i}: {len(messages)} signatures", file=sys.stderr)
    assert keys[0]["pk"] == "0x" + SELF_TEST_PK
    return document(signer, "standard", signer.STANDARD, keys)


def automated(signer):
    messages = [(f"automated message {j}", value(f"automated message {j}", 40)) for j in range(2)]
    key = key_entry(signer, signer.AUTOMATED, "automated seed 0", value("automated seed 0", 32), messages)
    # every leaf of the top tree is kept: the first randomizer is taken
    assert all(s["tries"] == 1 for s in key["signatures"]) and key["surrogates"] == "0x"
    return document(signer, "automated", signer.AUTOMATED, [key])


def main(args):
    names = {"standard": (standard, "leansphincs160.json"), "automated": (automated, "leansphincs160_automated.json")}
    if not args or args[0] not in names or len(args) > 2:
        raise SystemExit(__doc__)
    make, name = names[args[0]]
    out_dir = args[1] if len(args) == 2 else os.path.join(ROOT, "core", "tests", "vectors")
    doc = make(load_signer())
    path = os.path.join(out_dir, name)
    with open(path, "w") as f:
        json.dump(doc, f, indent=1)
        f.write("\n")
    n = sum(len(key["signatures"]) for key in doc["keys"])
    print(f"wrote {path}: {len(doc['keys'])} keys, {n} signatures")


if __name__ == "__main__":
    main(sys.argv[1:])
