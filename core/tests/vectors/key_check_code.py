#!/usr/bin/env python3
"""Writes key_check_code.json: the check codes of key materials (core/src/leansphincs160.rs, check_code), made without
the core. The hash is the Keccak-256 of upstream's reference signer (contracts/vendor/lean-sphincs/evm/sphincs.py), the
words are read from the core's list.

usage: python3 -IB core/tests/vectors/key_check_code.py
"""
import importlib.util
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
spec = importlib.util.spec_from_file_location("sphincs", ROOT / "contracts/vendor/lean-sphincs/evm/sphincs.py")
sphincs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sphincs)
keccak256 = sphincs.keccak256
WORDS = re.findall(r'"([a-z]+)"', (ROOT / "core/src/wordlist.rs").read_text())
assert len(WORDS) == 2048 and keccak256(b"").hex().startswith("c5d2460186f7233c")

# the public key of 32 zero bytes of entropy (core/tests/slip28.rs), and materials of no key
ZERO = "c285e3b706252a6dc552f27363c3f22480ac3d5d1006ffed64e9401431b441f118845176b7afd8c5"
cases = [("a device's key of 32 zero bytes", keccak256(bytes.fromhex(ZERO)), ZERO),
         ("32 zero bytes", bytes(32), None), ("32 bytes of 0xff", b"\xff" * 32, None), ("0 to 31", bytes(range(32)), None)]
cases += [(f"keccak256 of the byte {i}", keccak256(bytes([i])), None) for i in range(8)]
out = []
for name, material, key in cases:
    bits = int.from_bytes(keccak256(b"winterlock.key-check.v1" + material), "big")
    words = [WORDS[bits >> 256 - 11 * (i + 1) & 2047] for i in range(8)]
    out.append({"name": name, **({"publicKey": key} if key else {}), "material": material.hex(), "words": " ".join(words)})
(HERE / "key_check_code.json").write_text(json.dumps({"note": "from core/tests/vectors/key_check_code.py", "cases": out}, indent=1) + "\n")
