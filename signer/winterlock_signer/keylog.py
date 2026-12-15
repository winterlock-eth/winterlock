"""Append-only reference log of D6 one-time key uses (core/src/keylog.rs).

Each Safe nonce has two leaves. A retry of the same hash uses the same leaf.
A different hash needs the second leaf. Further versions are refused. Callers
must persist the use with record_sign before computing a signature.

A checksum covers each JSON line. A torn final line can be dropped because a
failed append must never release a signature. A failed write stops new appends
until reopen, and repeated use records for one key invalidate the log. This
file alone cannot detect a rollback or a copy. Never restore a used tree.
"""

import fcntl
import json
import os
import time

from .abi import h2b
from .keccak import keccak256

SLOTS = 2


def capacity(height: int) -> int:
    """Nonces covered by a binary tree with two leaves per nonce.

    The index arithmetic supports 64 levels. Individual profiles can use less.
    """
    if type(height) is not int or not 1 <= height <= 64:
        raise ValueError("tree height must be 1 to 64")
    return 1 << (height - 1)


def key_index(nonce: int, start: int, slot: int, height: int) -> int:
    """Map a Safe nonce and slot to a leaf, rejecting indices outside the tree."""
    if type(slot) is not int or not 0 <= slot < SLOTS:
        raise ValueError("slot must be 0 or 1")
    if any(type(n) is not int or not 0 <= n < 1 << 64 for n in (nonce, start)):
        raise ValueError("nonce and start must be unsigned 64-bit integers")
    count = capacity(height)
    if not start <= nonce < start + count:
        raise ValueError(f"nonce {nonce} is outside the tree (nonces {start} to {start + count - 1})")
    return (nonce - start) * SLOTS + slot


class Refused(Exception):
    """The requested key use or log operation was refused."""


class LogCorrupt(Exception):
    pass


def _chk(rec: dict) -> str:
    body = json.dumps({k: v for k, v in rec.items() if k != "chk"}, sort_keys=True, separators=(",", ":"))
    return keccak256(body.encode()).hex()[:16]


def encode(rec: dict) -> bytes:
    """A record's line in the log, without the newline"""
    return json.dumps(rec, sort_keys=True, separators=(",", ":")).encode()


def head(records: list) -> str:
    """A commitment to a sequence of records (their lines, in order)"""
    return "0x" + keccak256(b"".join(encode(r) + b"\n" for r in records)).hex()


def _now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


class KeyLog:
    def __init__(self, path: str, lock=True):
        self.path = path
        self.records = []
        self.warnings = []
        new = not os.path.exists(path)
        fd = os.open(path, os.O_RDWR | os.O_CREAT | os.O_APPEND, 0o600)
        self._f = os.fdopen(fd, "r+b", buffering=0)
        self.locked = lock
        self.broken = None  # a reason: a write failed, so the log takes no more records until it is opened again
        if lock:
            try:
                fcntl.flock(self._f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                self._f.close()
                raise Refused("another signer process holds the key log; wait for it to finish") from None
        if new:
            _fsync_dir(os.path.dirname(os.path.abspath(path)))
        try:
            self._load()
        except BaseException:
            self.close()
            raise

    def close(self):
        if self._f:
            self._f.close()
            self._f = None

    def _load(self):
        self._f.seek(0)
        raw = self._f.read()
        if raw and not raw.endswith(b"\n"):
            cut = raw.rfind(b"\n") + 1
            self.warnings.append(f"key log: a torn last record ({len(raw) - cut} bytes) left by an interrupted "
                                 "write; its signature was never released" + (", cut off" if self.locked else ""))
            if self.locked:
                os.ftruncate(self._f.fileno(), cut)
                os.fsync(self._f.fileno())
            raw = raw[:cut]
        for n, line in enumerate(raw.split(b"\n")[:-1], 1):
            try:
                rec = json.loads(line)
            except ValueError:
                raise LogCorrupt(f"key log line {n} is not JSON: refusing to sign until it is repaired") from None
            if rec.get("chk") != _chk(rec):
                raise LogCorrupt(f"key log line {n} fails its checksum: refusing to sign until it is repaired")
            self.records.append(rec)
        first = {}
        for n, rec in enumerate(self.records, 1):
            if rec.get("t") != "sign":
                continue
            k = (rec["chain"], h2b(rec["safe"]), h2b(rec["root"]), rec["key"])
            if k in first:
                raise LogCorrupt(f"key log line {n}: one-time key {rec['key']} of tree {rec['root']} is recorded "
                                 f"twice (line {first[k]} too): refusing to sign until it is repaired")
            first[k] = n

    def append(self, rec: dict) -> dict:
        if not self.locked:
            raise Refused("the key log is open read-only")
        if self.broken:
            raise Refused(self.broken)
        rec = dict(rec)
        rec.setdefault("at", _now())
        rec["chk"] = _chk(rec)
        line = encode(rec) + b"\n"
        view = memoryview(line)
        try:
            while view:
                view = view[self._f.write(view):]
            os.fsync(self._f.fileno())
        except BaseException as e:
            self.broken = (f"a key log write failed ({e}); nothing more is recorded or signed until the signer starts "
                           "again")
            raise
        self.records.append(rec)
        return rec

    # --- queries ---

    def signs(self, chain=None, safe=None, root=None) -> list:
        return [r for r in self.records if r["t"] == "sign" and (chain is None or r["chain"] == chain)
                and (safe is None or h2b(r["safe"]) == h2b(safe)) and (root is None or h2b(r["root"]) == h2b(root))]

    def used(self, chain: int, safe: str, root: str, key: int):
        for r in self.signs(chain, safe, root):
            if r["key"] == key:
                return r
        return None

    def pick_slot(self, chain: int, safe: str, tree: dict, nonce: int, hash_hex: str):
        """(slot, already_signed) for signing `hash_hex` at `nonce` with `tree`, or Refused"""
        by_slot = {}
        for slot in range(SLOTS):
            k = key_index(nonce, tree["start"], slot, tree["height"])
            r = self.used(chain, safe, tree["root"], k)
            if r:
                if h2b(r["hash"]) == h2b(hash_hex):
                    return slot, True
                by_slot[slot] = r["hash"]
        for slot in range(SLOTS):
            if slot not in by_slot:
                return slot, False
        raise Refused(f"both keys for nonce {nonce} are used (your first signed {by_slot[0]}, your second "
                      f"{by_slot[1]}): you can't sign a third version at nonce {nonce}")

    def record_sign(self, chain: int, safe: str, tree: dict, nonce: int, slot: int, hash_hex: str) -> dict:
        """Checks the key and records its use, fsynced, before the caller computes or releases the signature"""
        k = key_index(nonce, tree["start"], slot, tree["height"])
        prior = self.used(chain, safe, tree["root"], k)
        if prior:
            if h2b(prior["hash"]) != h2b(hash_hex):
                raise Refused(f"one-time key {k} (nonce {nonce}, slot {slot}) already signed {prior['hash']}; signing "
                              f"{hash_hex} with it would reuse it")
            return prior
        return self.append({"t": "sign", "chain": chain, "safe": safe, "root": tree["root"], "start": tree["start"],
                            "nonce": nonce, "slot": slot, "key": k, "hash": hash_hex})


def _fsync_dir(d: str):
    fd = os.open(d, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
