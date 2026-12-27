#!/usr/bin/env python3
"""The board's firmware in QEMU, driven over its serial port by the Python client (board_client.py): other data in the
partition and its erase, a setup, restarts and the PIN, digests signed through the test build's TEST_SIGN, QEMU killed
in the middle of a digest's record and after it, and three wrong PINs.

Needs Espressif's QEMU (QEMU=...) and the test image: the firmware built with --features test-hooks, merged and padded
to 4 MB with the partition table (README.md). It works on a copy of the image. No device access.

Signatures are checked with upstream's reference signer (contracts/vendor/lean-sphincs/evm/sphincs.py).

usage: python3 -IB hardware/board-signer/tools/qemu_flows.py TEST_IMAGE [OUT_DIR]
"""
import importlib.util
from pathlib import Path
import os
import socket
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from board_client import A_KEY, A_TEST_PROOF, SETUP, Board, BoardError, TcpLink  # noqa: E402

SPHINCS = HERE.parents[2] / "contracts/vendor/lean-sphincs/evm/sphincs.py"
QEMU = os.environ.get("QEMU", "qemu-system-xtensa")
OFFSET, SIZE = 0x110000, 0x2F0000
PIN, WRONG = [2, 0, 2, 6], [7, 7, 7, 7]
# making a key took minutes in QEMU with the earlier firmware
SLOW = 1800


def reference():
    spec = importlib.util.spec_from_file_location("sphincs", SPHINCS)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Qemu:
    def __init__(self, image: Path, out: Path):
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        self.log = open(out / "serial.log", "ab")
        self.errors = open(out / "qemu.log", "ab")
        self.text = bytearray()
        self.proc = subprocess.Popen(
            [QEMU, "-nographic", "-machine", "esp32", "-drive", f"file={image},if=mtd,format=raw",
             "-serial", f"tcp:127.0.0.1:{port},server=on,wait=on", "-monitor", "none"],
            stdout=self.errors, stderr=self.errors)
        self.board = Board(TcpLink("127.0.0.1", port), log=self._noise)

    def _noise(self, b):
        self.text += b
        self.log.write(b)

    def wait_text(self, s: str, timeout=SLOW):
        end = time.time() + timeout
        while s.encode() not in self.text:
            if time.time() > end:
                raise TimeoutError(f"no {s!r} on the serial port")
            self.board._pump(0.2)

    def __enter__(self):
        return self.board

    def __exit__(self, *_):
        self.proc.kill()
        self.proc.wait()
        self.board.close()
        self.log.close()
        self.errors.close()


def pin(digits):
    return "".join("R" * d + "B" for d in digits) + "LB"


def refused(code, call):
    try:
        call()
    except BoardError as e:
        assert e.code == code, e
    else:
        raise AssertionError("not refused")


def signatures(b):
    return b.status()["keys"][0]["signatures"]


def main(image: Path, out: Path):
    data = image.read_bytes()
    if len(data) != OFFSET + SIZE:
        raise ValueError("expected a 4 MiB QEMU image")
    ref = reference()
    flash = out / "flash.bin"
    flash.write_bytes(data[:OFFSET] + bytes([0x3C]) * SIZE)

    def partition():
        return flash.read_bytes()[OFFSET:]

    def boot(state):
        q = Qemu(flash, out)
        s = q.board.wait_booted(300)
        assert s["test_hooks"] and s["state"] == state, s
        assert s == q.board.status()
        return q

    def unlock(b):
        assert b.press(pin(PIN), SLOW)[0] == "Winterlock"

    def sign(b, digest):
        rid = b.test_sign(0, digest)
        assert b.press("RB", SLOW)[0] == "Signed"
        f = b.wait(rid, SLOW)
        assert f.ty == A_TEST_PROOF and len(f.payload) == 6812
        pk, sig = f.payload[:40], f.payload[40:]
        assert pk.hex() == b.status()["keys"][0]["key"] and ref.verify(pk, digest + bytes(8), sig)
        return sig

    # another firmware's data: two boots change nothing, a confirmed erase removes it
    for _ in range(2):
        with boot("other data") as b:
            assert b.press("RB")[0] == "Last warning"
            b.cancel()
            assert b.press("B")[0] == "Other data stored"
            refused(14, lambda: b.call(SETUP, bytes(32)))
        assert partition() == bytes([0x3C]) * SIZE
    with boot("other data") as b:
        assert b.press("RBB", SLOW)[0] == "Erased"
        assert b.status()["state"] == "blank"
    assert partition()[24:] == b"\xff" * (SIZE - 24)
    print("other data: kept, then erased")

    with boot("blank") as b:
        rid = b.setup(bytes(range(32)))
        assert b.press("RR" + pin(PIN) + pin(PIN), SLOW)[0] == "Key check code"
        f = b.wait(rid, SLOW)
        assert f.ty == A_KEY
        key = b.parse_key(f.payload)["key"]
        assert b.press("RR")[0] == "Winterlock"
        s = b.status()
        assert (s["state"], [k["key"] for k in s["keys"]]) == ("unlocked", [key]), s
        print("setup:", key, b.memory())

    one, two, three = (bytes([n]) * 32 for n in (1, 2, 3))
    with boot("locked") as b:
        refused(5, lambda: b.wait(b.test_sign(0, one)))
        unlock(b)
        first = sign(b, one)
        assert (sign(b, one), signatures(b)) == (first, 1)
        print("signed:", b.memory())

    # the power goes after the record's header (the digest isn't recorded), then after the whole record (it is)
    for digest, writes, recorded in [(two, 1, 1), (three, 2, 3)]:
        q = boot("locked")
        with q as b:
            unlock(b)
            if digest == three:
                sign(b, two)
            b.stall(writes)
            rid = b.test_sign(0, digest)
            b.send(0x70, bytes([2, 3]))
            q.wait_text("STALLED")
            assert b._take((rid,)) is None, "no signature left"
        with boot("locked") as b:
            assert signatures(b) == recorded
            unlock(b)
            if digest == three:
                sign(b, three)
                assert signatures(b) == recorded, "its record was there"
    print("cut in a record: free; cut after it: counted once")

    with boot("locked") as b:
        for title in ["Wrong PIN", "Wrong PIN", "Erased"]:
            assert b.press(pin(WRONG), SLOW)[0] == title
            b.press("R")
        assert b.status()["state"] == "blank"
    assert partition()[24:] == b"\xff" * (SIZE - 24)
    print("three wrong PINs: erased")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        main(Path(sys.argv[1]), Path(sys.argv[2]))
    else:
        with tempfile.TemporaryDirectory() as tmp:
            main(Path(sys.argv[1]), Path(tmp))
