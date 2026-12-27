#!/usr/bin/env python3
"""The board's firmware in QEMU, driven over its serial port by the Python client (board_client.py): other data in the
partition and its erase, a setup, a key made for an enrolment, payments and messages signed with it, restarts and the
PIN, QEMU killed in the middle of a record and after it, and three wrong PINs.

Needs Espressif's QEMU (QEMU=...) and the test image: the firmware built with --features test-hooks, merged and padded
to 4 MB with the partition table (README.md). It works on a copy of the image. No device access.

The requests and the digests that the proofs must be of come from signer_requests.py, which shares no code with the
board; signatures are checked with upstream's reference signer.

usage: python3 -IB hardware/board-signer/tools/qemu_flows.py TEST_IMAGE [OUT_DIR]
"""
from pathlib import Path
import os
import socket
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from board_client import A_DONE, A_REPLY, SETUP, TEST_BUTTONS, Board, BoardError, TcpLink  # noqa: E402
from signer_requests import Wallet, holds, reply  # noqa: E402

QEMU = os.environ.get("QEMU", "qemu-system-xtensa")
OFFSET, SIZE = 0x110000, 0x2F0000
PIN, WRONG = [2, 0, 2, 6], [7, 7, 7, 7]
# making a key took minutes in QEMU with the earlier firmware
SLOW = 1800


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


def enter(b, digits):
    """Enters a PIN and returns the screen after it. Each digit starts at a random one, which the screen shows. To the
    right come the digits 0 to 9, then delete once there is a digit, and OK once there are four."""
    s = b.screen()
    for n, item in enumerate([*digits, "OK"]):
        shown = int(s[2].split("[")[1][0])
        steps = (11 if item == "OK" else item) - shown
        s = b.press("R" * (steps % (10 + (n >= 1) + (n >= 4))) + "B", SLOW)
    return s


def refused(code, call):
    try:
        call()
    except BoardError as e:
        assert e.code == code, e
    else:
        raise AssertionError("not refused")


def signatures(b):
    return b.status()["keys"][0]["signatures"]


def read(b):
    """Presses through a review to its last page; the titles of its pages."""
    titles = []
    while True:
        s = b.screen()
        titles.append(s[0].split(" [")[0])
        if s[-1].endswith("hold both: approve"):
            return titles
        b.press("B" if s[-1].endswith("hold both: go on") else "R")


def approve(b, request, app_random=None):
    """Sends a request, reads its pages and approves it: the reply's body and the pages' titles."""
    rid = b.request(request, app_random)
    titles = read(b)
    b.press("B", SLOW)
    f = b.wait(rid, SLOW)
    assert f.ty == A_REPLY, f
    while b.screen()[0] != "Winterlock":
        b.press("R")
    return reply(request, f.payload), titles


def main(image: Path, out: Path):
    data = image.read_bytes()
    if len(data) != OFFSET + SIZE:
        raise ValueError("expected a 4 MiB QEMU image")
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
        assert enter(b, PIN)[0] == "Winterlock"

    def cut(q, writes, request, app_random=None):
        """Approves a request with the firmware stopped after this many flash writes of it: nothing leaves."""
        b = q.board
        unlock(b)
        b.stall(writes)
        rid = b.request(request, app_random)
        read(b)
        b.send(TEST_BUTTONS, bytes([3]))
        q.wait_text("STALLED")
        assert b._take((rid,)) is None, "a reply left"

    # another firmware's data: two boots change nothing, a confirmed erase removes it
    for _ in range(2):
        with boot("other data") as b:
            assert b.press("RB")[0] == "Last warning"
            b.cancel()
            assert b.press("B")[0] == "Other data stored"
            refused(14, lambda: b.call(SETUP))
        assert partition() == bytes([0x3C]) * SIZE
    with boot("other data") as b:
        assert b.press("RBB", SLOW)[0] == "Erased"
        assert b.status()["state"] == "blank"
    assert partition()[24:] == b"\xff" * (SIZE - 24)
    print("other data: kept, then erased")

    # the wallet of the shared vectors; the plan and the manager's stamp are made up
    wallet, deadline = Wallet(), int(time.time()) + 3600
    enrol = wallet.enrol(deadline)
    with boot("blank") as b:
        refused(6, lambda: b.wait(b.request(enrol, bytes(range(32)))))
        rid = b.setup()
        b.press("RR")
        enter(b, PIN)
        assert enter(b, PIN)[0] == "Winterlock"
        assert b.wait(rid, SLOW).ty == A_DONE
        s = b.status()
        assert (s["state"], s["keys"], s["slots"]) == ("unlocked", [], 4), s
    # the power goes in the key's record: no key. Then after it, before the digest's: one key without a signature
    with boot("locked") as b:
        refused(5, lambda: b.wait(b.request(enrol, bytes(32))))
    q = boot("locked")
    with q:
        cut(q, 20, enrol, b"\1" * 32)
    with boot("locked") as b:
        assert b.status()["keys"] == []
    q = boot("locked")
    with q:
        cut(q, 42, enrol, b"\2" * 32)
    with boot("locked") as b:
        [key] = b.status()["keys"]
        assert key["signatures"] == 0
        unlock(b)
        body, titles = approve(b, enrol, b"\3" * 32)
        material, proof = body[:32], body[32:]
        assert titles[0] == "Same key again" and proof[:40].hex() == key["key"]
        assert holds(material, wallet.possession(material, deadline), proof)
        assert signatures(b) == 1
        print("enrolment: one key,", key["key"], b.memory())

    stamp = wallet.registration(material)
    to = b"\x11" * 20
    pay = [wallet.pay(stamp, to, 10**16, nonce=n) for n in range(4)]
    with boot("locked") as b:
        refused(5, lambda: b.wait(b.request(pay[0][0])))
        unlock(b)
        refused(10, lambda: b.wait(b.request(wallet.pay(bytes(31) + b"\1", to, 1)[0])))
        # a request that the computer gives up: nothing else is taken until a hold of both buttons on the board
        rid = b.request(pay[1][0])
        read(b)
        b.cancel()
        refused(9, lambda: b.wait(rid))
        for keys in ["", "R", "L"]:
            assert (b.press(keys) if keys else b.screen())[0] == "Cancelled"
            refused(4, lambda: b.wait(b.request(pay[0][0])))
        assert b.status()["busy"] and b.press("B")[0] == "Winterlock" and not b.status()["busy"]
        first, titles = approve(b, pay[0][0])
        assert titles == ["Send test ETH", "To", "From Safe", "Send it?"]
        assert holds(material, pay[0][1], first)
        assert (approve(b, pay[0][0])[0], signatures(b)) == (first, 2)
        for request, digest in [wallet.pay(stamp, to, 5, bytes(range(16)) * 990, 1, (60_000, 150_000, 1), b"\x22" * 20,
                                           "app.example.org"),
                                wallet.message(stamp, b"Sign in to example.org\nNonce: 4217", "example.org")]:
            assert holds(material, digest, approve(b, request)[0])
        assert signatures(b) == 4
        print("two payments and a message:", b.memory())

    # the power goes after a digest's record's header (it isn't recorded), then after the whole record (it is)
    for (request, digest), writes, recorded in [(pay[2], 1, 4), (pay[3], 2, 6)]:
        q = boot("locked")
        with q:
            cut(q, writes, request)
        with boot("locked") as b:
            assert signatures(b) == recorded
            unlock(b)
            assert holds(material, digest, approve(b, request)[0])
            assert signatures(b) == max(recorded, 5)
    print("cut in a record: free; cut after it: counted once")

    with boot("locked") as b:
        for title in ["Wrong PIN", "Wrong PIN", "Erased"]:
            assert enter(b, WRONG)[0] == title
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
