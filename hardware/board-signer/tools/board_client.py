#!/usr/bin/env python3
"""The board's link in Python (PROTOCOL.md): status, setup, the signer's requests, cancel, and what
only a test build takes. The command line only connects to a local QEMU process.
"""
import binascii
import socket
import struct
import sys
import time
import zlib

MAGIC = b"\xa5WLZ"
VERSION = 1
HEADER = 12
MAX_PAYLOAD = 16 * 1024

LEVEL = 8

STATUS, SETUP, CANCEL, SIGN, ENROL = 0x01, 0x02, 0x08, 0x10, 0x11
TEST_BUTTONS, TEST_SCREEN, TEST_MEMORY, TEST_STALL = 0x70, 0x71, 0x72, 0x73
A_STATUS, A_DONE, A_ERROR, A_REPLY = 0x81, 0x88, 0x8F, 0x90
EV_BOOTED, A_SCREEN, A_MEMORY = 0xA0, 0xF0, 0xF1
# the kind of a signer request that asks for a new key
NEW_KEY = 0x09

CODES = {1: "unknown type", 2: "bad payload", 3: "bad version", 4: "busy", 5: "locked", 6: "not set up",
         7: "already set up", 8: "rejected", 9: "cancelled", 10: "refused", 11: "storage failed", 12: "storage full",
         13: "damaged", 14: "other data"}
STATES = {0: "blank", 1: "locked", 2: "unlocked", 3: "damaged", 4: "other data", 5: "erase failed"}
KEY_BYTES = 40
BUTTONS = {"L": 1, "R": 2, "B": 3}


def encode(ty: int, ident: int, payload: bytes = b"") -> bytes:
    if len(payload) > MAX_PAYLOAD:
        raise ValueError("payload too long")
    head = struct.pack(">BBHH", VERSION, ty, ident, len(payload))
    hcrc = binascii.crc_hqx(head, 0xFFFF)
    body = head + struct.pack(">H", hcrc) + payload
    return MAGIC + body + struct.pack(">I", zlib.crc32(body) & 0xFFFFFFFF)


class Frame:
    def __init__(self, version, ty, ident, payload):
        self.version, self.ty, self.id, self.payload = version, ty, ident, payload

    def __repr__(self):
        return f"Frame(type={self.ty:#04x}, id={self.id}, {len(self.payload)} bytes)"


class Deframer:
    """Frames out of a byte stream that also carries the bootloader's text and, in test builds, log lines. Whatever
    isn't a checked frame is kept in `noise`."""

    def __init__(self):
        self.buf = bytearray()
        self.noise = bytearray()

    def push(self, data: bytes):
        self.buf += data

    def _skip(self, n):
        self.noise += self.buf[:n]
        del self.buf[:n]

    def next(self):
        while True:
            i = self.buf.find(MAGIC)
            if i < 0:
                keep = next((k for k in (3, 2, 1) if self.buf.endswith(MAGIC[:k])), 0)
                self._skip(len(self.buf) - keep)
                return None
            self._skip(i)
            if len(self.buf) < HEADER:
                return None
            version, ty, ident, n, hcrc = struct.unpack(">BBHHH", self.buf[4:12])
            if binascii.crc_hqx(bytes(self.buf[4:10]), 0xFFFF) != hcrc or n > MAX_PAYLOAD:
                self._skip(1)
                continue
            if len(self.buf) < HEADER + n + 4:
                return None
            (crc,) = struct.unpack(">I", self.buf[HEADER + n:HEADER + n + 4])
            if zlib.crc32(bytes(self.buf[4:HEADER + n])) & 0xFFFFFFFF != crc:
                self._skip(1)
                continue
            f = Frame(version, ty, ident, bytes(self.buf[HEADER:HEADER + n]))
            del self.buf[:HEADER + n + 4]
            return f

    def stalled(self):
        if self.buf.startswith(MAGIC):
            self._skip(1)


class TcpLink:
    def __init__(self, host, port, connect_timeout=30):
        deadline = time.time() + connect_timeout
        while True:
            try:
                self.sock = socket.create_connection((host, port), timeout=5)
                break
            except OSError:
                if time.time() > deadline:
                    raise
                time.sleep(0.1)
        self.sock.settimeout(0.05)

    def write(self, data: bytes):
        self.sock.sendall(data)

    def read(self) -> bytes:
        try:
            d = self.sock.recv(65536)
            if d == b"":
                raise ConnectionError("the board's link closed")
            return d
        except socket.timeout:
            return b""

    def close(self):
        self.sock.close()


class SerialLink:
    def __init__(self, device, baud=115200):
        import serial  # pyserial
        # DTR and RTS low: the board's auto-reset circuit doesn't restart it or enter the bootloader
        self.port = serial.Serial(device, baud, timeout=0.05, dsrdtr=False, rtscts=False)
        self.port.dtr = False
        self.port.rts = False

    def write(self, data: bytes):
        self.port.write(data)
        self.port.flush()

    def read(self) -> bytes:
        return self.port.read(4096)

    def close(self):
        self.port.close()


class BoardError(Exception):
    def __init__(self, code, text):
        super().__init__(f"{CODES.get(code, code)}: {text}")
        self.code, self.text = code, text


def _text(b: bytes, at: int):
    if at >= len(b) or at + 1 + b[at] > len(b):
        raise ValueError("truncated text")
    n = b[at]
    return b[at + 1:at + 1 + n].decode(), at + 1 + n


class Board:
    def __init__(self, link, log=None):
        self.link = link
        self.d = Deframer()
        self.frames = []  # received and not yet taken
        self.events = []
        self.next_id = 1
        self.log = log
        self.dropped = set()  # ids of short requests asked again: their late answers are dropped

    def close(self):
        self.link.close()

    # --- the link ---

    def _pump(self, timeout):
        """Reads for up to `timeout` seconds, or until at least one frame came."""
        end = time.time() + timeout
        quiet_since = time.time()
        while True:
            data = self.link.read()
            if data:
                self.d.push(data)
                quiet_since = time.time()
            elif self.d.buf and time.time() - quiet_since > 0.5:
                self.d.stalled()
            got = False
            while (f := self.d.next()) is not None:
                if f.version != VERSION:
                    raise ValueError("unsupported frame version")
                if f.ty == EV_BOOTED:
                    self.events.append(f)
                elif f.id in self.dropped:
                    self.dropped.discard(f.id)
                else:
                    self.frames.append(f)
                got = True
            if self.log and self.d.noise:
                self.log(bytes(self.d.noise))
                self.d.noise.clear()
            if got or time.time() > end:
                return

    def send(self, ty: int, payload: bytes = b"") -> int:
        ident = self.next_id
        self.next_id = self.next_id % 0xFFFF + 1
        self.link.write(encode(ty, ident, payload))
        return ident

    def _take(self, idents):
        """The answer to one of `idents`, if it came (raised if it is an error)."""
        for f in self.frames:
            if f.id in idents:
                self.frames.remove(f)
                if f.ty == A_ERROR:
                    code = f.payload[0]
                    text, _ = _text(f.payload, 1)
                    raise BoardError(code, text)
                return f
        return None

    def wait(self, ident: int, timeout=60.0) -> Frame:
        end = time.time() + timeout
        while True:
            if (f := self._take((ident,))) is not None:
                return f
            left = end - time.time()
            if left <= 0:
                raise TimeoutError(f"no answer to request {ident} in {timeout} s")
            self._pump(min(left, 0.5))

    def call(self, ty, payload=b"", timeout=60.0) -> Frame:
        return self.wait(self.send(ty, payload), timeout)

    def short(self, ty, payload=b"", timeout=60.0, every=4.0) -> Frame:
        """A request that only reads, or cancels, so asking again is safe: asked again with a new id
        after `every` seconds without an answer, and at once after BOOTED, until `timeout`. Opening
        the serial port restarts most boards (their auto-reset circuit), so the first request can go
        out while the board boots and be lost (the first wired board, 2026-11-15); the app's client
        asks again too."""
        end = time.time() + timeout
        idents = []
        while True:
            idents.append(self.send(ty, payload))
            booted = len(self.events)
            again = min(end, time.time() + every)
            while True:
                if (f := self._take(idents)) is not None:
                    self.dropped.update(i for i in idents if i != f.id)
                    return f
                now = time.time()
                if now >= end:
                    self.dropped.update(idents)
                    raise TimeoutError(f"no answer to request {idents[-1]} in {timeout} s (asked {len(idents)} times)")
                if now >= again or len(self.events) > booted:
                    break
                self._pump(min(again - now, 0.5))

    def wait_booted(self, timeout=60.0):
        end = time.time() + timeout
        while not self.events:
            if time.time() > end:
                raise TimeoutError("the board didn't say it started")
            self._pump(0.5)
        return self.parse_status(self.events.pop(0).payload)

    # --- requests ---

    @staticmethod
    def parse_status(p: bytes) -> dict:
        if len(p) < 3 or p[0] != LEVEL:
            raise ValueError(f"expected protocol level {LEVEL}")
        version, at = _text(p, 1)
        if len(p) < at + 12:
            raise ValueError("malformed status")
        state, busy, used, size, slots, n = struct.unpack(">BBIIBB", p[at:at + 12])
        at += 12
        if state not in STATES or busy > 1 or n > slots or len(p) != at + n * (KEY_BYTES + 8):
            raise ValueError("malformed status")
        keys = []
        for i in range(n):
            k = p[at + i * (KEY_BYTES + 8):][:KEY_BYTES + 8]
            count, limit = struct.unpack(">II", k[KEY_BYTES:])
            keys.append({"key": k[:KEY_BYTES].hex(), "signatures": count, "limit": limit})
        return {"protocol": LEVEL, "version": version, "state": STATES[state], "busy": bool(busy), "used": used,
                "size": size, "slots": slots, "keys": keys, "test_hooks": version.startswith("WINTERLOCK-TEST-HOOKS ")}

    def status(self) -> dict:
        frame = self.short(STATUS)
        if frame.ty != A_STATUS:
            raise ValueError("expected status")
        return self.parse_status(frame.payload)

    def setup(self) -> int:
        """Starts a setup and returns its id: the answer (A_DONE) comes once the user has chosen a PIN."""
        return self.send(SETUP)

    def request(self, request: bytes, app_random: bytes = None) -> int:
        """Sends a signer request (docs/signer-protocol.md) and returns its id: the answer (A_REPLY) comes once the
        user has approved it. A request for a new key takes 32 random bytes along, and no other does. Refuses what the
        board can't take."""
        if len(request) > MAX_PAYLOAD:
            raise ValueError(f"a request for a board has at most {MAX_PAYLOAD} bytes, this one {len(request)}")
        if (request[4:5] == bytes([NEW_KEY])) != (app_random is not None):
            raise ValueError("32 random bytes go with a request for a new key, and only with one")
        if app_random is None:
            return self.send(SIGN, request)
        if len(app_random) != 32:
            raise ValueError("32 random bytes")
        return self.send(ENROL, app_random + request)

    def cancel(self):
        return self.short(CANCEL)

    # --- test builds only ---

    @staticmethod
    def parse_screen(p: bytes) -> list:
        n, at, out = p[0], 1, []
        for _ in range(n):
            s, at = _text(p, at)
            out.append(s)
        return out

    def press(self, events: str, timeout=60.0) -> list:
        """Presses L, R and B (both held), as if on the board; the screen after them."""
        payload = bytes(BUTTONS[c] for c in events)
        return self.parse_screen(self.call(TEST_BUTTONS, payload, timeout).payload)

    def screen(self) -> list:
        return self.parse_screen(self.call(TEST_SCREEN).payload)

    def memory(self) -> dict:
        v = struct.unpack(">8I", self.call(TEST_MEMORY).payload)
        keys = ["heap_peak", "heap_size", "heap_now", "stack0_peak", "stack0_size", "stack1_peak", "stack1_size",
                "second_core_jobs"]
        return dict(zip(keys, v))

    def stall(self, after_writes: int):
        """The firmware stops right after its n-th flash write or erase from now (then kill QEMU)."""
        self.call(TEST_STALL, struct.pack(">I", after_writes))


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--port", type=int, required=True, help="local QEMU serial port")
    ap.add_argument("command", choices=["status", "screen", "press", "memory"])
    ap.add_argument("args", nargs="*")
    a = ap.parse_args(argv)
    b = Board(TcpLink("127.0.0.1", a.port))
    try:
        status = b.status()
        if a.command == "status":
            print(status)
        elif not status["test_hooks"]:
            ap.error("requires a test build")
        elif a.command == "screen":
            print("\n".join(b.screen()))
        elif a.command == "press":
            print("\n".join(b.press("".join(a.args))))
        elif a.command == "memory":
            print(b.memory())
    finally:
        b.close()


if __name__ == "__main__":
    main(sys.argv[1:])
