#!/usr/bin/env python3
"""Known answers of the board's USB link from the Python client (board_client.py), for host tests:
the two CRCs, a frame of every message type, the request payloads the client builds, answers as it parses them, and a
noisy stream with the frames and noise its reader finds. Deterministic: run it again and the file doesn't change.

usage: python3 -I hardware/board-signer/tools/frame_vectors.py   (writes logic/tests/vectors/frames.json)
"""
import binascii
import json
import os
import struct
import sys
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import board_client as bc  # noqa: E402

OUT = os.path.join(os.path.dirname(HERE), "logic", "tests", "vectors", "frames.json")


def det(label: str, n: int) -> bytes:
    """n deterministic bytes from a label (CRC-32 as a counter-mode stream: test data, not randomness)"""
    out = b""
    i = 0
    while len(out) < n:
        out += struct.pack(">I", zlib.crc32(f"{label}/{i}".encode()) & 0xFFFFFFFF)
        i += 1
    return out[:n]


def h(b: bytes) -> str:
    return b.hex()


def fake_link():
    """A Board whose sends are kept, not written: the payloads the client builds"""
    class Link:
        def __init__(self):
            self.sent = []

        def write(self, data):
            self.sent.append(data)

        def read(self):
            return b""

        def close(self):
            pass
    return Link()


def main():
    v = {"note": "from hardware/board-signer/tools/frame_vectors.py (the Python client, board_client.py)"}

    # --- checksums ---
    inputs = [b"", b"123456789", b"\xa5WLZ", det("crc", 61), det("crc-long", 1000)]
    v["crc"] = [{"data": h(d), "crc16": binascii.crc_hqx(d, 0xFFFF), "crc32": zlib.crc32(d) & 0xFFFFFFFF}
                for d in inputs]

    # --- frames ---
    key = det("key", bc.KEY_BYTES)
    status = (bytes([bc.LEVEL, 4]) + b"test" + struct.pack(">BBIIB", 2, 0, 10_524, 0x2F0000, 1)
              + key + struct.pack(">II", 2, 10_000))
    blank = bytes([bc.LEVEL, 4]) + b"test" + struct.pack(">BBIIB", 0, 0, 24, 0x2F0000, 0)
    screen = bytes([1, 10]) + b"Winterlock"
    error = b"unknown request type"
    frames = []
    for ty, ident, payload in [
        (bc.STATUS, 1, b""),
        (bc.SETUP, 5, det("setup", 32)),
        (bc.CANCEL, 0xFFFF, b""),
        (bc.TEST_BUTTONS, 0x1234, bytes([1, 2, 3, 3])),
        (bc.TEST_SCREEN, 2, b""),
        (bc.TEST_MEMORY, 3, b""),
        (bc.TEST_STALL, 4, struct.pack(">I", 1)),
        (bc.TEST_SIGN, 8, bytes([0]) + det("digest", 32)),
        (bc.A_DONE, 9, b""),
        (bc.A_STATUS, 6, status),
        (bc.EV_BOOTED, 0, blank),
        (bc.A_KEY, 5, bytes([0]) + key),
        (bc.A_ERROR, 7, bytes([1, len(error)]) + error),
        (bc.A_SCREEN, 300, screen),
        (bc.A_MEMORY, 301, det("memory", 32)),
        (0x55, 302, det("max", bc.MAX_PAYLOAD)),
    ]:
        frames.append({"type": ty, "id": ident, "payload": h(payload), "frame": h(bc.encode(ty, ident, payload))})
    v["frames"] = frames

    b = bc.Board(fake_link())
    requests = []
    app_random = det("setup", 32)
    for name, ty, payload, send in [("status", bc.STATUS, b"", lambda: b.send(bc.STATUS)),
                                    ("cancel", bc.CANCEL, b"", lambda: b.send(bc.CANCEL)),
                                    ("setup", bc.SETUP, app_random, lambda: b.setup(app_random))]:
        ident = send()
        requests.append({"name": name, "id": ident, "type": ty, "payload": h(payload), "frame": h(b.link.sent[-1])})
    v["requests"] = requests
    v["answers"] = {"status": {"payload": h(status), "parsed": b.parse_status(status)},
                    "blank": {"payload": h(blank), "parsed": b.parse_status(blank)},
                    "key": {"payload": h(bytes([0]) + key), "parsed": b.parse_key(bytes([0]) + key)},
                    "screen": {"payload": h(screen), "parsed": b.parse_screen(screen)}}

    good1 = bc.encode(bc.EV_BOOTED, 0, status)
    good2 = bc.encode(bc.A_STATUS, 40, status)
    good3 = bc.encode(bc.A_DONE, 41)
    bad = bytearray(bc.encode(bc.A_SCREEN, 42, screen))
    bad[20] ^= 1  # a damaged payload byte: the CRC-32 fails
    badhead = bytearray(bc.encode(bc.A_DONE, 43))
    badhead[11] ^= 0xFF  # a damaged header CRC
    inner = bc.encode(bc.A_DONE, 44)
    outer = bytearray(bc.encode(0x55, 45, bytes(40)))
    outer[bc.HEADER + 2:bc.HEADER + 2 + len(inner)] = inner  # a whole frame inside a damaged one
    boot = (b"ets Jun  8 2016 00:22:57\r\n\r\nrst:0x1 (POWERON_RESET),boot:0x13 (SPI_FAST_FLASH_BOOT)\r\n"
            b"configsip: 0, SPIWP:0xee\r\nload:0x3fff0030,len:7104\r\nentry 0x40080400\r\n\xa5W")
    stream = boot + good1 + bytes(bad) + b"I (31) boot: ESP-IDF\r\n" + bytes(badhead) + good2 + bytes(outer) + good3
    # cut where the reader must wait for more
    cuts = [len(boot) - 1, len(boot) + 5, len(boot) + len(good1) + 30, len(stream) - 3]
    d = bc.Deframer()
    found = []
    last = 0
    for c in cuts + [len(stream)]:
        d.push(stream[last:c])
        last = c
        while (f := d.next()) is not None:
            found.append({"type": f.ty, "id": f.id, "payload": h(f.payload)})
    v["stream"] = {"bytes": h(stream), "chunks": cuts, "frames": found, "noise": h(bytes(d.noise)),
                   "held": len(d.buf)}

    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w") as f:
        json.dump(v, f, indent=1)
        f.write("\n")
    print(f"wrote {OUT}: {len(frames)} frames, {len(requests)} requests, {len(found)} frames from the stream")


if __name__ == "__main__":
    main()
