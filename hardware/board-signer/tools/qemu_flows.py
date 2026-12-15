#!/usr/bin/env python3
"""Non-signing diagnostics on a disposable copy of a 4 MiB QEMU test fixture.

Requires Espressif QEMU and a test-hooks fixture with synthetic data only.
No device access, updates or image packaging.
"""
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from board_client import Board, BoardError, TcpLink  # noqa: E402


def check(flash: Path):
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    command = [os.environ.get("QEMU", "qemu-system-xtensa"), "-nographic", "-machine", "esp32",
               "-drive", f"file={flash},if=mtd,format=raw",
               "-serial", f"tcp:127.0.0.1:{port},server=on,wait=on", "-monitor", "none"]
    with subprocess.Popen(command) as emulator:
        try:
            board = Board(TcpLink("127.0.0.1", port))
            try:
                status = board.wait_booted(120)
                assert status["test_hooks"] and status == board.status(), status
                assert status["storage"] == "occupied"
                assert board.screen()[0] == "Diagnostics"
                assert board.preview("RB")[0] == "Last warning"
                assert board.screen()[0] == "Diagnostics"
                board.cancel()
                try:
                    board.call(0x55)
                except BoardError as error:
                    assert error.code == 1
                else:
                    raise AssertionError("unsupported command accepted")
                print(status, board.memory())
            finally:
                board.close()
        finally:
            emulator.kill()


def main(image: Path):
    if not image.is_file() or image.stat().st_size != 4 * 1024 * 1024:
        raise ValueError("expected a 4 MiB QEMU fixture")
    data = image.read_bytes()[:0x110000] + bytes([0x3c]) * 0x2f0000
    with tempfile.TemporaryDirectory() as out:
        flash = Path(out, "flash.bin")
        flash.write_bytes(data)
        for _ in range(2):
            check(flash)
            assert flash.read_bytes()[0x110000:] == data[0x110000:]


if __name__ == "__main__":
    main(Path(sys.argv[1]))
