# Board diagnostics protocol

The diagnostic board supports **level 0**. It cannot sign, unlock or interpret
credentials. The wire exposes no partition contents or erase request. A client
expecting a signer must stop when it sees level zero. The virtual board uses
the same frames.

## Framing

UART0 runs at 115200 baud, 8N1. All multibyte integers are big-endian.
A text field is a one-byte byte count followed by that many UTF-8 bytes.

| Offset | Bytes | Field |
| --- | --- | --- |
| 0 | 4 | Magic `a5 57 4c 5a` |
| 4 | 1 | Frame version 1 |
| 5 | 1 | Type |
| 6 | 2 | Request ID, echoed in the answer. Events use zero. |
| 8 | 2 | Payload size N, at most 16384 |
| 10 | 2 | CRC-16/CCITT-FALSE over offsets 4 through 9 |
| 12 | N | Payload |
| 12 + N | 4 | CRC-32 (zlib) over offsets 4 through 11 + N, including header CRC |

Scan for magic among boot text and other noise. Reject invalid lengths and
checksums, advance one byte and scan again. The ESP32 reader also abandons an
incomplete frame after a 300 ms pause. CRCs detect damage and provide no peer
authentication. The Python [reference client](tools/board_client.py) handles
boot messages, split frames, checksums and status retries. Deterministic
[wire vectors](logic/tests/vectors/frames.json) cover the client and Rust parser.

## Messages

Both requests take exactly zero payload bytes. A repeated request is safe.

| Type | Meaning | Response or payload |
| --- | --- | --- |
| `01` | STATUS | `81` A_STATUS |
| `08` | CANCEL | Return to the home screen and respond with `88` A_DONE, empty |
| `81` | A_STATUS | Status below |
| `a0` | EV_BOOTED | Status below, id zero, sent on successful startup |
| `8f` | A_ERROR | One byte for the code, then explanatory text |

Status is exactly a zero level byte, version text, then one storage byte.
Storage values are 0 for blank, 1 for occupied and 2 for a failed erase.
The occupied value includes unrecognized or partial data. No status value
indicates a usable signer. Error codes are 1 for an unknown type, 2 for an
invalid payload and 3 for an unsupported frame version.

## Test builds

The `test-hooks` feature adds `WINTERLOCK-TEST-HOOKS ` at the start of the
version text. The default build rejects these requests.

| Type | Payload | Result |
| --- | --- | --- |
| `70` | Preview a sequence of button events, one byte each. 1 left, 2 right, 3 both | `f0` preview screen |
| `71` | Empty | `f0` current screen |
| `72` | Empty, firmware only | `f1` memory report |
| `73` | One u32, firmware only | `88` empty. Halt after this many future flash writes or erases. Zero disables the halt. |

A screen is a one-byte line count followed by that many text fields. A preview
starts at the current page and never changes the display, arms an erase or
writes flash. Memory reports contain eight u32 values in order, giving peak
heap usage, heap size, current heap usage, peak stack usage and stack size for
each core in turn, then the second core's job count.
