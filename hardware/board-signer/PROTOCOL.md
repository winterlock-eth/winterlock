# Board protocol

The board supports **level 7**: status, setup and cancel. Levels 1 to 6 were the
earlier signers (firmware 0.1.0 to 0.5.1) and level 0 the diagnostics firmware.
Their messages are not this firmware's. A client must stop when it sees a level
it does not know. The virtual board uses the same frames.

The requests to sign are not defined here yet. The layer that adds them raises
the level.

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

| Type | Meaning | Payload | Response |
| --- | --- | --- | --- |
| `01` | STATUS | None | `81` A_STATUS |
| `02` | SETUP | The wallet's random bytes (32) | `82` A_KEY, once the user is through the setup |
| `08` | CANCEL | None | `88` A_DONE, empty |
| `81` | A_STATUS | Below | |
| `82` | A_KEY | Slot (1), public key (40) | |
| `8f` | A_ERROR | One byte for the code, then explanatory text | |
| `a0` | EV_BOOTED | As A_STATUS, id zero, sent once at the start | |

- **One request at a time.** SETUP waits for the user. Meanwhile the board
  answers STATUS and CANCEL and refuses another request with code 4.
- **CANCEL** ends the request that waits: first that request gets an ERROR with
  code 9, then CANCEL its answer. It also leaves a question about an erase.
- **While the board computes** it does not read the port: about half a minute
  for a key, some seconds for a signature. Bytes sent then can be lost. A CANCEL
  sent after the user approved comes too late.
- **No request erases the board.** An erase is asked for and confirmed on the
  board. STATUS shows the result.

### Status

| Field | Bytes | Meaning |
| --- | --- | --- |
| Level | 1 | 7 |
| Version | text | The firmware's version |
| State | 1 | 0 blank, 1 locked, 2 unlocked, 3 damaged, 4 other data, 5 erase failed |
| Busy | 1 | 1 while a request waits for the user |
| Used, size | 4, 4 | Bytes of the storage in use, its size |
| Keys | 1 | The number of keys that follow, in the order of their slots |
| Each key | 48 | Public key (40), digests recorded (4), its limit (4) |

A locked board shows its public keys and their counts too. States 0, 3, 4 and 5
have no keys.

### Error codes

| Code | Meaning | Code | Meaning |
| --- | --- | --- | --- |
| 1 | Unknown type | 8 | Rejected on the board |
| 2 | Invalid payload | 9 | Cancelled by the wallet |
| 3 | Unsupported frame version | 10 | Refused; the text says why |
| 4 | Busy | 11 | Storage failed, nothing was signed |
| 5 | Locked | 12 | Storage full |
| 6 | Not set up | 13 | Storage damaged |
| 7 | Already set up | 14 | Another firmware's data in the storage |

### Reserved

- `10` to `1f` and `90` to `9f` are kept for the requests to sign and their
  replies. The phone's largest request has 24,576 bytes, more than one frame
  takes.
- `03` to `07`, `09` to `0e` and their answers belonged to the earlier signers.
  They stay unknown types.

## Test builds

The `test-hooks` feature adds `WINTERLOCK-TEST-HOOKS ` at the start of the
version text. The default build rejects these requests. In a test build the host
can press the buttons, so it can approve anything. Never use one with a key that
a wallet allows.

| Type | Payload | Result |
| --- | --- | --- |
| `70` | Button events as if pressed, one byte each. 1 left, 2 right, 3 both | `f0` the screen after them |
| `71` | Empty | `f0` current screen |
| `72` | Empty, firmware only | `f1` memory report |
| `73` | One u32, firmware only | `88` empty. Halt after this many future flash writes or erases. Zero disables the halt. |
| `74` | Slot (1), digest (32) | Shows a review of the digest. `f4` the member's proof (6,812 bytes) once it is confirmed |

A screen is a one-byte line count followed by that many text fields. Memory
reports contain eight u32 values in order, giving peak heap usage, heap size,
current heap usage, peak stack usage and stack size for each core in turn, then
the second core's job count.
