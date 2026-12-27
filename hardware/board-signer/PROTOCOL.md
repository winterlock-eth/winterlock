# Board protocol

The board supports **level 8**: status, setup, cancel, and the signer's requests.
Levels 1 to 6 were the earlier signers (firmware 0.1.0 to 0.5.1), level 0 the
diagnostics firmware, and level 7 was never released. Their messages are not
this firmware's. A client must stop when it sees a level it does not know. The
virtual board uses the same frames.

What the requests and replies contain is in
[the signer protocol](../../docs/signer-protocol.md). This document says how they
travel.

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
| `02` | SETUP | None | `88` A_DONE, once the user has chosen a PIN |
| `08` | CANCEL | None | `88` A_DONE, empty |
| `10` | SIGN | A request of kind `10` or `11` | `90` A_REPLY, once the user approved it |
| `11` | ENROL | The wallet's random bytes (32), then a request of kind `09` | `90` A_REPLY, once the user approved it |
| `81` | A_STATUS | Below | |
| `88` | A_DONE | None | |
| `8f` | A_ERROR | One byte for the code, then explanatory text | |
| `90` | A_REPLY | The reply (`WLA1`…), as the signer protocol defines it | |
| `a0` | EV_BOOTED | As A_STATUS, id zero, sent once at the start | |

- **A request is whole in one frame.** It has at most 16,384 bytes. A client
  refuses to send a longer one. If a frame's header names more, the board skips
  it and answers its id with code 2.
- **The random bytes** go into the entropy of the new key, together with the
  board's own. They are not part of the request, so they change neither its hash
  nor what is signed. If the board has the key already, it ignores them.
- **Refusals.** A request that the board does not sign gets code 10 and a
  sentence, most of them the request crate's. Nothing is shown on the board. A
  locked board answers SIGN and ENROL with code 5.
- **One request at a time, from the home screen.** SETUP, SIGN and ENROL wait for
  the user. An unlocked board takes SIGN and ENROL only while it shows its home
  screen. Otherwise it answers code 4: during another request, and until the user
  has left the result of the last one, a new key's check code or the menu. STATUS
  has the same as its busy byte. A client asks the user to finish on the board and
  tries again.
- **CANCEL** ends the request that waits: first that request gets an ERROR with
  code 9, then CANCEL its answer. If a review was shown, the board says that the
  computer cancelled it. It stays busy (code 4) until the user holds both
  buttons. CANCEL also leaves a question about an erase.
- **While the board computes** it does not read the port: about half a minute
  for a key, some seconds for a signature. Bytes sent then can be lost. A CANCEL
  sent after the user approved comes too late.
- **A lost reply.** Send the same request again once the board is not busy. The
  user approves it again, and the reply has the same bytes. An enrolment finds
  the key it made.
- **No request erases the board.** An erase is asked for and confirmed on the
  board. STATUS shows the result.

### Status

| Field | Bytes | Meaning |
| --- | --- | --- |
| Level | 1 | 8 |
| Version | text | The firmware's version |
| State | 1 | 0 blank, 1 locked, 2 unlocked, 3 damaged, 4 other data, 5 erase failed |
| Busy | 1 | 1 while the board would answer SIGN with code 4, or while a setup waits |
| Used, size | 4, 4 | Bytes of the storage in use, its size |
| Slots | 1 | The most keys that the board holds: 4 |
| Keys | 1 | The number of keys that follow, in the order of their slots |
| Each key | 48 | Public key (40), digests recorded (4), its limit (4) |

A key's material is the Keccak-256 hash of its public key. A locked board shows
its public keys and their counts too. States 0, 3, 4 and 5 have no keys.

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

### Retired types

`03` to `07`, `09` to `0e` and their answers belonged to the earlier signers.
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

A screen is a one-byte line count followed by that many text fields. Memory
reports contain eight u32 values in order, giving peak heap usage, heap size,
current heap usage, peak stack usage and stack size for each core in turn, then
the second core's job count.
