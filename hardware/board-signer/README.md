# Board signer

An ESP32 with a 128×64 OLED and two buttons that signs payments for a wallet.
It holds payment keys of the type `leanSPHINCS:160-v1` and nothing else.

**For test networks and test money only.**

**Not released.** The board makes keys and signs payments and messages in tests
on a computer. No board has run this firmware, and neither has an emulator. Both
release scripts exit with an error, the firmware build rejects `release-image`,
and the Cargo runner cannot flash a device. The key type is experimental: it is
tested against the reference signer, not proved, and upstream is under audit.
The board signs for three test networks only.

## What the board does

The [logic](logic/src/board.rs) runs on simulated flash, in WebAssembly and in
the ESP32 firmware. The [screens](screens/contact-sheet.png) show every step.

- **Setup.** The user chooses a PIN of 4 to 8 digits, twice. The board has no
  key yet.
- **A key.** The wallet asks for one, for one Safe on one network. The board
  shows what the key is for. Once this is approved, the board makes the key from
  its own random bytes and 32 of the wallet's, and stores it. It signs a proof
  that it has the key and shows the key's check code: eight words, which are not
  recovery words. The device with the wallet's words shows them too, before it
  allows the key.
- **Payments and messages.** The board shows the request page by page and signs
  it once the last page is approved. The digest is recorded and read back before
  the signature exists.
- **No words.** The board shows no recovery words and has no recovery. If it is
  lost, the wallet's manager allows a new key on another board.
- **Unlock.** The PIN is asked at every start. Each try is recorded before it is
  checked. Three wrong PINs in a row erase the board. Each digit starts at a
  random one, so the number of presses says next to nothing about it.
- **Erase** from the menu, with a confirmation. If the partition holds another
  firmware's data, the board says so and changes nothing. It erases such data
  only after two warnings, each confirmed by a hold of its own.

Left is back or no, right is next or yes, and both held for one second confirm.
If the display fails, the firmware ignores the buttons.

**What the PIN protects.** The board's buttons and its link. The flash is not
encrypted. Whoever takes the chip and reads it has the keys.

## Requests

The board takes the phone's request format ([protocol](../../docs/signer-protocol.md))
through the shared crate [`winterlock-request`](../../request/src/lib.rs), without
typed data. [requests.rs](logic/src/board/requests.rs) is the way from a frame to
the reply, [review.rs](logic/src/review.rs) writes the pages.

| Kind | What | The board |
| --- | --- | --- |
| `09` | A payment key on this device | Makes and stores the key, signs its possession |
| `10` | A Safe transaction | Signs it with the key for that place |
| `11` | A personal message | The same, for the wallet's own Safe only |
| `12` | Typed data | Refused: the display can't show it in full |
| Others | What a manager or a guardian signs | Refused |

**What binds a key.** The key's record holds the network, the wallet's signer
contract, the plan, the row, the Safe and the registration that its grant
writes. A vote must name all six exactly. Otherwise the board refuses before it
shows anything. Which rows and Safes are allowed is the crate's rule.

**One of several devices.** A wallet can have up to 16 paying devices, and the
board can be any of them. Its key pays on its own, and the first page of an
enrolment says so. The board can't see the other devices and doesn't take part
in adding or removing them. Once its key is removed on a network, nothing that
key signs counts there any more. The board isn't told: the key keeps its place
until the board is erased.

**The same request again.** The board finds a key by the place that the request
names, so it makes no second one, also after a power cut or with a new date. A
repeated payment gives the same signature and uses nothing of the key's limit,
if it was the last one.

**What the pages show.** All that changes the signed digest, except what binds
the key. A field without a page must have the one value that the board checks
for it, or the request is refused.

- **A payment:** amount and nonce on the first page, full recipient, Safe,
  network. An approved payment has no end: it can go through until its nonce is
  used. The first page says so.
- **A known token:** the amount in its unit, the full recipient, the token's
  contract. The list is the phone's.
- **An unknown token:** the raw units, the full contract and recipient, and that
  the token is unknown. It counts as a call.
- **A call:** that the board can't tell what it does, the full target, the value,
  the selector, the length and the Keccak-256 hash of the data. Selectors that
  give others rights have a warning.
- **A network fee:** the highest expected amount, both gas numbers, the full
  receiver.
- **A message:** the whole text, so that no two messages look the same. `\n` marks
  a line's end. A `\` at the end of a line joins a long word with its rest. A
  backslash is shown as two. A character that the display does not have is shown
  by its number, such as `\u{fc}`, and so is a space that nobody could see
  (`\u{20}`). Bytes that are not text are shown as hex.
- **A new key:** what it may do, the full Safe, the network, the key type, which of
  the four keys it would be, and the date and time in the request. If the board
  has a key for that Safe already, a page says so. The board has no clock. It says
  that it can't check the date.
- **The site's name**, as what the computer says.

A call and an unreadable message take two approvals, each a hold of its own.
The last page repeats the amount, or that it is a call, a message or a
cancellation, with the nonce and the network.

**A request can't change under a press.** A false computer could try to swap it
while the user presses a button.

- The board takes a request only on its home screen. Until then it answers that
  it is busy.
- A press that began before a request was shown counts for nothing.
- If the computer gives up a request that is shown, the board says "Cancelled by
  the computer". It takes no other one until the user holds both buttons.

**Refused early.** The board refuses a key that could not be registered or proved
before it asks, not after it has made one.

**Less than the phone.** The board does not remember nonces. It shows the nonce,
and it does not warn when it signed another payment with the same one.

## Keys

[keys.rs](logic/src/keys.rs) makes a key by the core's rule for a key that a
device makes itself ([core](../../core/README.md#a-devices-own-key)). The board
stores the key's 32 bytes of entropy, its public key and its 512 kept nodes. It
makes the key again from them before it signs, and compares the public key.

The check code comes from [the core](../../core/src/leansphincs160.rs)
(`check_code`), so every device shows the same words. It has 88 bits. One can
vary a key of this type for about three hashes a try.

Signing goes through [the core's signature budget](../../core/README.md#the-signature-budget)
in one function, on both cores.

**A computing error during a signature can weaken the key.** The board checks
each signature before it gives it out. That does not find every error: a wrong
one-time key inside can still give a signature that is valid
([core](../../core/README.md), "What the check at the end does not find").

## Storage

The partition `signer` is an [append-only log](logic/src/store/log.rs). A power
cut can damage only the record that is being written. [The store](logic/src/store/mod.rs)
defines the records:

| Record | Type | Payload | Bytes in flash |
| --- | --- | --- | ---: |
| FORMAT | `51` | `WLBP`, format 1, partition size | 24 |
| PIN | `52` | salt (32), check value (32), zeros | 4,060 |
| READY | `53` | none: the setup is complete | 12 |
| KEY | `60` + slot | public key (40), what binds it (160), entropy (32), kept nodes (10,240) | 10,484 |
| PIN_TRY | `54` | none | 12 |
| PIN_OK | `55` | none | 12 |
| DIGEST | `70` + slot | the digest (32) | 44 |
| WIPE | `56` | `WLBP` | 16 |

The first three records fill the first sector, with the zeros in the PIN record.
An erase begins there. If it is cut in that sector, a checksum is wrong, so the
board can't take what is left for a setup without keys.

**Every digest is a record of its own.** A start reads all of them again, in
order, into the budget machine of their key. The machine's proof assumes such a
restart. The digest recorded last signs again without a record. A digest that
was recorded before a cut and not signed counts.

### What fits

A board holds at most **4 keys**, and each key records at most **10,000
digests**. The build fails if this does not fit:

| | Bytes |
| --- | ---: |
| 4 keys: 4 × (10,484 + 10,000 × 44) | 1,801,936 |
| FORMAT, PIN, READY, WIPE | 4,112 |
| Left for PIN tries | 1,274,144 |
| The partition | 3,080,192 |

An unlock takes 24 bytes, a try and a right PIN. So 53,089 unlocks fit beside
40,000 signatures. Every signature can have an unlock of its own.

The core allows a device 65,343 digests for a key. One key with that limit
fits too, but it leaves room for only 7,937 unlocks. Two such keys do not fit.

The last 8 KiB take only PIN tries, and the last 16 bytes only the WIPE record.
A log that is full by then can still be erased, from the PIN screen too.

**A slot stays used** until the board is erased, also after the wallet has ended
its key. With four keys the board refuses another one and says so.

### What a start finds

- **A blank partition** is formatted.
- **A setup that did not finish, an erase that was cut short, a third wrong
  PIN** that was counted: the board erases itself.
- **This firmware's log with a record it does not write**, or with setup records
  that cannot be read: the board is damaged. It signs nothing until it is
  erased.
- **Anything else** is other data. It is not read further and not written to.
  The magic of the firmware up to 0.5.1 (`WLBS`) is named on the screen, because
  such a board can hold the only copy of an admin key.

The WIPE record is the last record of the log, so it is still there when an erase
is cut short, and the next start finishes the erase. If the cut comes in the last
sector that is erased, the WIPE record can be gone. Then the board cannot tell
the rest from other data, and it asks again.

**An older signer firmware erases this log.** Firmware up to 0.5.1 takes it for
an unfinished setup. The diagnostics firmware leaves it as it is.

### How long a start takes

Not measured. The flash runs at 40 MHz with two data lines
([start log](runs/2026-11-15/signer-first-start.log)), so 3,080,192 bytes take at
least 0.31 s to transfer. The scan reads each record in two or three small
pieces. A full log has about 146,000 records and needs about 333,000 reads.
Their cost on the chip is not known and is likely the larger part. A board with
1,000 signatures and 1,000 unlocks needs about 7,000 reads.

## What is proved and what is tested

| Property | Rests on |
| --- | --- |
| Every start finds what the last one found, then every record appended since | Proof about a model of the log ([formal/keylog](../../formal/keylog/README.md)); [tests](logic/tests/journal.rs) of the Rust code |
| The budget machine says "sign" for at most its limit of digests | Proof about the Rust code of `device/` ([formal/device](../../formal/device/README.md)) |
| The board asks that machine, records before it signs, and replays every record | [Tests](logic/tests/power_cut.rs) with the power cut at every write |
| The digest is the request's | Tests against the [shared vectors](../../android/rust/fixtures/signer_requests.json), which another program made |
| The pages show what is signed | [Tests](logic/tests/requests.rs) of each kind's pages |
| A key signs only for its place | Tests with each part of the binding changed |
| Erase, recognition of other data, the PIN and the screens | Tests |
| The signer and the check of its own signature | Tests against the reference signer |

The board itself is not proved. The proof about the log does not cover erases or
a flash that is set back to an earlier copy. The log does not notice a record
whose bits changed later: it skips it, and that signature is no longer counted.

## Checks on this machine

From this directory, with Rust and the WASM target installed:

```sh
cargo test --locked -p winterlock-board
cargo test --locked -p winterlock-board --features test-hooks
python3 -IB tools/signer_requests.py
python3 -IB tools/frame_vectors.py && git diff --exit-code -- logic/tests/vectors/frames.json
cargo run --locked --release -p winterlock-board --example screens -- screens/all
```

- [Requests](logic/tests/requests.rs): the shared vectors, one wallet from the
  enrolment to a payment, the pages of each kind, refusals.
- [Presses](logic/tests/presses.rs): the firmware's button loop with a computer
  that swaps the request at every moment of a press or a hold.
  [Random runs](logic/tests/fuzz.rs) of requests, frames and buttons.
- [Signing](logic/tests/sign.rs): the review, a repeated request, a small limit,
  two keys, restarts. [Flows](logic/tests/flows.rs): setup, unlock, wrong PINs,
  erase, damaged and other data.
- [Power cuts](logic/tests/power_cut.rs) at every write and erase of the first
  start, a setup, an enrolment, signing, the third wrong PIN and erases, with
  up to 32 torn patterns each. Also writes that fail with the power on.
- [signer_requests.py](tools/signer_requests.py) builds requests and their
  digests from the protocol document alone.
- [Flat D6](logic/tests/flat_d6.rs) is a harness for one-time keys on the same
  log. The firmware has no path to it.

The virtual board needs Node and wasm-bindgen CLI 0.2.130:

```sh
out=$(mktemp -d)
cargo build --locked --release -p winterlock-board-wasm --target wasm32-unknown-unknown --target-dir "$out"
wasm-bindgen --target nodejs --out-dir "$out/js" "$out/wasm32-unknown-unknown/release/winterlock_board_wasm.wasm"
node tools/check_virtual.cjs "$out/js/winterlock_board_wasm.js"
```

## Firmware

With the Xtensa toolchain's environment loaded, in `firmware/`:

```sh
cargo build --release --locked
cargo check --locked --bins --features test-hooks,touch-buttons
```

The app image has 382,224 bytes, 36% of its partition.

[The QEMU harness](tools/qemu_flows.py) needs Espressif's QEMU and a test image.
It checks each signature with upstream's reference signer, against digests of its
own:

```sh
cargo build --release --locked --features test-hooks
espflash save-image --chip esp32 --merge --flash-size 4mb --partition-table partitions.csv \
  --partition-table-offset 0x8000 target/xtensa-esp32-none-elf/release/winterlock-board test.bin
QEMU=<qemu-system-xtensa> python3 -IB ../tools/qemu_flows.py test.bin
```

**Not run yet:** the firmware in QEMU or on a chip. The harness was tried only
with a program on the host in QEMU's place. So the times on the screens are
estimates from the core's measured rate on this chip, about 10,150 permutations
a second and core (`docs/decisions.md`, 2026-12-07): about 30 s for a key and
about 5 s for a signature, both on two cores. A signature's time varies, because
it searches: the slowest of 4,096 counted ones would take about 7 s.

**Memory is not measured on the chip.** Counted with 32-bit pointers on a
computer, the logic uses at most 96,235 bytes of heap at once, for a message of
2,000 spaces with a key open and the start of another request waiting. The
largest single piece has 24,048 bytes. [A test](logic/tests/heap.rs) keeps an
upper limit. The firmware has 180,224 bytes in two parts.

## Hardware

An ESP32-WROOM-32 with 4 MiB flash. The [partition table](firmware/partitions.csv)
places the 1 MiB app at `0x10000` and the `signer` data partition at `0x110000`
with `0x2F0000` bytes. The build checks the layout, and the firmware checks the
partition's offset, size and type before it opens it.

| Component | Connection |
| --- | --- |
| 128×64 OLED | I²C SDA GPIO21, SCL GPIO22, address 0x3C or 0x3D, 3V3 and GND |
| Left and right | GPIO32 and GPIO33, active low with pull-ups |
| Touch variant | `touch-buttons`, active high with pull-downs |
| UART0 | RX GPIO3, TX GPIO1, 115200 baud |

[Input](logic/src/input.rs) requires a released startup state and debounces for
20 ms. The [bring-up target](firmware/src/bringup.rs) exercises the display, the
buttons, a serial echo and the entropy source's registers, without flash writes.

Random bytes come from the chip's generator with the SAR ADC as its source,
through a hashed pool ([hw.rs](firmware/src/hw.rs), with a workaround for the
I2S0 clock). Host tests and emulation cannot qualify that entropy. The
[hardware observations of 2026-11-15](runs/2026-11-15/REPORT.md) belong to an
older firmware.
