# Board signer

An ESP32 with a 128×64 OLED and two buttons that signs payments for a wallet.
It holds payment keys of the type `leanSPHINCS:160-v1` and nothing else.

**Not released, and not finished.** The board sets itself up, unlocks, shows its
keys and erases itself. It can sign a 32-byte digest that was approved on its
screen, but the layer that reads requests from the wallet is not built yet. No
board has run this firmware. Both release scripts exit with an error, the
firmware build rejects `release-image`, and the Cargo runner cannot flash a
device. The key type is experimental: it is tested against the reference
signer, not proved, and upstream is under audit.

## What the board does

The [logic](logic/src/board.rs) runs on simulated flash, in WebAssembly and in
the ESP32 firmware. The [screens](screens/contact-sheet.png) show every step.

- **Setup.** The wallet sends 32 random bytes over the [link](PROTOCOL.md). The
  user chooses a PIN of 4 to 8 digits, twice. The board hashes its own random
  bytes with the wallet's and makes its first key from them. It shows the key's
  check code: eight words that the wallet shows too.
- **No words.** The board shows no recovery words and has no recovery. It never
  holds the wallet's words or a manager key. If it is lost, the wallet's manager
  allows a new key on another board.
- **Unlock.** The PIN is asked at every start. Each try is recorded before it is
  checked. Three wrong PINs in a row erase the board.
- **Sign.** The board shows the pages of a review. Both buttons held on the last
  page approve it. Then the board records the digest, reads the record back,
  signs, and only then gives the signature out.
- **Erase** from the menu, with a confirmation. If the partition holds another
  firmware's data, the board says so and changes nothing. It erases such data
  only after two warnings, each confirmed by a hold of its own.

Left is back or no, right is next or yes, and both held for one second confirm.
If the display fails, the firmware ignores the buttons.

**What the PIN protects.** The board's buttons and its link. The flash is not
encrypted. Whoever takes the chip and reads it has the keys.

## For the layer that reads requests

[Board](logic/src/board.rs) has three functions for it:

```rust
pub fn review(&mut self, id: u16, statement: Statement) -> Result<(), Fail>
pub fn take_signed(&mut self) -> Option<Released>
pub fn add_key(&mut self, app_random: &[u8; 32]) -> Result<u8, Fail>
```

- `Statement` is a key's slot, the 32-byte digest and the pages that describe
  it. The board cannot know what a digest means. That the pages describe it is
  the calling layer's to ensure.
- A review ends in one of two ways. The signature is at `take_signed`, in both
  forms of the key type (the member's proof of 6,812 bytes, the signature of
  6,772 bytes). Or the board has sent an ERROR answer to `id`.
- A statement has at least two pages, and every page must fit the display. A
  request can arrive while the user already holds both buttons for another
  screen. The step to the last page needs a press of its own, so that hold
  approves nothing.
- `add_key` uses up a slot until the board is erased. Call it only after the
  user approved a new key on the board.

## Keys

[keys.rs](logic/src/keys.rs) makes a key by the core's rule for a key that a
device makes itself ([core](../../core/README.md#a-devices-own-key)). The board
stores the key's 32 bytes of entropy, its public key and its 512 kept nodes. An
unlock makes the key again from them and compares the public key.

The check code is eight words, 88 bits, from the 32 bytes that a member stores
for the key. The older pairing code had five words, 55 bits. That is too few
here: one can vary a key of this type for about three hashes a try.

Signing goes through [the core's signature budget](../../core/README.md#the-signature-budget)
in one function, on both cores.

## Storage

The partition `signer` is an [append-only log](logic/src/store/log.rs). A power
cut can damage only the record that is being written. [The store](logic/src/store/mod.rs)
defines the records:

| Record | Type | Payload | Bytes in flash |
| --- | --- | --- | ---: |
| FORMAT | `51` | `WLBP`, format 1, partition size | 24 |
| KEY | `60` + slot | public key (40), entropy (32), kept nodes (10,240) | 10,324 |
| PIN | `52` | salt (32), check value (32) | 76 |
| READY | `53` | none: the setup is complete | 12 |
| PIN_TRY | `54` | none | 12 |
| PIN_OK | `55` | none | 12 |
| DIGEST | `70` + slot | the digest (32) | 44 |
| WIPE | `56` | `WLBP` | 16 |

**Every digest is a record of its own.** A start reads all of them again, in
order, into the budget machine of their key. The machine's proof assumes such a
restart. The digest recorded last signs again without a record. A digest that
was recorded before the cut and not signed counts.

### What fits

A board holds at most **4 keys**, and each key records at most **10,000
digests**. The build fails if this does not fit:

| | Bytes |
| --- | ---: |
| 4 keys: 4 × (10,324 + 10,000 × 44) | 1,801,296 |
| FORMAT, PIN, READY, WIPE | 128 |
| Left for PIN tries | 1,278,768 |
| The partition | 3,080,192 |

An unlock takes 24 bytes, a try and a right PIN. So 53,282 unlocks fit beside
40,000 signatures. Every signature can have an unlock of its own.

The core allows a device 65,343 digests for a key. One key with that limit
fits too, but it leaves room for only 8,110 unlocks. Two such keys do not fit.

The last 8 KiB take only PIN tries, and the last 16 bytes only the WIPE record.
A log that is full by then can still be erased, from the PIN screen too.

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

An erase starts at the first sector. The WIPE record is the last record of the
log, so it is still there when an erase is cut short, and the next start
finishes the erase. If the cut comes in the last sector that is erased, the WIPE
record can be gone. Then the board cannot tell the rest from other data, and it
asks again.

**An older signer firmware erases this log.** Firmware up to 0.5.1 takes it for
an unfinished setup. The diagnostics firmware leaves it as it is.

### How long a start takes

Not measured. The flash runs at 40 MHz with two data lines
([start log](runs/2026-11-15/signer-first-start.log)), so 3,080,192 bytes take at
least 0.31 s to transfer. The scan reads each record in two or three small
pieces. A full log has about 147,000 records and needs about 333,000 reads.
Their cost on the chip is not known and is likely the larger part. A board with
1,000 signatures and 1,000 unlocks needs about 7,000 reads.

## What is proved and what is tested

| Property | Rests on |
| --- | --- |
| Every start finds what the last one found, then every record appended since | Proof about a model of the log ([formal/keylog](../../formal/keylog/README.md)); [tests](logic/tests/journal.rs) of the Rust code |
| The budget machine says "sign" for at most its limit of digests | Proof about the Rust code of `device/` ([formal/device](../../formal/device/README.md)) |
| The board asks that machine, records before it signs, and replays every record | [Tests](logic/tests/power_cut.rs) with the power cut at every write |
| Erase, recognition of other data, the PIN and the screens | Tests |
| The signer and the check of its own signature | Tests against the reference signer |
| The digest is what the pages say | Nothing yet: it is the request layer's |

The board itself is not proved. The proof about the log does not cover erases or
a flash that is set back to an earlier copy. The log does not notice a record
whose bits changed later: it skips it, and that signature is no longer counted.

## Checks on this machine

From this directory, with Rust and the WASM target installed:

```sh
cargo test --locked -p winterlock-board
cargo test --locked -p winterlock-board --features test-hooks
python3 -IB tools/frame_vectors.py && git diff --exit-code -- logic/tests/vectors/frames.json
cargo run --locked --release -p winterlock-board --example screens -- screens/all
```

- [Flows](logic/tests/flows.rs): setup, unlock, wrong PINs, erase, refused
  requests, damaged and other data. [Signing](logic/tests/sign.rs): the review,
  a repeated digest, a small limit, two slots, restarts.
- [Power cuts](logic/tests/power_cut.rs) at every write and erase of the first
  start, a setup, a further key, signing, the third wrong PIN and erases, with
  up to 32 torn patterns each. Also writes that fail with the power on.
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

The app image has 222,048 bytes, 21% of its partition.

[The QEMU harness](tools/qemu_flows.py) needs Espressif's QEMU and a test image.
It checks each signature with upstream's reference signer:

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
it searches: the slowest of 4,096 counted ones would take about 7 s. Stack and
heap use are not measured.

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
