# Board diagnostics

**Signing is unsupported. Do not install this tree on a working signer.** The
board has no credential setup, recovery, unlock, enrollment, signing, or update
flow. No Flat credentials can be issued or used here. Both release scripts exit
with an error before creating files, the firmware build rejects `release-image`,
and the Cargo runner cannot flash a device.

## What runs

[Board](logic/src/board.rs) runs on simulated flash, in the WASM wrapper and
in the ESP32 diagnostic target. On startup it checks whether the entire data
partition is blank. Any data, including an incomplete record, makes the partition
occupied. It never interprets prior credentials, rewrites data, migrates records,
or resumes an interrupted erase. A read failure stops startup. The
[diagnostic protocol](PROTOCOL.md) reports storage state and build information.

The only operation that modifies the partition is a **destructive local erase**.
The [screens](screens/contact-sheet.png) require opening the erase options and
confirming two separate warnings with two holds of both buttons. A continuous
hold counts once. Left or a link cancellation returns home. If the OLED fails,
firmware ignores further button input. Test requests can preview screens but
cannot enter the erase flow or confirm either warning.

The erase checks all sectors after writing. A failed operation leaves the
diagnostic board in a failed state until restart. A power cut can leave
partially erased data and destroy keys. Restart inspects the remaining bytes
and requires fresh local confirmation before another erase. Never rely on
this procedure for recovery or proof of physical data destruction.

## Host checks

From this directory, with Rust and the WASM target installed, run

```sh
cargo test --locked -p winterlock-board
cargo test --locked -p winterlock-board --features test-hooks
cargo check --locked -p winterlock-board-wasm --target wasm32-unknown-unknown
python3 -IB tools/frame_vectors.py
git diff --exit-code -- logic/tests/vectors/frames.json
cargo run --locked -p winterlock-board --example screens -- screens/all
```

- [Flows](logic/tests/flows.rs) check every request type, replay, diagnostics,
  no startup writes, local confirmation and cancellation.
- [Power cuts](logic/tests/power_cut.rs) interrupt each erase step with 16 tear
  patterns. [Journal tests](logic/tests/journal.rs) check readback on every
  sector and stop appends after an ignored, torn or corrupted write until rescan.
- [Flat D6](logic/tests/flat_d6.rs) is a host-only qualification harness. It
  tests exclusive reservation before signing, exact retries, conflicting
  requests, concurrent payments, cancellation, stale registrations, damage and
  interrupted writes. Its disposable tree uses a journal and a separate prefix
  witness. Rolling both back together is outside the test model. There is no
  firmware path to this harness.
- [Key tests](logic/tests/erc8499_compat.rs) use public dummy data for the
  ERC-8499 paths. They compare two-thread computations with the single-core
  implementation. [Entry controls](logic/src/entry.rs) test PIN entry and
  reaching every BIP-39 word. Neither helper receives diagnostic requests.

The [virtual board](wasm/src/lib.rs) keeps its display, framing, button and
dirty-sector interfaces. Its host controls button input and can read all
partition bytes. Only use synthetic data. The `unlocked()` result is always
false. Previous signer clients and status decoders are incompatible.

The standalone WASM smoke test uses Node and wasm-bindgen CLI 0.2.130.

```sh
out=$(mktemp -d)
cargo build --locked -p winterlock-board-wasm --target wasm32-unknown-unknown --target-dir "$out"
wasm-bindgen --target nodejs --out-dir "$out/js" "$out/wasm32-unknown-unknown/debug/winterlock_board_wasm.wasm"
node tools/check_virtual.cjs "$out/js/winterlock_board_wasm.js"
```

## Hardware reference

The firmware targets an ESP32-WROOM-32 with 4 MiB flash. Its
[partition table](firmware/partitions.csv) places the 1 MiB app at
`0x10000` and the `signer` data partition at `0x110000` for `0x2F0000`
bytes. The build checks layout and the diagnostic target checks the partition
offset, size and type before opening it.

| Component | Connection |
| --- | --- |
| 128×64 OLED | I²C SDA GPIO21, SCL GPIO22, address 0x3C or 0x3D, 3V3 and GND |
| Left and right | GPIO32 and GPIO33, active low with pull-ups |
| Touch variant | `touch-buttons`, active high with pull-downs |
| UART0 | RX GPIO3, TX GPIO1, 115200 baud |

[Input](logic/src/input.rs) requires a released startup state, debounces for
20 ms and recognizes both held for one second. The independent
[bring-up target](firmware/src/bringup.rs) exercises the display, buttons,
serial echo and entropy-source registers without flash writes. The
[hardware adapter](firmware/src/hw.rs) retains the SAR ADC / I2S0 clock
workaround and entropy pool, and [dual](firmware/src/dual.rs) runs jobs
on separate cores. Host tests and emulation cannot qualify chip entropy.

With the Xtensa toolchain environment already loaded, the compile-only checks
in `firmware/` are `cargo check --locked --bins` and
`cargo check --locked --bins --features test-hooks,touch-buttons`.
[QEMU diagnostics](tools/qemu_flows.py) require a separately supplied
4 MiB test fixture and Espressif QEMU. The harness replaces partition data
in a temporary copy with a synthetic pattern, checks two boots and compares
the partition after each run. Historical [hardware observations](runs/2026-11-15/REPORT.md)
belong to an older build and provide no validation of this code.
