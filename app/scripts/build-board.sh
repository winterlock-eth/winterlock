#!/usr/bin/env bash
# Builds the virtual board (hardware/board-signer/wasm) for Node into target/board/, for the tests
# that need one (test/virtual-board.ts): the board as it ships, for the test networks only. Needs
# what build-wasm.sh needs.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd -P)"
want="0.2.130"
have="$(wasm-bindgen --version | awk '{print $2}')"
if [ "$have" != "$want" ]; then
  echo "wasm-bindgen-cli $have found; the board pins $want: cargo install wasm-bindgen-cli --version $want" >&2
  exit 1
fi
cd "$root"
cargo build --locked --quiet --release --target wasm32-unknown-unknown --target-dir target/board -p winterlock-board-wasm
wasm-bindgen --target nodejs --out-dir target/board/js target/board/wasm32-unknown-unknown/release/winterlock_board_wasm.wasm
echo "built target/board/js/winterlock_board_wasm.js"
