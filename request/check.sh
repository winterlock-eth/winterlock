#!/usr/bin/env bash
# The signer's requests as each device builds them: native tests with and without typed data, and
# the no_std build for the classic ESP32. Needs espup's Xtensa toolchain (`. ~/export-esp.sh`, done
# here if the file exists). CI builds for a stock 32-bit target instead.
set -euo pipefail
cd "$(dirname "$0")"

echo "== native, as the phone builds it"
cargo test --quiet
echo "== native, without typed data"
cargo test --quiet --no-default-features

echo "== ESP32 (xtensa-esp32-none-elf), no_std"
if [ -f "$HOME/export-esp.sh" ]; then
  # shellcheck disable=SC1091
  . "$HOME/export-esp.sh"
fi
for features in "winterlock-core/tiny-keccak" "winterlock-core/tiny-keccak,typed-data"; do
  cargo +esp build --quiet --lib --release --target xtensa-esp32-none-elf -Z build-std=core,alloc \
    --no-default-features --features "$features"
  echo "built with features: $features"
done
echo "== ok"
