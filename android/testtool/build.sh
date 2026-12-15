#!/usr/bin/env bash
# Build the local QR diagnostic in www/pkg. Serve with
#  python3 -m http.server --bind 127.0.0.1 8548 --directory www
# Needs the wasm32-unknown-unknown target and wasm-bindgen-cli 0.2.130, the version the crate pins.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
want=0.2.130
have="$(wasm-bindgen --version | awk '{print $2}')"
[ "$have" = "$want" ] || { echo "wasm-bindgen-cli $have found; the crate pins $want: cargo install wasm-bindgen-cli --version $want" >&2; exit 1; }
(cd "$root" && cargo build --locked -q -p winterlock-admin-tool --lib --release --target wasm32-unknown-unknown)
wasm-bindgen --target web --no-typescript --out-dir "$here/www/pkg" --out-name tool \
  "$root/target/wasm32-unknown-unknown/release/winterlock_admin_tool.wasm"
echo "built: www/pkg ($(du -h "$here/www/pkg/tool_bg.wasm" | cut -f1))"
