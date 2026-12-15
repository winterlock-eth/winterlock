#!/usr/bin/env bash
# Host-only Anvil check. Keep APK activation and release approvals separate.
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RUNNER_TEMP:?use an empty directory for the summary}"
cargo build --locked --release -p winterlock-admin-tool --example flat_phone
node android/ci/flat-phone.mjs "${CARGO_TARGET_DIR:-target}/release/examples/flat_phone" "$RUNNER_TEMP/payment-summary.json"
