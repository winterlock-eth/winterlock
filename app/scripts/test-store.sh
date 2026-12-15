#!/usr/bin/env bash
# Load the exact store payloads into disposable profiles and require closed wallet access.
set -euo pipefail
candidate="$(realpath "$1")"
cd "$(dirname "$0")/.."
(cd "$candidate" && sha256sum --strict -c SHA256SUMS)
version=$(node -p "require('./extension/manifest.json').version")
base="$candidate/winterlock-extension-$version"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export EXTENSION_DIR="$scratch/chromium" FIREFOX_EXTENSION_DIR="$scratch/firefox"
unzip -q "$base-store.zip" -d "$EXTENSION_DIR"
unzip -q "$base-firefox.zip" -d "$FIREFOX_EXTENSION_DIR"
unset MAINNETS_ON CHAINS_ON
node e2e/ci.ts store
