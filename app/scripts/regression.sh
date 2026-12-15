#!/usr/bin/env bash
# Run in a reviewed checkout. Only trusted runs exercise the sponsored
# fixture. No deployment key, public RPC, saved state or host wallet is used.
set -euo pipefail

tier="${1:-full}"
if (( $# > 1 )) || [[ $tier != full && $tier != smoke && $tier != extension && $tier != store ]]; then
  echo 'usage: scripts/regression.sh [full|smoke|extension|store]' >&2
  exit 2
fi
if [[ $tier == full || $tier == smoke ]]; then
  if [[ ! -f ${RELAYER_DIR:-}/scripts/flat-dev.mjs ]]; then
    echo 'Set RELAYER_DIR to a reviewed checkout containing the sponsored fixture.' >&2
    exit 1
  fi
  export RELAYER_DIR
  RELAYER_DIR="$(realpath "$RELAYER_DIR")"
fi
cd "$(dirname "$0")/.."
unset RELAYER_URL VITE_FLAT_RPC VITE_FLAT_SECOND_RPC VITE_FLAT_RELAYER VITE_FLAT_WALLET VITE_FLAT_GUARDIAN_MODE
unset MAINNETS_ON CHAINS_ON VIRTUAL_BOARD COMPANION_PHONE VITE_WALLETCONNECT_PROJECT_ID VITE_SERVICE_PROXY SAFE_API_KEY

if [[ ${REGRESSION_PREPARED:-0} != 1 ]]; then
  ../contracts/setup.sh
  (cd ../contracts && forge build --skip script)
  npm ci --no-fund --no-audit --prefer-offline
  npm run wasm
fi

scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
export EXTENSION_DIR="$scratch/chromium" FIREFOX_EXTENSION_DIR="$scratch/firefox"
node node_modules/vite/bin/vite.js build --outDir "$EXTENSION_DIR" --emptyOutDir
node scripts/build-extension.mjs "$EXTENSION_DIR"
node scripts/manifests.mjs firefox "$EXTENSION_DIR" "$FIREFOX_EXTENSION_DIR"
node e2e/ci.ts "$tier"
