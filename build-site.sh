#!/usr/bin/env bash
# Assembles the landing site as it is published at winterlock.eth:
#   index.html, fonts/         the landing page
#   design/                    the design system the pages load (Alpenglow, a copy of the private
#                              repository's), without its README.md and its reference page index.html
#   check/                     the exposure check (exposure/), built
#   wallet/                    the wallet overview page
#   hardware-wallet/           hardware status and storage tests
#   security/                  the security overview page
#   docs/                      docs overview and glossary (copied from docs-site/)
#   how-it-works/              how Winterlock works, step by step
#   compare/                   how Winterlock compares with other post-quantum options
#   freeze/                    the freeze, a scenario page
#   freeze-or-fork/            freeze or fork: both scenarios and where they end, for users
#   proof/                     proofs: which parts of the core are proved in Lean
#   board/, signer/           ESP32 diagnostics and Android exercise
#   extension/                 browser status and local exercise privacy
#   send/                      only with SEND_PAGE=1: the sending page (a signed transaction sent
#                              from an ordinary account through another wallet in the browser)
# Usage: ./build-site.sh [out-dir]   (default: site-dist, which must not exist yet)
# Requires Node, npm and Python 3.11+. This site does not distribute signing software.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
if (( $# > 1 )) || [[ "${1:-}" == -* ]]; then
  echo "Usage: ./build-site.sh [out-dir]" >&2
  exit 1
fi
out="${1:-$here/site-dist}"
if [ -e "$out" ]; then
  echo "$out exists already: remove it, or name another folder" >&2
  exit 1
fi
(cd "$here/exposure" && npm ci --silent && npm run build --silent)
mkdir -p "$out"
cp "$here/index.html" "$out/"
cp -r "$here/fonts" "$out/fonts"
cp -r "$here/design" "$out/design"
rm -f "$out/design/README.md"
mkdir -p "$out/wallet"
cp "$here/wallet/"{index.html,wallet.css,wallet.js,cta.js} "$out/wallet/"
cp -r "$here/hardware-wallet" "$out/hardware-wallet"
if [ -d "$here/security" ]; then cp -r "$here/security" "$out/security"; fi
cp -r "$here/docs-site" "$out/docs"
cp -r "$here/how-it-works" "$out/how-it-works"
cp -r "$here/compare" "$out/compare"
cp -r "$here/freeze" "$out/freeze"
cp -r "$here/freeze-or-fork" "$out/freeze-or-fork"
cp -r "$here/proof" "$out/proof"
mkdir -p "$out/canary"
cp "$here/canary/"{index.html,canary.js} "$out/canary/"
cp -r "$here/exposure/dist" "$out/check"
mkdir -p "$out/board" "$out/extension/privacy"
cp "$here/board/index.html" "$out/board/"
cp "$here/extension/index.html" "$out/extension/"
cp "$here/extension/privacy/index.html" "$out/extension/privacy/"
# The sending page (send/) goes into the site only when asked for: SEND_PAGE=1 ./build-site.sh OUT.
# It is not tried with a real wallet yet, and nothing links to it.
if [ "${SEND_PAGE:-}" = 1 ]; then
  mkdir -p "$out/send"
  cp "$here/send/"{index.html,send.js} "$out/send/"
fi
python3 "$here/android/release/signer_site.py" "$out"
echo "site in $out: $(find "$out" -type f | wc -l) files, $(du -sh "$out" | cut -f1)"
