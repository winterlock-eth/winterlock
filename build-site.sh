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
# Usage: ./build-site.sh [out-dir]   (default: site-dist, which must not exist yet)
# For launch copy at /wallet/ with no indexing, use ./build-site.sh --launch-preview <out-dir>.
# Requires Node, npm and Python 3.11+. Neither mode publishes signing software.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
preview=false
if [[ "${1:-}" == --launch-preview ]]; then
  preview=true
  shift
  : "${1:?name a separate output directory for the launch preview}"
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
cp "$here/wallet/"{wallet.css,wallet.js} "$out/wallet/"
if $preview; then
  cp "$here/wallet/launch.html" "$out/wallet/index.html"
  cp "$here/wallet/"{cta.js,launch-features.js} "$out/wallet/"
else
  cp "$here/wallet/index.html" "$out/wallet/"
fi
cp -r "$here/hardware-wallet" "$out/hardware-wallet"
if [ -d "$here/security" ]; then cp -r "$here/security" "$out/security"; fi
cp -r "$here/docs-site" "$out/docs"
cp -r "$here/how-it-works" "$out/how-it-works"
cp -r "$here/compare" "$out/compare"
cp -r "$here/freeze" "$out/freeze"
cp -r "$here/freeze-or-fork" "$out/freeze-or-fork"
cp -r "$here/proof" "$out/proof"
cp -r "$here/exposure/dist" "$out/check"
mkdir -p "$out/board" "$out/extension/privacy"
cp "$here/board/index.html" "$out/board/"
cp "$here/extension/index.html" "$out/extension/"
cp "$here/extension/privacy/index.html" "$out/extension/privacy/"
python3 "$here/android/release/signer_site.py" "$out"
if $preview; then
  printf 'User-agent: *\nDisallow: /\n' > "$out/robots.txt"
  echo "Local preview only."
fi
echo "site in $out: $(find "$out" -type f | wc -l) files, $(du -sh "$out" | cut -f1)"
