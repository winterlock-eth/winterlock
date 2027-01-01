#!/usr/bin/env bash
# Assembles the landing site as it is published at winterlock.eth:
#   index.html, fonts/         the landing page
#   design/                    the design system the pages load (Alpenglow, a copy of the private
#                              repository's), without its README.md and its reference page index.html
#   check/                     the exposure check (exposure/), built
#   watch/                     the watch: what it checks, how often, its limits (it runs on exposure.winterlock.app)
#   research/                  our research, newest first, with a page for each article:
#                              safe-study/ (public keys in 150 Safes), after-the-fork/ (what a
#                              post-quantum signature costs)
#   wallet/                    the wallet overview page
#   hardware-wallet/           hardware status and storage tests
#   security/                  the security overview page
#   docs/                      Learn: the course, the seven findings and the glossary (copied from docs-site/)
#   how-it-works/              how Winterlock works, step by step
#   compare/                   how Winterlock compares with other post-quantum options
#   about/                     who builds Winterlock, open standards and LeapDAO history
#   freeze/                    the freeze, a scenario page
#   freeze-or-fork/            freeze or fork: both scenarios and where they end, for users
#   proof/                     proofs: which parts of the core are proved in Lean
#   board/, signer/           ESP32 diagnostics and Android exercise
#   extension/                 browser status and local exercise privacy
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
cp "$here/wallet/"{index.html,wallet.css,wallet.js} "$out/wallet/"
cp -r "$here/wallet/shots" "$out/wallet/shots"
cp -r "$here/hardware-wallet" "$out/hardware-wallet"
if [ -d "$here/security" ]; then cp -r "$here/security" "$out/security"; fi
cp -r "$here/docs-site" "$out/docs"
cp -r "$here/how-it-works" "$out/how-it-works"
cp -r "$here/compare" "$out/compare"
cp -r "$here/watch" "$out/watch"
cp -r "$here/research" "$out/research"
cp -r "$here/about" "$out/about"
cp -r "$here/freeze" "$out/freeze"
cp -r "$here/freeze-or-fork" "$out/freeze-or-fork"
cp -r "$here/proof" "$out/proof"
cp -r "$here/exposure/dist" "$out/check"
mkdir -p "$out/board" "$out/extension/privacy"
cp "$here/board/index.html" "$out/board/"
cp "$here/extension/index.html" "$out/extension/"
cp "$here/extension/privacy/index.html" "$out/extension/privacy/"
python3 "$here/android/release/signer_site.py" "$out"
echo "site in $out: $(find "$out" -type f | wc -l) files, $(du -sh "$out" | cut -f1)"
