#!/usr/bin/env bash
# Set up forge-std, OpenZeppelin, Safe's two releases and Ethereum's leanSPHINCS reference verifier.
# Safe's contracts (v1.4.1 and v1.5.0) are built with their release settings: solc 0.7.6, optimizer off
# (CHANGELOG.md of each release), into each submodule's build/ directory, which Safe's .gitignore covers.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.foundry/bin:$PATH"
git submodule update --init --recursive
for v in v1.4.1 v1.5.0; do
  (cd "lib/safe-smart-account-$v" && forge build --root . --contracts contracts --use 0.7.6 --optimize false \
    --evm-version istanbul --out build/forge-out --cache-path build/forge-cache \
    contracts/Safe.sol contracts/SafeL2.sol contracts/proxies/SafeProxyFactory.sol \
    contracts/handler/CompatibilityFallbackHandler.sol contracts/libraries/MultiSendCallOnly.sol \
    contracts/libraries/SignMessageLib.sol)
done
# Ethereum's leanSPHINCS reference verifier (vendor/lean-sphincs, upstream's files unchanged), built with upstream's
# own foundry.toml: solc 0.8.39, via-IR, EVM version cancun, into its out/ directory. Its pragma excludes this
# project's compiler, and the runtime the tests pin ends in the metadata hash of exactly this build.
forge build --root vendor/lean-sphincs/evm
