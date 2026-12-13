#!/usr/bin/env bash
# From the repository root. No private credentials. Keep variant outputs apart.
set -euo pipefail
out="${1:?pass an absolute results directory}"
[[ "$out" == /* ]]
mkdir -p "$out/upgrades"
python3 -m unittest discover -s android/release
cargo build --locked --release -p winterlock-admin-tool --example phone
cargo test --locked --release -p winterlock-admin -p winterlock-admin-tool --all-targets | tee "$out/rust-tests.txt"
cd android
options=()
if [[ "${CARGO_NET_OFFLINE:-false}" == true ]]; then options+=(--offline); fi
for variant in admin testnet; do
  companion=false
  if [[ "$variant" = testnet ]]; then companion=true; fi
  ./gradlew "${options[@]}" --max-workers=4 --dependency-verification strict -PcompanionPhone="$companion" \
    -PupgradeBaseline=true :signer:assembleDebug
  cp signer/build/outputs/apk/debug/signer-debug.apk "$out/upgrades/$variant-before.apk"
  ./gradlew "${options[@]}" --max-workers=4 --dependency-verification strict -PcompanionPhone="$companion" \
    :signer:assembleDebug :signer:assembleDebugAndroidTest :signer:testDebugUnitTest :signer:lintDebug
  cp signer/build/outputs/apk/debug/signer-debug.apk "$out/$variant.apk"
  cp "$out/$variant.apk" "$out/upgrades/$variant-after.apk"
  cp signer/build/outputs/apk/androidTest/debug/signer-debug-androidTest.apk "$out/upgrades/$variant-test.apk"
  cp signer/build/reports/lint-results-debug.txt "$out/$variant-lint.txt"
  mkdir -p "$out/$variant-tests"
  cp signer/build/test-results/testDebugUnitTest/*.xml "$out/$variant-tests/"
done

# Install the preview alongside both existing package IDs in the emulator.
./gradlew "${options[@]}" --max-workers=4 --dependency-verification strict \
  -PcompanionPhone=true -PtesterPreview=true :signer:assembleDebug
cp signer/build/outputs/apk/debug/signer-debug.apk "$out/upgrades/preview.apk"
