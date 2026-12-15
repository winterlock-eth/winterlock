#!/usr/bin/env bash
# Local lab and opt-in Android-to-extension checks. No store credentials.
set -euo pipefail
cd "$(dirname "$0")/../.."
out="$PWD/android/signer/build/flat-lab/receiver"
mkdir -p "$out"
export NODE_PATH="$PWD/app/node_modules"
bundle=(app/node_modules/.bin/esbuild --bundle --platform=browser --format=esm --log-level=warning)
"${bundle[@]}" android/lab/microphone.ts --outfile="$out/microphone.js"
"${bundle[@]}" android/lab/hot.js --external:./core.js --outfile="$out/hot.js"
cp android/lab/microphone.worklet.js "$out/"
if [[ "${1:-}" == --test || "${1:-}" == --test-extension ]]; then
  export FLAT_LAB_EXTENSION=0
  if [[ "$1" == --test-extension ]]; then export FLAT_LAB_EXTENSION=1; fi
  "${bundle[@]}" android/lab/audio/index.ts --outfile="$out/receiver.mjs"
  export FLAT_LAB_ASSETS="$out"
  cd android
  exec ./gradlew --dependency-verification strict -PflatPrototype=true :signer:testDebugUnitTest --tests '*FlatLabTest' --rerun
fi
exec node android/ci/flat-lab.mjs "$out"
