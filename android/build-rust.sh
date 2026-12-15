#!/usr/bin/env bash
# Builds the Rust side (android/rust) for the phone's ABIs and generates its Kotlin bindings:
#   signer/build/rust/jniLibs/<abi>/libwinterlock_admin.so
#   signer/build/rust/kotlin/eth/winterlock/admin/core/winterlock_admin.kt
#   signer/build/rust/host/libwinterlock_admin.so (this computer's, for the unit tests)
# Gradle runs it before each build (task buildRust); it can also run alone. Requires the pinned NDK
# and the three Android targets listed in release/toolchain.json.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/.." && pwd)"
out="$here/signer/build/rust"
export CARGO_TARGET_DIR="$root/target"
exports=diagnostic-exports
features=()
if [[ "${1:-}" == --flat-prototype ]]; then
  # A concurrent diagnostic build must never read the prototype's native outputs.
  export CARGO_TARGET_DIR="$root/target/flat-lab"
  out="$here/signer/build/flat-lab/rust"
  exports=flat-prototype-exports
  features=(--features flat-prototype)
fi
profile="${RUST_PROFILE:-release}"
min_api="${MIN_API:-23}"

sdk="${ANDROID_HOME:-${ANDROID_SDK_ROOT:-$HOME/Android/Sdk}}"
revision=27.3.13750724
ndk="${ANDROID_NDK_HOME:-$sdk/ndk/$revision}"
grep -Fxq "Pkg.Revision = $revision" "$ndk/source.properties" || {
  echo "expected Android NDK $revision under $ndk" >&2
  exit 1
}

tools="$ndk/toolchains/llvm/prebuilt/linux-x86_64/bin"

# Keep host paths out of panic locations and native build IDs. Cargo otherwise
# embeds the absolute registry path even in the stripped release libraries.
cargo_home="$(readlink -f "${CARGO_HOME:-$HOME/.cargo}")"
export CARGO_HOME="$cargo_home"
export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$root=/winterlock"$'\x1f'"--remap-path-prefix=$cargo_home=/cargo"

# rust target, clang prefix, Android ABI
targets=(
  "aarch64-linux-android aarch64-linux-android arm64-v8a"
  "armv7-linux-androideabi armv7a-linux-androideabi armeabi-v7a"
  "x86_64-linux-android x86_64-linux-android x86_64"
)
for t in "${targets[@]}"; do
  read -r target clang abi <<<"$t"
  up="$(echo "$target" | tr 'a-z-' 'A-Z_')"
  export "CARGO_TARGET_${up}_LINKER=$tools/${clang}${min_api}-clang"
  export "CC_${target//-/_}=$tools/${clang}${min_api}-clang"
  export "AR_${target//-/_}=$tools/llvm-ar"
  (cd "$root" && cargo build --locked -q -p winterlock-admin --lib "${features[@]}" --profile "$profile" --target "$target")
  mkdir -p "$out/jniLibs/$abi"
  cp "$CARGO_TARGET_DIR/$target/$profile/libwinterlock_admin.so" "$out/jniLibs/$abi/"
  "$tools/llvm-strip" --strip-unneeded "$out/jniLibs/$abi/libwinterlock_admin.so"
  # Compare the callable UniFFI surface on the exact library packaged for each ABI.
  # A new JNI entry point also requires review. Host fixtures stay outside this bridge.
  "$tools/llvm-nm" -D --defined-only "$out/jniLibs/$abi/libwinterlock_admin.so" |
    awk '$NF ~ /^(uniffi_.*_fn_|JNI_OnLoad|Java_)/ {print $NF}' |
    LC_ALL=C sort | diff -u "$here/rust/$exports.txt" -
done

# The library for this computer, for the JVM unit tests of the bindings (signer/src/test)
(cd "$root" && cargo build --locked -q -p winterlock-admin --lib "${features[@]}" --profile "$profile")
mkdir -p "$out/host"
cp "$CARGO_TARGET_DIR/$profile/libwinterlock_admin.so" "$out/host/"

# The generator's templates find their config by a path relative to the crate's source, which a
# linked CARGO_HOME breaks: it runs with the real path, in its own target directory.
native="$CARGO_TARGET_DIR/aarch64-linux-android/$profile/libwinterlock_admin.so"
rm -rf "$out/kotlin"
(cd "$root" && CARGO_TARGET_DIR="$root/target/uniffi-bindgen" \
  cargo run --locked -q -p winterlock-admin --features bindgen --bin uniffi-bindgen -- \
  generate --library "$native" \
  --language kotlin --no-format --out-dir "$out/kotlin")
echo "built: $(cd "$out" && find jniLibs host kotlin -type f | sort | tr '\n' ' ')"
