# Rebuilding Winterlock Signer

Use a clean checkout of the exact source tag on Linux x86-64. The release builder
archives the selected commit into a fresh temporary directory, including the Gradle wrapper.
It rejects pending source changes. Build outputs belong outside the checkout.
The admin and testnet companion packages have different application IDs and signing histories.

## Toolchain

Use the exact versions in [release/toolchain.json](release/toolchain.json).
Set `JAVA_HOME` to the Temurin JDK and `ANDROID_HOME` to the SDK. Install the pinned
platform revision, build tools and NDK side by side. Install the Rust toolchain with
the three Android targets. The active toolchain can be named stable if it matches the pin.
Use Python 3.11 or later, Git and GNU tar. Use a clean build account without signing keys,
Gradle init scripts or local Cargo overrides.

From the repository root, build both variants with one command.

```sh
python3 android/release/build.py both ../first
```

Select `admin` or `testnet` in place of `both` for one package. Add `--offline`
after populating the Gradle and Cargo download caches. The Gradle wrapper must
also be cached before disconnecting. Each variant directory contains an
`unsigned.apk` and `build.json` with source ID, package, version, toolchain,
size, SHA-256, native library digests and hashes of the generated Kotlin bindings.

## Compare independent builds

Have a second builder check out the same commit at a different absolute path and
use separate Cargo and Gradle homes. Exchange the output directories only.
Run these commands from the same revision.

```sh
python3 android/release/compare.py ../first/admin ../second/admin
python3 android/release/compare.py ../first/testnet ../second/testnet
python3 -m unittest discover -s android/release
```

Require zero differences. The comparator checks each file against its recorded hash,
compares the APK bytes and metadata, and identifies changed ZIP members or container
differences. Investigate any discrepancy before signing.

## Check a published APK against source

First check the release metadata and the expected certificate fingerprint from an
independent trusted copy. Check the signature using the [Android build tools](https://developer.android.com/tools/apksigner).
For an APK produced by the signing script, align the rebuilt APK as the script does.
The signing script preserves zipalign’s layout with `--alignment-preserved true`.
Use [apksigcopier](https://github.com/obfusk/apksigcopier) 1.1.1 to transfer the published
signature to a temporary copy of the aligned rebuild. No private key is needed.
Run this in a fresh directory, with the paths set to the APKs under review.

```sh
export PATH="$ANDROID_HOME/build-tools/35.0.0:$PATH"
apksigner verify --verbose --print-certs "$published"
zipalign -P 16 4 "$rebuilt" aligned.apk
apksigcopier copy "$published" aligned.apk reconstructed.apk
apksigner verify --verbose reconstructed.apk
cmp "$published" reconstructed.apk
```

Stop if the certificate differs, a command fails or the bytes differ.
Older releases predate this procedure and have no reproducibility claim.

## Dependency updates

Gradle pins the wrapper distribution checksum and verifies dependency checksums.
Cargo uses the workspace lockfile. Update the toolchain record and corresponding
build settings together. Regenerate locks only during a deliberate dependency
update in a trusted environment. From `android/` run

```sh
./gradlew --write-locks --write-verification-metadata sha256 \
  :signer:assembleDebug :signer:assembleRelease :signer:testDebugUnitTest :signer:lintDebug
```

Review new dependencies and verify new checksums against trusted upstream artifacts
before committing. Gradle generates initial hashes from the local cache or downloaded
files, which cannot establish their provenance by itself. Keep strict verification
enabled for normal builds.
