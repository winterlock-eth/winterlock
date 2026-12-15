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

## Candidate checks

[Android Signer CI](../.github/workflows/android-signer.yml) runs on relevant pull
requests and pushes to main. Use **Run workflow** to rebuild a selected branch or tag.
The run records the selected SHA. It produces separate unsigned diagnostics and test
reports. Candidate promotion is disabled until the APK itself supports the flat owner.

- Two GitHub-hosted runners independently build both packages. Each checks the actual
  APK ID, version, permissions and debug flag. The comparison job checks both pairs.
- The test job runs Kotlin and Rust tests, lint, release tooling tests, upgrades and cold starts
  of both debug APKs on a disposable Android 13 emulator with its own ADB server.
- The payment job runs the phone’s Rust transaction review in a disposable host process.
  It installs a fresh independent tree under a FlatSafeOwner member on Safe 1.4.1,
  restarts the process between requests, executes an ETH transfer and cancels a held
  payment on local Anvil. The harness supplies chain observations and confirms the
  displayed fields. It exercises neither an APK nor the camera, Android Keystore or a relayer.
- Keep the unsigned APKs for diagnostics only. Signing and publication remain blocked.

For a local test, use an empty results directory with the pinned tools. The emulator
requires KVM and `system-images;android-33;default;x86_64`. From the repository root run

```sh
results=$(mktemp -d)
android/ci/checks.sh "$results"
android/ci/emulator-smoke.sh "$results/admin.apk" "$results/testnet.apk" "$results/upgrades"
contracts/setup.sh
(cd contracts && forge build --skip script)
(cd app && npm ci && npm run wasm)
RUNNER_TEMP="$results" android/ci/payments.sh
```

Use Node 24, Foundry and the [pinned Rust and WebAssembly tools](../app/README.md). No private service or credentials are required.

## Rehearse without release keys

Use JDK 17, Android build tools 35.0.0 and OpenSSL 3. From the repository root run

```sh
python3 android/release/rehearse.py testnet ../first/testnet ../second/testnet ../practice
```

This creates disposable Android and Ed25519 keys in a temporary directory, signs
the candidate and the manifest separately, checks both, then discards the private
keys. The rehearsal output uses a distinct policy, a placeholder extension version
and the `rehearsal` channel. Never distribute it. To test signature reconstruction,
use the unsigned APK from the second builder and the signed APK in `../practice/bundle`.

## Offline signing ceremony

The default policy deliberately has empty pins for identities awaiting approval.
Before tagging, have two maintainers independently review the public files in
[release/policy.json](release/policy.json). Each application ID has its own signing
history. Retain the published admin certificate and its existing alias
`winterlock-admin`. Provision a distinct release certificate for the companion
with alias `winterlock-signer-testnet`. Never promote a debug certificate.
Pin the SHA-256 of each certificate in DER form. Use a separate offline Ed25519
key for release metadata. Pin the SHA-256 of the **exact PEM file** exported with
`openssl pkey -in "$WINTERLOCK_METADATA_PRIVATE" -pubout -out "$WINTERLOCK_METADATA_PUBLIC"`.
Record the public key and its fingerprint on independent trusted channels.

Before preparing an admin update, the custodian can compare the public
certificate to the reviewed policy on the offline machine. Run
`android/check-admin-certificate.sh /path/to/keystore.p12` in a private
terminal to enter the password at the keytool prompt. For automation, pass
the path to an owner-only file containing the password on its first line.

```sh
android/check-admin-certificate.sh "$WINTERLOCK_ANDROID_KEYSTORE" \
  --password-file "$WINTERLOCK_ANDROID_PASS_FILE"
```

The script passes the file path directly to keytool and disables interactive
input in file mode. A zero exit status confirms the public certificate matches
the pin. Signing with the actual key still requires separate approval.

1. Choose a new version and advance the minimum version code per package beyond
   all previously published versions. Confirm extension compatibility and complete
   upgrade tests. Review the exact release commit, create a versioned tag, and
   independently authenticate the tag and commit on the offline machine.
2. Transfer the reviewed source including Git history, the candidate directory and
   the independent build to that machine. Check out the tag. Ensure the signing
   scripts and pins match the reviewed copies and use a clean, offline environment.
3. Set `WINTERLOCK_ANDROID_KEYSTORE`, `WINTERLOCK_ANDROID_PASS_FILE`,
   `WINTERLOCK_METADATA_PRIVATE` and `WINTERLOCK_METADATA_PUBLIC` to file paths
   outside the checkout. Use the selected package's keystore. Keep secrets readable
   only by their owner and out of logs, command arguments, CI and release files.
4. Only after approval run the following, supplying the actual tag, variant and
   tested extension version. Repeat `--extension` for additional compatible versions.

```sh
android/sign-release.sh "$variant" "$tag" "$candidate" "$independent" "$output" --extension "$tested_extension"
python3 android/release/verify.py "$output" "$variant" "$tag" "$WINTERLOCK_METADATA_PUBLIC"
```

5. Check the signed APK against the independent unsigned build as above. Transfer
   only the four files in the new output directory to a publication machine.
   Review the manifest and verify the tag, commit, version, certificate and
   compatibility list before publication. Keep the separately authenticated public
   key available to reviewers.

The manifest signature covers the exact bytes of `release.json`. Its trusted tag
must come from outside the bundle. Enforce the local version floor and refuse any
rollback, even with an otherwise valid old signature.

## Publication and recovery

After explicit release approval, publish the four identical files under
`<download-base>/<tag>/` and in the matching GitHub Release. Use a new directory
and a new release. Never overwrite an existing version or publish a debug build.
Verify the two public copies on the connected machine with a reviewed checkout.

```sh
python3 android/release/check_mirrors.py "$output" "$variant" "$tag" "$trusted_public_key" "$download_base"
```

Keep encrypted offline backups of both signing identities with separately held
recovery information. Rehearse restores in isolation and compare public fingerprints.
On a mismatch or suspected compromise, pause distribution, retain the evidence,
and notify users through independent channels. Never replace a key silently.
A lost Android signing key can prevent in-place updates. Preserve the installed
app and signing state while investigating recovery. A metadata key change needs
a new independently authenticated public pin and an explicit migration notice.

## Website assembly

The page at `/signer/` always identifies the historical 0.3.0 GitHub release
separately. It predates the signed manifest. The testnet companion is selectable
only after its own release passes verification. No debug APK belongs in this flow.

For each newly approved official bundle, place the public PEM in
`android/site/manifest-key.pem` and add a record to `android/site/releases.json`
with `variant`, `tag`, `commit` and `sha256` from the reviewed manifest. Keep
the latest approved release for each variant there. Keep prior versions available
through GitHub Releases. Place the four verified files in a directory named by
their tag under the bundle root. From the repository root run

```sh
SIGNER_BUNDLES=/path/to/bundle-root ./build-site.sh /path/to/fresh-site
```

With new bundles the site builder needs the same verification tools as the offline
reviewer. It copies only the four release files, verifies their signatures, pins
and checksums in staging, then exposes them under `/signer/downloads/<tag>/`.
A preview build suppresses downloads. Test the final hosting provider for APK
downloads before directing users to it. Verify the published bytes with
`check_mirrors.py` using the HTTPS URL ending in `/signer/downloads`.

## In-place updates

Run the [upgrade checks](UPGRADES.md) before approving a release.

Before public distribution, check [Android developer verification](DEVELOPER-VERIFICATION.md)
and record the certified-device installation results for each supported package.
