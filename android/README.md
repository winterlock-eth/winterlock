# Winterlock Signer for Android

**Host tests only for FlatSafeOwner.** No Android package supports the new signer yet. The APKs built here are diagnostics for the previous protocol. Do not enroll them, distribute them or enter real recovery words. The previous operating instructions remain in [Git history](https://github.com/winterlock-eth/winterlock/blob/baef8bb60588d6ad4a8f32b7ae4c279abc89adb7/android/README.md).

## Testnet companion

Use the [offline phone exercise](../docs/companion.md) with a fresh local Safe. The [candidate checks](RELEASE.md#candidate-checks) run the Rust review in separate processes across a payment, retry and cancellation. The harness supplies chain state and confirmation. No APK, camera or external relayer is involved.

### Storage and failure handling

The [JVM tests](signer/src/test/java/eth/winterlock/admin/FlatD6StoreTest.kt) exercise the encrypted file transaction with substitute sealing keys. They cover different failures than the [Anvil exercise](ci/flat-phone.mjs). Both use disposable test material.

In the existing companion store, Android Keystore seals the seed, salts, certificate budget and one-time use history together with
AES-GCM in `noBackupFilesDir`. The app locks updates, syncs the replacement file and directory,
authenticates its contents, retires the previous sealing key and reads the reservation back
before signing. A stale review cannot overwrite newer state. Rolling back just the ciphertext
after a successful signature fails because its sealing key has been deleted. This depends on
Android storage and Keystore semantics. Secure hardware is device-dependent. A compromised OS or a complete rollback including Keystore can invalidate these guarantees.

### Recover access after a lost phone

Retire the affected group on every chain using an independently available manager with the required rights. Verify the retirement on each chain. Generate new device credentials and a fresh tree. Never restore a one-time signing key or its log from backup. The phone does not implement this recovery flow.

## Layout

- The [shared review](../core/src/flat_offline.rs) checks the live registration, account, nonce and request fields.
- The [phone review](rust/src/companion_transfer.rs) derives the displayed transfer from the same immutable transaction.
- The [host process](testtool/examples/flat_phone.rs) signs only the direct ETH transfer and cancellation format without a refund.
- The [storage tests](../formal/flat-owner/SIGNING.md#offline-signer-tests) document the remaining assumptions.

## Build

You need JDK 17, the Android SDK (platform 35, build-tools 35.0.0), the NDK (27), and Rust with
the targets `aarch64-linux-android`, `armv7-linux-androideabi` and `x86_64-linux-android`.

```sh
cd android
echo "sdk.dir=$HOME/Android/Sdk" > local.properties
./gradlew assembleDebug          # signer/build/outputs/apk/debug/signer-debug.apk
./gradlew testDebugUnitTest      # the bindings on this computer's JVM
./gradlew lintDebug
cd ..
cargo test -p winterlock-core -p winterlock-admin
```

Keep diagnostics separate from releases. See the [offline release procedure](RELEASE.md) for reproducibility checks. Uninstalling the app erases its signing history and can destroy the transaction key.
