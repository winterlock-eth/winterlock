# Winterlock Signer for Android

The offline phone can manage access while the browser signs payments, or it can sign both kinds of approval. The [pairing guide](../docs/companion.md) covers the QR request, audio response and on-device review.

## Package compatibility

**The plain package cannot sign.** The testnet package (`-PcompanionPhone=true`) is the signer
under development, for test networks only. Do not install either over a working wallet,
distribute them, or enter the words of a wallet with real money. The existing package
identities and versions are retained for offline build and replacement tests.
Clearing app data or uninstalling an older signer can destroy keys.

[MainActivity](signer/src/main/java/eth/winterlock/admin/MainActivity.kt)
shows the package name label, a warning, the build version and a fixed public
QR sample from Rust. It never opens existing logs, sealed files or Keystore
aliases. It has no signing flow and never requests camera access.

[SignerActivity](signer/src/main/java/eth/winterlock/admin/SignerActivity.kt) is the testnet
signer. It scans the extension's requests, shows what they ask, and answers with a QR code, or
with sound for a single signature ([request format](../docs/signer-protocol.md)).
[wallet.rs](rust/src/wallet.rs) reviews and signs. It covers payment keys, key types, ending
keys, transactions, messages, a change of the recovery words, and taking over a wallet after a
guardian's release. A phone set up as a guardian holds one guardian key and no wallet: it signs
its enrolment and a release, and nothing else. One-time trees (kind `08`) are not built.
It has its own directory and Keystore aliases, and never opens an earlier version's data.
The words are never stored. Straight after setup their key stays in memory until the app is
left, so that the request for this phone's own payment key can be scanned without typing the
words again. Every other management request asks for the words. The camera permission is asked
for before any words exist, so that Android's question never interrupts that first scan.
A payment key has the type its grant names: leanSPHINCS-f, or leanSPHINCS:160-v1 (experimental),
whose replies are about half as long again (6,812 bytes for a signature, against 4,660). The
manager's key and a guardian's key stay leanSPHINCS-f. The words also give a payment key of their
own, of type leanSPHINCS:160-v1: the phone registers it when asked and replaces it with the words,
and never pays with it. Times on a phone for the new type are not measured yet.
Its stored state has the mark `WLP4`. Earlier test builds wrote `WLP1` to `WLP3` for an earlier
member contract and another path from the words to the manager's key. This build refuses their
state and says so. Such a phone needs its app storage cleared, which ends its test keys.

In both packages the camera permission limit and the network and backup exclusions remain.

The [Flat Lab build](lab/README.md) is a separate, opt-in debug installation
for Anvil (chain 31337). It shares this Android project and has its
own activity, storage and native export list. It cannot build a release variant.

## Reusable code

- The [Rust bridge](rust/src/lib.rs) keeps the word phrase and SeedQR
  codecs, word lookup and multipart QR transport. The build compares the
  generated native functions of each ABI with the
  [reviewed export list](rust/diagnostic-exports.txt).
- The [QR self-test](testtool/www/index.html) draws and reads a fixed sample
  entirely in the browser. The tool exposes only QR rendering and scanning.
  Run `android/testtool/build.sh` and serve `android/testtool/www` locally.
- The [review code](rust/src/companion_transfer.rs) derives transfer details
  from an immutable Safe transaction. Token, raw-call, refund and message
  review tests exercise parsing in isolation.
- [CompanionStore](signer/src/main/java/eth/winterlock/admin/CompanionStore.kt)
  and its Android Keystore adapter remain available for storage tests. The
  store locks updates, syncs the replacement file and directory, authenticates
  and compares the plaintext, retires old sealing aliases and reopens the
  committed bytes before delivering them to the caller. A file-only rollback
  then fails. A compromised OS or rollback of the whole device and Keystore
  is outside this guarantee. Secure hardware depends on the device.

## Flat D6 qualification

The default checks use disposable host fixtures. The [JVM tests](signer/src/test/java/eth/winterlock/admin/FlatD6StoreTest.kt)
run the [fixed D6 fixture](testtool/examples/flat_d6.rs) against real file
transactions, AES-GCM and process locks with substitute sealing keys. They
cover deletion, replacement, stale requests, interruptions, exact retries and
competition between processes. [Upgrade tests](UPGRADES.md) separately exercise
the platform Keystore on a disposable emulator.

The [Anvil exercise](ci/flat-phone.mjs) launches the
[host phone process](testtool/examples/flat_phone.rs) with a fresh independent
tree. It uses [shared review](../core/src/flat_offline.rs) for a direct ETH
payment and cancellation without a refund. The harness supplies chain state
and confirmation. It does not qualify APK signing, camera transport or Android
storage. See [offline signer assumptions](../formal/flat-owner/SIGNING.md#offline-signer-tests).

## Local checks

Use JDK 17, Android SDK 35, build-tools 35.0.0, NDK 27.3.13750724 and Rust
targets `aarch64-linux-android`, `armv7-linux-androideabi` and
`x86_64-linux-android`. Set `JAVA_HOME` and `ANDROID_HOME` as described in the
[build notes](RELEASE.md). From the repository root, run

```sh
cargo test --locked --release -p winterlock-admin -p winterlock-admin-tool --all-targets
cd android
./gradlew --dependency-verification strict :signer:testDebugUnitTest :signer:compileDebugAndroidTestKotlin :signer:lintDebug
```

These checks do not install anything. The full
[candidate checks](RELEASE.md#candidate-checks) also cover reproducibility,
package metadata and the separate disposable emulator and host-chain jobs.
