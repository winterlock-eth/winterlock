# Winterlock Signer · Flat Lab

This debug APK exercises a FlatSafeOwner D6 signer on a disposable Anvil chain
(31337). The desktop runs the [local rehearsal](../../formal/flat-owner/d6.mjs)
and supplies the test manager, issuer and gas payer. The Android phone creates
a fresh transaction key. There is no import, migration, manager key on the
phone, public RPC or connection to a browser extension.

## Try it

1. Install **Winterlock Signer (Flat Lab)**, package `eth.winterlock.admin.flatlab`.
   Use a test phone with a secure screen lock. Unlock it with your PIN or
   password before starting. Never enter real keys or recovery words.
2. Run `android/lab/run.sh` on the computer. Open the printed loopback URL
   in Chrome or Chromium and leave the terminal running. Anvil starts when
   the page receives the public key. Refreshing the page resumes the same step.
3. Tap **Create or show test key**. On the computer click **Listen for audio**,
   grant microphone access, then tap **Play audio** on the phone. Start around
   quarter volume, 15 cm from the microphone. Stop playback when the page advances.
4. Choose **Scan request** on the phone and scan the desktop QR. Compare
   the Safe, owner, public key and registration fingerprint before approving.
   Send the registration back by audio. Registration moves no ETH.
5. Scan, review and return each signed reply by audio. The desktop executes
   a 1 wei payment at nonce 0, checks a byte-identical retry without executing
   it again, holds a 3 wei payment at nonce 1, then executes a zero-value
   cancellation to the Safe at nonce 1. The page checks the balance, final
   nonce 2 and rejection of the held payment. Signing a cancellation alone
   cannot guarantee it executes first.

A 1,704-byte signed reply takes up to 58.36 seconds. If packets are missing,
keep listening and replay the **same reply**. If the phone returns home,
rescan the same request and verify it shows an exact retry. The computer
uses its microphone and displays requests. It does not need a camera.
Anyone nearby may record a reply. Audio checksums and the registration
acknowledgment are public and do not authenticate the phone.

Stop the server with Ctrl+C. Use one fresh Flat Lab installation per
rehearsal. This disposable key covers only nonces 0 and 1. Never restore an
old snapshot or clear any other Signer package. There is no recovery path.

## Limits

The lab accepts host-supplied registration and nonce observations. Comparing
the two displays catches mismatches but cannot establish independent chain
state. Only direct ETH calls with empty data and zero refund fields and
the canonical Safe cancellation are supported. The phone pins the approved
registration and seals the usage journal in the existing CompanionStore.
It checks for stale approvals under lock and reads back the sealed reservation
before signing. See the [storage limits](../README.md#reusable-code).
This is a debuggable build with disposable test keys only.

## Build and test from a clean checkout

Use the [Android toolchain](../README.md#local-checks), Node 24, Foundry
and the project's WASM toolchain. From the repository root run

```sh
(cd app && npm ci && ./scripts/build-wasm.sh)
contracts/setup.sh
(cd contracts && forge build --skip script)
(cd android && ./gradlew --dependency-verification strict -PflatPrototype=true :signer:assembleDebug :signer:lintDebug :signer:testDebugUnitTest)
cargo test --locked -p winterlock-admin --features flat-prototype --lib
android/lab/run.sh --test
```

The APK is at `android/signer/build/flat-lab/outputs/apk/debug/signer-debug.apk`.
Omit the Gradle property for the ordinary diagnostics. The lab rejects the
existing preview, companion and upgrade flags. Its Rust feature, generated
bindings and APK outputs are separate.

The opt-in test uses the Kotlin session with disposable JVM sealing keys, the
real Rust bridge, the browser decoder and the local contracts. It feeds QR
text directly and drops one packet per reply at simulated 8 kHz. It checks
tampering, stale approvals and the complete six-step exercise. It does not
exercise Android Keystore hardware, a physical camera or room acoustics.
