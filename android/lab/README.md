# Winterlock Signer · Flat Lab

The integration suite checks both Signer profiles against FlatSafeOwner on
Anvil (chain 31337). It reuses the 12-word setup and paper check, word pad,
encrypted companion store, camera and audio transport. The local browser page
uses the wallet’s D6 tree and signature history code. This page runs on its own. For the [local wallet extension](../../docs/companion.md#pair-the-local-extension), use a separate fresh setup. The extension keeps its browser payment key across restarts.

| Choose on the phone | Manager | Payment and cancellation |
| --- | --- | --- |
| Both keys on this phone | Phone | Phone |
| Only manager on phone | Phone | Browser tab |

The phone creates the manager from fresh words. It reconstructs
the initial plan at era 1 and checks the pairing request against it. Flat Lab
cannot sign an owner reset. Use the separate [two-chain browser exercise](../../app/README.md#rotate-and-recover-on-two-local-chains)
to review guardian and successor approvals. The manager directly
authorizes one D6 payment key for the displayed Safe, covering nonces 0 and 1.
The local server deploys the fixture and pays gas. It has no manager or issuer
key and cannot produce a payment signature. The lab accepts chain observations
from the computer. Comparing displays catches mismatches but cannot independently
establish live chain state.

## Try it

1. Install **Winterlock Signer (Flat Lab)**, package `eth.winterlock.admin.flatlab`.
   Use a secure lock screen. Unlock with a PIN or password before starting.
   The 0.2 build keeps its keys separate from the first lab’s temporary tree.
2. Run `android/lab/run.sh` on the computer. Open the printed loopback address
   in Chrome or Chromium and leave the terminal and browser tab open.
3. On the phone tap **Make new words**, choose a profile, write down the
   12 new test words and complete the paper check. Never use words from an
   existing wallet. The phone keeps a sealed public manager log. Its words
   stay off the computer and are never saved to the log.
4. Click **Listen for audio** on the computer and allow the microphone.
   Tap **Play audio** on the phone. Start around quarter volume, 15 cm from
   the microphone. Stop playback when the page advances. The computer reads
   the profile from the public setup. For browser payments, choose **Create
   the browser payment key** in that same tab.
5. On the phone tap **Scan pairing request** and scan the desktop QR.
   Compare the profile, Safe, owner, manager public key, payment key and
   registration fingerprint. **Pair and enable payments** signs both the
   D6 configuration and the payment key grant. Pairing sends no ETH.
   Return this single reply using **Listen for audio** and **Play audio**.
6. Review a 1 wei payment at nonce 0, an exact retry, a 3 wei payment held at
   nonce 1 and a zero-value cancellation at nonce 1. For phone payments, scan
   each QR and return each signed reply by audio. For browser payments, use
   the confirmation buttons in the original tab. The page checks the final
   balance and nonce, and that the held payment now fails. A signed cancellation
   only takes effect if it executes before the competing payment.

The pairing reply is 9,328 bytes (two proofs and the 8-byte deadline they sign) and takes up to 298 seconds. A signed payment
is 1,704 bytes and takes up to 58.36 seconds. Stop playback when
the page advances. If packets are missing, keep listening and replay the
**same reply**. Anyone nearby can record a reply. Audio checksums only detect
transport errors. The contract proofs authorize operations.

## Session limits

- The app closes a sensitive session when it goes into the background. To
  retry pairing, use **Type my words** with the same test words created by
  this installation and rescan the same request. The phone rejects a different
  grant. Paired phone payments require no word entry.
- Pairing approvals expire an hour after the phone's review. Until then a
  rescan returns the same reply; after that, rescanning the same request signs
  it again with a new deadline.
- Browser payments use IndexedDB and Web Locks for reservations. The vault
  key is ephemeral. Closing or refreshing the tab loses access to that tree.
  Keep the original tab open even while waiting for the phone.
- The manager words cannot recreate the transaction key or its signing
  history. Never restore an older signing snapshot. See the [storage
  limits](../README.md#reusable-code).
- Stop the server with Ctrl+C. Each fresh rehearsal needs a fresh
  Flat Lab profile. The APK supports one pairing per installation. This
  debug build has no legacy wallet import, public network or production
  extension integration.

## Build and test from a clean checkout

Use the [Android toolchain](../README.md#local-checks), Node 24, Foundry
and the project’s WASM toolchain. From the repository root run

```sh
(cd app && npm ci && ./scripts/build-wasm.sh && ./node_modules/.bin/playwright install chromium)
contracts/setup.sh
(cd contracts && forge build --skip script)
(cd android && ./gradlew --dependency-verification strict -PflatPrototype=true :signer:assembleDebug :signer:lintDebug :signer:testDebugUnitTest)
cargo test --locked --release -p winterlock-admin --features flat-prototype --lib
android/lab/run.sh --test
```

The APK is at `android/signer/build/flat-lab/outputs/apk/debug/signer-debug.apk`.
Omit the Gradle property for ordinary diagnostics. The lab rejects the existing
preview, companion and upgrade flags. Its native exports are checked separately.

The opt-in test runs both profiles through the Kotlin session with disposable
JVM sealing keys, the Rust bridge, the browser decoder, Chromium and Anvil.
It passes QR text directly and drops one packet per audio reply at a simulated
8 kHz. It does not exercise Android Keystore hardware, a physical camera or
room acoustics.
