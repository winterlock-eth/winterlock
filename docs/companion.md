# Offline signing with Android

The phone holds the manager key. Scan a QR code to review a request and play the approval back to the browser as audio. The payment key can stay on the phone or in the browser.

## Integration setup

Use fresh test words on Anvil (chain 31337). The [standalone lab](../android/lab/README.md) runs a scripted exercise in a browser tab. The unpacked extension lets you choose the recipient and ETH amount. Each requires its own setup. Standard APKs remain diagnostic and store extensions have wallet access disabled.

## Pair the local extension

| Choice in Winterlock Signer (Flat Lab) | Manager | Payments and cancellations |
| --- | --- | --- |
| Both keys on this phone | Android | Android |
| Only manager on phone | Android | Browser |

1. Build the [Flat Lab debug APK](../android/lab/README.md) and follow the [local wallet build](../app/README.md#flat-owner-on-local-anvil) through `npm run flat:local`. Leave Anvil running. Use a fresh browser profile and a fresh Flat Lab setup. Your phone must run the Flat Lab APK, package `eth.winterlock.admin.flatlab`.
2. Build the unpacked extension in another terminal. Run these commands from `app/` with Node 24 and the local wallet dependencies installed.

   ```sh
   NODE_ENV=development VITE_FLAT_WALLET=1 VITE_FLAT_RPC=http://127.0.0.1:8545 \
     VITE_FLAT_RELAYER='' npx --no-install vite build --mode development --outDir dist/phone
   node scripts/build-extension.mjs dist/phone
   ```

3. In Chromium, open `chrome://extensions`, enable developer mode and load `app/dist/phone` unpacked. Open Winterlock, choose **Pair Android Signer** and set a browser password. **Open companion in a tab** gives the QR more room. The extension connects to Anvil on the browser computer at `127.0.0.1:8545`. For a remote development machine, use an SSH local port forward to its loopback interface. Keep Anvil off the public network.
4. On the phone, choose **Make new words**, select the payment profile and finish the paper check. Keep those words on the phone. Choose **Listen for audio** in the extension and allow microphone access. Tap **Play audio** on the phone. Check the profile and manager public key, then choose **Prepare pairing**.
5. Scan the extension QR with the phone. Check the profile, Safe, owner, manager public key, payment key and registration fingerprint on both screens. Approve on the phone and return both approvals by audio. Hold **Verify and enable payments**. The extension verifies both approvals before it deploys the Safe and checks the resulting grant on chain.
6. Choose **Add 1 test ETH**. Prepare a transfer to a local address without code. Once prepared, the request is fixed at that nonce. For phone payments, check the QR on Android and return the signature by audio. For browser payments, hold **Sign payment**. The extension saves the signed payment for later submission. Hold **Send payment** to execute or choose **Review cancellation** and sign the cancellation. A cancellation sends zero ETH to the Safe itself. Whichever executes first wins.

The pairing reply takes up to five minutes. A payment reply takes up to a minute. Stop listening to turn off the microphone. If interrupted, reopen the same extension profile and replay the same reply. To repeat a lost pairing reply, follow the [phone retry steps](../android/lab/README.md#session-limits). The extension can reopen a pending request and check an executed transaction without submitting it again. Keep the same Anvil instance running.

**Limits.** This pairing authorizes direct ETH payments and cancellation on chain 31337 at Safe nonces 0 and 1 only. After that, start a fresh session. It has no renewal, site signing, relayer or fallback key. The local computer supplies chain state and sees signatures during simulation. Anyone nearby can record a signed reply. Never copy or restore a payment tree. Recovery words cannot recreate its signing history.

## Automated extension check

After the [Android lab build](../android/lab/README.md), run `android/lab/run.sh --test-extension` from the repository root. The test installs a temporary Chromium extension, decodes its QR module grid with Android's ZXing library and feeds Kotlin audio samples to the browser decoder through a simulated microphone. It drops a packet, retries after a restart, rejects damaged replies and checks the recipient balance after payment and cancellation. The test uses JVM substitutes for Android Keystore. It does not measure camera focus, room acoustics or physical storage durability.

## Host payment check

The [harness](../android/ci/flat-phone.mjs) uses the [same Safe fixture](../formal/flat-owner/d6.mjs) as the WASM rehearsal. It deploys a member, creates a single-owner Safe 1.4.1 on chain 31337, and grants the D6 credential permission to sign transactions for that Safe.

A separate [Rust process](../android/testtool/examples/flat_phone.rs) creates a fresh height-two tree with independent random public seed and secret. Only the public commitment goes into the grant. The test starts a new process for each request. The phone decodes the transaction, runs the shared offline review and displays the recipient, amount, nonce and cancellation status. The harness checks the display and supplies confirmation. The process refuses a changed display, locks the test journal, appends the reservation, syncs and reads it back before releasing the signature.

At nonce zero the test sends one wei. It checks an exact retry after restart and refuses a different payment on the cancellation leaf. At nonce one it holds a valid payment, executes a cancellation instead and verifies the held payment now fails. The recipient balance and Safe nonce are checked on Anvil. The test also removes the reservation log and verifies that the process cannot bind the same tree again with its binding still present.

## What remains

The fixture controls the chain observations, confirmation and process ordering. Host filesystem tests cannot establish the durability of a phone's storage, prevent a full rollback, or authenticate a QR request. See the [one-time signing assumptions](../formal/flat-owner/SIGNING.md) and [Android storage checks](../android/README.md#flat-d6-qualification). Independent authentication of live chain state and physical device qualification remain open. Never copy or restore a one-time tree. Retire its group on each affected chain and enroll fresh keys.
