# Offline phone rehearsal

Use a disposable local Anvil chain for both exercises. Neither requires an external RPC or a funded account.

- To use a physical phone, follow the [Flat Lab instructions](../android/lab/README.md). The debug APK holds the manager key. Choose whether the phone or the lab’s browser tab signs payments. The desktop page accepts audio replies. The wallet extension does not support pairing with this APK.
- The [Android payment check](../android/RELEASE.md#candidate-checks) runs entirely on the host. The standard APKs remain diagnostic.

## Host payment check

The [harness](../android/ci/flat-phone.mjs) uses the [same Safe fixture](../formal/flat-owner/d6.mjs) as the WASM rehearsal. It deploys a member, creates a single-owner Safe 1.4.1 on chain 31337, and grants the D6 credential permission to sign transactions for that Safe.

A separate [Rust process](../android/testtool/examples/flat_phone.rs) creates a fresh height-two tree with independent random public seed and secret. Only the public commitment goes into the grant. The test starts a new process for each request. The phone decodes the transaction, runs the shared offline review and displays the recipient, amount, nonce and cancellation status. The harness checks the display and supplies confirmation. The process refuses a changed display, locks the test journal, appends the reservation, syncs and reads it back before releasing the signature.

At nonce zero the test sends one wei. It checks an exact retry after restart and refuses a different payment on the cancellation leaf. At nonce one it holds a valid payment, executes a cancellation instead and verifies the held payment now fails. The recipient balance and Safe nonce are checked on Anvil. The test also removes the reservation log and verifies that the process cannot bind the same tree again with its binding still present.

## What remains

The fixture controls the chain observations, confirmation and process ordering. Host filesystem tests cannot establish the durability of a phone's storage, prevent a full rollback, or authenticate a QR request. See the [one-time signing assumptions](../formal/flat-owner/SIGNING.md) and [Android storage checks](../android/README.md#flat-d6-qualification). The separate lab exercises pairing and response transport. Independent authentication of live chain state, physical device qualification and wallet extension integration remain open. Never copy or restore a one-time tree. Retire its group on each affected chain and enroll fresh keys.
