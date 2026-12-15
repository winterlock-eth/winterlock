# Winterlock browser extension

The extension brings Safe payment review into the browser. The [Android companion](../../docs/companion.md) lets the manager key stay on a phone. See [release requirements](../../docs/production.md) for the mainnet package.

## Package contents

The normal Manifest V3 package opens the Winterlock side panel with a notice that signing is unavailable. It ships no signing workers, site provider or public network configuration. No store release is authorized. [Package verification](store/README.md) covers the disabled archives.

## Local wallet exercise

After the [local app and contract builds](../README.md#flat-owner-on-local-anvil), run `npm run flat:wallet` in `app` with Node 24 and Playwright Chromium. It packages the ordinary create, unlock, wallet, token, Activity, send and receive screens for one disposable Anvil chain. The temporary extension has its own identity, announces chain 31337 even with the panel closed, and injects its provider only on `http://127.0.0.1` pages. Use a fresh profile and test funds only.

The check resumes a review before deployment, verifies the single-owner Safe, locks and unlocks through Settings, and asks for two site messages. It checks ERC-1271 acceptance, loss of access on navigation and refusal to display a receive address after the Safe code changes. It also changes recipient code after review, drops an ETH payment before delivery and checks that reopening sends identical signed bytes exactly once. Activity then lists the payment and the funding transfer. Sending through a site, importing an account, recovery and public networks are unavailable. The local package uses a separate identity so it cannot open an installed wallet’s storage.

### Sponsored side panel exercise

The trusted regression run also packages this panel with a local relayer (`VITE_FLAT_RELAYER`). From the reviewed relayer checkout, whose `winterlock/` resolves to this checkout, run `FLAT_RELAY_EXERCISE=extension npm run flat:browser`. The panel reaches Anvil through a proxy that passes only reads, so the relayer sends every transaction. The relayer creates the identity and Safe. Its first answer is lost, and reopening reviews the same wallet and finds the registration without a second request. After a payment review the test clears the device registration on Anvil, and signing refuses without recording a signature. One payment is included while the browser is closed before the panel hears back. After a restart **Check receipt** verifies it from the chain without sending again. Another payment never reaches the relayer. After a restart the check finds the nonce still open, and the resend delivers the identical signed bytes. Activity then lists both payments and the funding.

## Android companion

Follow the [local pairing instructions](../../docs/companion.md#pair-the-local-extension) for an unpacked Chromium build with Android Signer. Run `android/lab/run.sh --test-extension` from the repository root with the [Android lab dependencies](../../android/lab/README.md) to check both profiles.

## Build and load

```sh
cd app
npm run extension                 # WebAssembly, type check, vite build into dist-extension/, this folder's files
```

In Chrome, Edge or Brave: open `chrome://extensions`, turn on Developer mode, click "Load
unpacked" and choose `dist-extension/`. Pin Winterlock in the toolbar; its button opens the side
panel. After a new build, click the extension's reload arrow on `chrome://extensions`.

## Local site access

The temporary Chromium extension uses its session storage for the unlocked vault key and an alarm to expire idle sessions. Its content scripts run only on top-level `http://127.0.0.1` pages. A connected site can request the local Safe address, chain ID, personal messages and EIP-712 approvals. The member approves each request in the side panel. Navigation ends the connection. See [the wallet guide](../README.md#additional-development-controls) for the signature checks and limitations.

## Packaging checks

`npm run extension:zip` packages the ordinary disabled build for unpacked Chromium, the Chrome Web Store and Firefox. The Chromium store manifest omits the development key. Firefox uses the sidebar and its own manifest. The packer refuses tracked changes and sorts the files with fixed dates and permissions for reproducible packaging. No package is uploaded by these commands.
