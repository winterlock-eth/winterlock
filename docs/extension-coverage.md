# Extension user-story coverage

> Historical record. For the current contracts, assumptions and rehearsal, use the [release guide](README.md).

## Release decision

Keep distribution on hold until the candidate passes the reviewer journey and device checks below.
Counts describe test executions. Several journeys exercise the same code, so these counts cannot yield a percentage of user stories covered.

### Integrated redesign on release/extension-integrated

- The first integrated build at [9552661](https://github.com/winterlock-eth/winterlock/commit/9552661) combines main at 6197409 with PR #102 at 39e60dc. [Public CI](https://github.com/winterlock-eth/winterlock/actions/runs/49014291408) passed. The [first trusted run](https://github.com/winterlock-eth/relayer/actions/runs/49014293890) passed 63 of 64 web cases and all 10 installed cases. The batch guard test still expected the old opacity. Its two cases passed locally after matching the new disabled style. The immediate click and Enter checks remain in place.
- The [Chromium welcome tests](../app/e2e/extension-welcome.spec.ts) exercise all three choices, compare the rendered QR to the expected Safe address and check the existing Safe route through membership verification. The create path now follows the store instructions through payment of 0.5 USDC and checks the recipient balance. Tests use saved Sepolia state and a local relayer with a grant. They cannot establish that the public relayer has funds.
- The [installed lock test](../app/e2e/extension-lock.spec.ts) exercises two tabs, an idle alarm and a browser restart. The [recovery test](../app/e2e/extension-recovery.spec.ts) closes the original Chromium profile after a payment, restores into a fresh profile in slot 2, checks the same Safe, and verifies the next payment by nonce and recipient balance. The two web companion cases cover combined and separate pairing. Check the latest commit's complete results separately from the historical runs below.

### Evidence for release/extension-candidate at 14d8601

- [Public CI](https://github.com/winterlock-eth/winterlock/actions/runs/48979961459) ran 17 web cases in six files. These cover lock, settings, old setups, message checks, virtual board setup and phone pairing.
- [Trusted box1 run](https://github.com/winterlock-eth/relayer/actions/runs/48979983895) passed 63 local web cases in 26 files and six installed cases in five files, with no skips or flakes. The public cases are included in the 63. Of those 63, 21 cover admin moves and operations.
- The [runner](../app/scripts/regression.sh) uses saved Sepolia state, a local relayer, temporary packages with the virtual board and test companion enabled, and no live WalletConnect project. The installed tests launch browsers with the package loaded. Opening an extension URL does not exercise every toolbar or sidebar action.
- The additional Chromium lock test and the separate redesign trial below postdate this run. Neither is included in those 69 cases.

## User stories at the 14d8601 baseline

Each file name below refers to a [Playwright spec](../app/e2e/) with the suffix `.spec.ts`. Web tests drive the dev app in Chromium. The installed column only credits what the packaged tests actually exercise.

| User story | Local web evidence (case count) | Installed evidence and limits |
| --- | --- | --- |
| Make a wallet, send ETH, claim test USDC and pay fees | `admin-solo` (2) checks first use and the sponsored path | `extension-firefox` includes first wallet and ETH. The complete USDC reviewer journey is open in both browsers. |
| Recover from the words, replace a forgotten password, recognise an earlier owner | `admin-browser` (2), `earlier-setup` (3), `lock` (4) include a new browser, slot replacement, legacy setups, encryption migration and idle lock | `extension-again` (1) checks owner comparison across pages with staged session state. A complete installed restore and spend remains open. |
| Keep the transaction key in the browser and the admin key on a device | `admin-board` (2), `admin-setup` (1), `admin-sign` (1) cover virtual board and phone setup, replay refusal and signing | `extension` (1) exercises the USB chooser and virtual board. No physical USB or camera. |
| Keep both keys on the phone | `companion` (1) checks public browser state, replay refusal, cancellation, reload, retry, both message methods, occupied-slot replacement and a second payment from the original Safe | `extension-companion` (1) covers setup through the first payment in Chromium with the same Rust process and QR text. Real Android storage, camera, user approval and app restarts need a device. |
| Move the admin key, add or remove a browser, recover from conflicting requests | `admin-move` (10), `admin-ops` (11) exercise moves, interruptions, stale operations, refusal, retry, slot limits and duplicate warnings | Device stand-ins. A warning about duplicate slots does not prove prevention. |
| Join an existing Safe, find it and switch wallets | `admin-join` (2), `admin-find-safes` (2), `admin-switcher` (1) check membership, discovery against chain state and two Safes | No installed switch with an outstanding site request. |
| Change owners, sign with two browsers, verify a queue, cancel or undo a change | `admin-owners` (1), `admin-queues` (2), `admin-checked-queue` (1), `queue-trust` (1), `replace-cancel` (1), `safe-undo` (1) include restored copies, forged confirmations, last-key replacement and Safe configuration | Controlled queue and chain. No current live service or installed two-browser execution in this run. |
| Connect a site, review transactions and messages, reject, batch and disconnect | `admin-batch` (2), `approval-guards` (1), `message-guards` (1), `readable-calls` (1) cover request limits, Permit2, changed approvals, dangerous messages and decoding | `extension-dapp` (1) covers provider discovery, connect, send, signature requests, rejection and disconnect in Chromium. `extension-firefox` (2 total across rows) also covers discovery and a pending connection. |
| Check a recipient, amount and network, choose outside services | `recipient-checks` (2), `balance-changes` (1), `services` (6) cover look-alikes, warnings, transfers, simulations, settings, endpoint checks and privacy links | No production transfer on Ethereum, Optimism or Arbitrum. The [network configuration](../app/test/build-networks.test.ts) and [L2 fee tests](../app/test/l2.test.ts) cannot establish deployment readiness. |

## Checks to run before release

1. **Verify the final redesign.** Run the full trusted suite against the exact merged commit. Check the three [welcome choices](https://github.com/winterlock-eth/winterlock/issues/68) in both packages, including the backup challenge, Receive QR destination and network, and existing Safe membership. Follow the [store reviewer steps](../app/extension/store/README.md#test-instructions-for-the-reviewer) from a clean toolbar launch to a 0.5 test USDC send. Verify the quote, recipient balance and transaction result.
2. **Exercise recovery on the release artifacts.** Lock during a pending send, close the panel and restart. Require re-authentication, confirm the same Safe, reconcile pending state and verify that retry does not send twice. Restore in a second profile from the words, replace the old slot and verify the old copy cannot spend. Repeat on Firefox including closing its sidebar.
3. **Check each advertised device profile.** On physical USB, reconnect during pairing and refuse a signature. For [Android companion](../android/README.md#testnet-companion), use disposable data, scan in both directions, compare network, recipient and amount on the phone, cancel, restart the phone app, retry and verify exactly one transfer. Keep the experimental profile hidden outside the test build.
4. **Before enabling a network or integration**, run first use, fee quote, transfer, receipt, cancellation, RPC failure and wrong-chain refusal against its actual deployment. Keep live WalletConnect, live Safe service, relayer downtime and key exhaustion/renewal as separate checks. The [offline selection](../app/e2e/ci.ts) excludes live specs, WalletConnect and store screenshots. A saved Sepolia run supplies no production evidence.

## How to repeat the audit

Follow the [trusted runner instructions](../app/README.md#browser-regression-checks-on-a-trusted-second-host) with seven web workers and one installed worker. Record the commit, relayer hash and package flags. Retain the JSON summaries. Compare test titles and review changed assertions against the last approved commit. Discovery checks catch skipped cases and missing selected files, but removing a case from a file that still passes can go unnoticed. A renamed case needs review too. Repeating a green run under load is a separate reliability check.

From `app/`, use a saved passing report for the same tier. The comparison prints additions, exits nonzero for missing or unhealthy cases, and checks duplicates. It runs on demand. A passing result cannot detect weakened assertions within an unchanged title.

```sh
node e2e/compare-runs.ts /path/to/previous/ci-full.json test-results/ci-full.json
node e2e/compare-runs.ts /path/to/previous/ci-extension.json test-results/ci-extension.json
```

## Historical preview before integration

The added [installed Chromium lock test](../app/e2e/extension-lock.spec.ts) checks that locking one page hides backup words in another, the background alarm locks with all wallet pages closed, and restarting Chromium requires the password. It shortens the scheduled alarm after verifying it exists. It passed three times with a default testnet package. The candidate's installed suite then passed all seven tests with the test flags enabled.

The separate preview combines Max's `524d8d8` with the candidate changes adapted to that revision. It predates intervening fixes on main. Keep the candidate's tests and assertions when merging, especially the [Permit2 supply warning](https://github.com/winterlock-eth/winterlock/issues/89) and [site request timing](https://github.com/winterlock-eth/winterlock/issues/90). Comparing web reports showed 11 missing titles and ten additions. Ten pairs were terminology changes. The Permit2 case had no equivalent.

- With two existing assertions updated for the redesign, all ten installed tests passed locally. Three new Chromium cases exercised the welcome choices at 320 pixels. The two personal wallet paths compared the decoded Receive QR against the computed Safe address. The existing Safe path checked membership up to the ready state. These tests are in the separate preview patch until the UI lands.
- After initial selector updates, a diagnostic web run with a 25-second action limit passed 45 of 62. Six board move and recovery cases had the virtual board covering controls, including **Sign** and **Recover**. The balance estimate help target intercepted the link to network settings. Several other failures concerned changed markup, including message details and address grouping. The failure count includes both test and product issues.
- The [Android trial](../android/README.md#testnet-companion) supports enrollment, ETH and token transfers, cancellation, reviewed contract calls, personal messages and flat typed data. A lost phone can be replaced using the original admin words and an occupied slot. The [interop test](../android/testtool/tests/companion_android.rs) exercises the signer, QR collector and signature verification with disposable transfer data. The updated [CI job](../.github/workflows/tests.yml) runs the Rust interop test alongside the phone example. Android Gradle tests and device checks remain separate. The 12 words cannot recover the independent phone transaction key.

### What changed after diagnosis

In an isolated preview, the page now scrolls above the board dock and the network settings link stays clickable next to its help target. Tests follow the new markup and the backup helper no longer installs automatic unlocking during a password test. All ten admin moves passed with ordinary clicks. The hosted candidate and Max's branch have not received these preview changes.

The combined rerun passed **10 of 10 installed and 61 of 62 web cases**. The warning-list test stalled and was interrupted. Its pointer handling changed while that run was underway, so that run cannot certify the final patch. The warning-list case passed alone and the complete two-case recipient file passed twice in parallel with a 25-second action limit. This leaves an uninterrupted full run on the merged commit outstanding.

After rebuilding the phone example and WebAssembly with the shared Android request decoder, the companion web test passed again. The separate Sepolia Chromium build with the virtual board disabled passed the companion and lock tests. These runs used the Rust stand-in. The Android Gradle checks used the JVM. No handset or emulator participated.
