# Winterlock signer app

Winterlock pairs a Safe with a signer whose keys can change independently. The browser handles payment review and can store the manager and payment keys separately. An [Android phone](../docs/companion.md) can take either the manager role or both roles.

## Build and network selection

The signing flow requires an explicitly configured chain 31337 build. Use fresh keys and test ETH there. The standard packages ship without signing workers, a site provider or public network settings. See [mainnet release requirements](../docs/production.md).

Use a separate, fresh browser profile for each exercise. Wallet startup rejects a profile containing keys from a different setup before it opens the vault. The [Android companion](../docs/companion.md#pair-the-local-extension) requires the Flat Lab debug APK and a direct local development wallet. There is no import, migration or hardware signing path. The signing workers accept only the device and manager operations covered by [the boot tests](test/flat-boot.test.ts).

The separate design catalog (`npm run play`) uses synthetic Safe accounts and a local RPC fixture. Safe checks, queue details, owner lists and call previews there are read-only. The ordinary local wallet below exercises the actual signing workers.

## Flat owner on local Anvil

The [flat v1 candidate](../formal/flat-owner/FREEZE.md) runs with fresh test keys on a local development chain. It creates a signer and a single-owner Safe. The manager grants a reusable device key permission to sign payments and messages for that Safe only. The existing vault encrypts both keys and the app records each signature digest before signing. These local keys have no recovery phrase.

The [manager worker](src/core/flat-manager-worker.ts) opens one leanSphincs-f key with its recorded ERC-8499 derivation. It checks the public material on reopen and accepts only profile configuration, grants and group retirement. A failed reopen clears the old key. Device signatures and one-time trees stay with the device worker. [Address prediction](src/lib/flat-address.ts) uses the initial public manager key, the [pinned member template](../contracts/flat-owner.json) and the exact proxy creation code returned by the Safe factory. Rotating a manager does not change the initial member or Safe address.

With Foundry and the [app build tools](#run) installed, start from the repository root.

```sh
contracts/setup.sh
(cd contracts && forge build --skip test --skip script)
cd app
npm ci
npm run wasm
npm run flat:local
```

### Ordinary wallet screens on local Anvil

With `npm run flat:local` still running, use a fresh browser profile. In another terminal run

```sh
cd app
VITE_FLAT_WALLET=1 VITE_FLAT_RPC=http://127.0.0.1:8545 npm run dev
```

Open the root page and choose **Create a new wallet**. The password protects the manager and reusable device keys in this browser. Check the owner and Safe addresses before holding to create. An interruption returns to the same review. Reopening an enrolled wallet only reads the local chain. The home screen shows the ETH balance, the tokens the wallet knows with a page for each, the Safe address and the last verified transfer result. **Activity** lists the wallet's settled payments and the ETH and token transfers into the Safe over the last 10,000 blocks. Test tokens have no price, so no dollar values appear. These screens only read. Settings includes password and lock controls. There is no backup, import or migration. Keep only disposable test funds here.

This mode requires chain 31337 and Safe 1.4.1 artifacts from the build above. The app checks the pinned owner and verifier code, the locally built Safe contracts, the proxy and singleton, the sole owner and threshold, modules, guard, fallback handler and device authorization. A conflicting signing profile blocks opening.

Choose **Send** for an ETH payment to an address without code. Review the exact amount, recipient, local chain, Safe nonce, signing key and maximum fee. The wallet checks the local address book, earlier recipients and warning lists. An active D6 key must be used at its assigned nonces. Holding to sign seals the transaction before simulation. A failed delivery blocks new transfers and opens the pending transaction instead. **Check receipt** reads the chain. Resending uses the same signed bytes. Use the additional development controls below for held payments, cancellations or cosigned transactions. Release builds reject this flag.

Run `npm run flat:wallet` with Node 24 and Playwright Chromium for the [side panel exercise](extension/README.md#local-wallet-exercise), including message approval. It starts another disposable chain and removes its temporary extension and profile when done.

### Ordinary wallet on the test networks

A development build with `VITE_FLAT_NETWORKS=testnets` runs the same wallet on Base Sepolia, Arbitrum Sepolia or Sepolia instead of Anvil:

```sh
cd app
VITE_FLAT_WALLET=1 VITE_FLAT_NETWORKS=testnets npm run dev
```

**Create a new wallet** asks for the network first, Base Sepolia preselected, with the relayer's free setups left today and what a new wallet comes with: test ETH for its fees and test USDC, and how many are left today. The wallet works on that network only: its owner and Safe addresses are the same on each, but a second network for the same wallet isn't supported. Home, the reviews and Receive name it. Home lists the ETH and each token of the network's list (the send form's, [flat-tokens.ts](src/lib/flat-tokens.ts)) that the Safe holds. Every setup and payment goes through the relayer, https://relayer.offbearin.gs unless `VITE_FLAT_RELAYER` names another https origin or one on 127.0.0.1. The browser only reads the network, through [chains.ts](src/lib/chains.ts)'s public RPC or `VITE_FLAT_RPC_84532`, `VITE_FLAT_RPC_421614` or `VITE_FLAT_RPC_11155111` (https, or 127.0.0.1). Before any write or signature it checks the node's chain id and, in one call, the code at the manifest's seven shared contracts and deployer and at Safe's canonical v1.4.1 contracts ([flat-networks.ts](src/lib/flat-networks.ts)). A relayer refusal shows as one sentence, and a refusal with a wait holds the same request back until then without signing. Nothing is retried by itself. The relayer's fee is paid in ETH. A new Safe's first setup brings the relayer's first ETH for it, as the setup transaction's value, while the relayer has some to give that day; otherwise the Safe needs test ETH to pay. The build refuses `VITE_FLAT_RPC` and every public-network flag, and release builds refuse it.

Run `RELAYER_DIR=/path/to/relayer npm run flat:testnets` with Node 24 and Playwright Chromium for the side panel on a loopback Anvil with Base Sepolia's chain id, Safe's canonical code and the shared contracts at their real addresses, and the relayer checkout's testnet mode with one free setup a day, 0.01 ETH of first ETH and 2 test USDC (its price feed and L1 fee oracle are stand-ins named by the relayer's local-run settings; the test USDC is a stand-in at its real address). It sets up a wallet that receives nothing but the first ETH and the test USDC, checks that Home lists both, pays through the relayer from the first ETH alone, waits on the pending screen until it shows the payment paid by its own checks, then a second profile meets the daily cap. `FLAT_TESTNETS_VERBOSE=1` shows the relayer's output; `FLAT_TESTNETS_SHOTS=<dir>` keeps screenshots of Home, the pending screen and the paid payment.

`npm run flat:testnets:phone`, with the same `RELAYER_DIR`, runs a wallet whose keys the offline phone holds on local copies of all three networks. The phone is the signer app's own Rust core as it ships, without the feature that signs for local chains, so it derives the wallet's Safe itself, and each approval asserts that it is the wallet's. On Sepolia: setup, an ETH payment with the relayer's fee, a USDC payment, a cancellation, and a site's messages, made by the wallet's request and reply code because this build has no provider for sites. On Arbitrum Sepolia and Base Sepolia: setup and one payment each. The Sepolia copy runs Glamsterdam's gas rules.

`npm run flat:testnets:devices` runs two browser profiles that pay from one wallet, on the same copies: the second joins with a code from the first, both compare the address and eight words, the wallet's manager key adds it (in the first browser, or on the phone's Rust core), both pay with keys of their own, and the first removes the second, which then joins again. It needs a relayer checkout with `POST /flat/device` and `POST /flat/remove`. After `--` it takes chain IDs, and `browser` or `phone` for where the manager key is.

`npm run flat:live` is the same on a test network itself, run by hand only: Base Sepolia, or Sepolia with `FLAT_LIVE_CHAIN=11155111`, and with `FLAT_LIVE_PAYMENTS=2` it pays twice. A build with no endpoint of its own (chains.ts's public RPC and the hosted relayer) sets up a new wallet through the side panel, checks on chain that the Safe received the relayer's first ETH (and its test USDC, if given), then pays 0.0001 ETH to 0x…dEaD from it and waits on the pending screen, which checks again by itself, until the payment is final. It reads the relayer's `GET /` first and stops unless the network is served with setups left today; for first ETH it waits up to 20 minutes. The panel's requests to the RPC must be reads. It sends one setup a run and two in all, counted in `FLAT_LIVE_LEDGER` (default in the temporary directory). The browser profile, with the wallet's keys, is trashed at the end. `FLAT_LIVE_DRY=1` stops at the setup review, before anything is sent; `FLAT_LIVE_SHOTS=<dir>` keeps a screenshot of each screen. `scripts/flat-live-relayer.mjs` runs a relayer checkout (`RELAYER_DIR`) on this machine for the live test networks instead, paid by a test account (`FLAT_LIVE_FUNDER_KEY`, in the environment only) that gets back what is left. With the file it writes in `FLAT_LIVE_STATE`, `npm run flat:live` uses that relayer, and `npx vitest run test/flat-live-networks.test.ts` takes wallets through further devices, payments, a removal and a change of the recovery words on all three networks.

### Android companion on local Anvil

With a fresh profile and no relayer, **Pair Android Signer** opens the [QR and audio flow](../docs/companion.md#pair-the-local-extension). The phone holds the manager key. Choose on the phone whether it or the browser signs payments. Both choices limit payments to two Safe nonces. The browser has no reusable fallback for this profile.

### Additional development controls

For the separate development fixture, run `cd app && VITE_FLAT_RPC=http://127.0.0.1:8545 npm run dev` in another terminal. Omit `VITE_FLAT_WALLET` and open `/#/flat`. Add test ETH and send a payment to another local address. The browser simulates the full signed Safe execution and checks its receipt. You can also sign a message and verify it through the Safe, then reload and unlock to reopen the same wallet.

Choose **Enroll D6 tree** to use WOTS for the current and next Safe nonce. The manager grants the tree transaction rights for this Safe only. Messages stay on the reusable device. After the two nonces, the review shows that the reusable key will sign payments again.

Choose **Sign without sending** to keep a signed payment encrypted in this browser. You can reopen and send those exact bytes. A different payment cannot spend the second leaf at this nonce. **Review cancellation** prepares a zero-value call from the Safe to itself. It consumes the nonce if it executes first. A signature, a local deletion or a failed submission cannot cancel a payment. Sponsored cancellation can cost a refund. D6 quotes currently use the reusable proof estimate.

Choose **Replace device key** to retire the whole group, including its tree, and install a new scoped device in one transaction. Reopen after an interruption. If only retirement landed, the encrypted replacement record lets the wallet finish the exact intended grant. Both addresses stay the same. Old messages and unexecuted tree approvals stop verifying when retirement lands. Use **Enroll D6 tree** again for fresh keys. The development wallet needs the local manager to survive device loss. Losing the whole profile also loses that manager.

The helper starts a disposable node on 127.0.0.1 port 8545. An unlocked Anvil account pays for gas. The locally built Safe v1.4.1 factory can have different compiler metadata and CREATE2 addresses from public releases. The browser checks the pinned flat runtimes and trusts the local Safe deployment. The helper also deploys the verifier and the adapter of the experimental leanSPHINCS 160 profile ([listing](../contracts/flat-leansphincs-160.json)). A new wallet's payment key is of that profile, and its manager key is a leanSphincs-f key. The default release packages exclude this route. Without `VITE_FLAT_NETWORKS=testnets` the flat wallet accepts only local Anvil networks.

For sponsored setup, use a compatible local service on disposable Anvil chain 31337. Set `VITE_FLAT_RELAYER=http://127.0.0.1:PORT` and `VITE_FLAT_RPC` to the corresponding node when starting Vite. In an empty development profile choose **Create a new wallet**. After a reload, unlock and choose **Open local wallet**. The browser only needs read access to the node. A separate sponsor creates the identity and Safe, installs the scoped device and funds the first grant with 1 test ETH. Replacement keeps both addresses and receives no further funding. The test sponsor charges no setup fee.

Review the ETH refund estimate and recipient before signing. Both payment routes encrypt signed bytes in IndexedDB **before simulation**, since a simulation discloses a usable signature. After an interruption choose **Check the chain without retrying**. A refusal leaves the approval live. If the nonce advanced, the wallet looks for the Safe's own event for the signed transaction (`ExecutionSuccess` or `ExecutionFailure` with its Safe transaction hash) in the chain's recent logs, and takes the transaction that carries it with its receipt and refund, whoever sent it and however it reached the Safe ([`flat-receipt.ts`](src/lib/flat-receipt.ts)). Where the logs show none, it searches historical nonce state for the first block that used the nonce and takes the Safe's event at that nonce's place in the block. It distinguishes payment, cancellation, failure and another transaction using the nonce. Missing historical state or an ambiguous execution keeps the record pending: an RPC that is not an archive node and refuses old state gets a message that says so.

In a build with a relayer, a payment can also go out from an ordinary account of the person's own ([`own-send.ts`](src/lib/own-send.ts)). It is always their choice, never what the wallet does when the relayer fails. On the review, **Pay the network fee from my own account** gives a review without a fee. The hold then only signs (gasPrice 0, no refund receiver), and the payment waits on the pending screen. There, **Send it yourself** checks the saved transaction again and hands out the network, the Safe's address and the data: to copy, or as a link to the site's sending page ([`send/`](../send)) where the build names one with `VITE_SEND_PAGE`. A payment signed for the relayer can go out the same way without a second signature. The Safe then still pays the signed fee to the relayer's account. A build that names another relayer than the one a payment was signed for still hands that payment out, and its pending screen says that the fold is the way: there is no resend and no relayer's cancellation for it. On the pending screen **Cancel tx** reviews a cancellation through the relayer, also for a payment signed for the own account, and the fold has **Cancel from my own account**. The wallet reads the outcome from the chain, by the Safe's own event for the signed transaction: whoever sent it, and however it reached the Safe. Nobody tells the wallet the hash of a transaction that the own account sent, so it searches the chain's logs for that event ([`flat-receipt.ts`](src/lib/flat-receipt.ts), `executionInLogs`): 24 requests a check, half of them through the newest blocks and half through the first blocks after the signing, and while the wallet is open each check goes on upwards from where the last one stopped. Where that doesn't reach it and the RPC keeps no old state, the check says how many blocks are read so far, and the pending screen takes the transaction's hash by hand: in the fold while the nonce is open, and by itself once the nonce is used. The Safe's event in that transaction has to name the payment, or the payment that a cancellation was for.

Three management calls can go out the same way ([`own-manage.ts`](src/lib/own-manage.ts), [`screens/own-manage.tsx`](src/screens/own-manage.tsx)): the removal of a device, a new device's key, and a change of recovery words. Their screens have the fold **Send it yourself**, closed until the relayer fails or refuses; the wallet never takes that way by itself. **Sign and prepare it for my account** runs the screen's own flow on a connection without a relayer. It signs as usual, with the manager key here or on the phone, and where the flow would send, the fold shows the network, the address (the wallet's signer contract, or Safe's batch contract for several calls) and the data, with the time until which it is valid: an hour from the signing, and anyone who has the data can send it until then. **Check the chain** runs the flow again without signing anything, and hands the call out again until its deadline. Once the chain shows the change, the screen goes on as after the relayer's transaction. While a prepared call shows, the review's lines say that the account that sends it pays the network fee. A prepared call can't be withdrawn: it stays valid after the screen is left, until its deadline or until another change to the wallet's keys lands first. A removal of more than four keys goes out in rounds, each signed after the one before is on the chain. A change of words goes out network by network, one call each, as it was approved: the start screen has a fold for every network whose approval waits and whose wallet exists, and its list says which networks have the new words. Where the wallet isn't set up on a network yet, the change includes its creation, and only the relayer sends that. Where an approval's deadline has passed, the change goes on from its start screen as before, and only that network is approved again. The browser remembers, with the unfinished change, that a network's call was handed out and until when: as long as it can still be sent, **Make other new words instead** is not offered, since that call would put the network under words that the new change doesn't know. After a network's call landed, the screen reads every network again, and shows the change as done only where each chain shows its new words. A shared Safe's payment key has no such fold.

An outcome is recorded only once its block is final on the chain ([`flat-chain-params.ts`](src/lib/flat-chain-params.ts)): at or under the chain's `safe` block on Sepolia, Arbitrum Sepolia and Base Sepolia, or a set number of blocks deep where the RPC doesn't answer that tag. On the local chains a mined outcome is final. Until then the pending screen says what the transaction did and in which block, such as "Paid in block N", and checks that transaction again by itself every 20 seconds while it is open, as **Check receipt** does at once, without a search through old state. These checks only read: nothing is resent or signed by itself. If a reorganization removes it, the payment is pending again, never lost: the wallet can resend the same bytes or cancel. The wallet's reads of logs go through [`log-range.ts`](src/lib/log-range.ts): requests within each chain's `eth_getLogs` cap (201 blocks on Base Sepolia's RPC, 1,000 where unknown), halved when the RPC refuses a range, and never before the block the wallet recorded before its contracts existed.

**Check and retry if needed** can send only the same bytes after checking the current nonce, registration, funds and simulation. The sponsor must also report an explicit missing record (HTTP 404). While the payment is open, **Review cancellation** signs a new same-nonce cancellation. The original can still execute first. **Review device retirement** invalidates the device and sibling tree even if the sponsor lost the payment. The wallet verifies the original signing rows have changed at the still-open nonce or checks which transaction won. No local action can erase an unresolved approval. The encrypted history retains both signatures and the last verified outcome. These checks trust the RPC's answers. The finality rule is tested on Anvil with a 3-block depth and a reorganization; the flat wallet still runs only on local chains.

Run `FLAT_OWNER_TESTS=1 npm test -- test/flat-d6.test.ts test/flat-tree.test.ts` or `npm run flat:browser` with Playwright Chromium installed. Chromium signs and cancels, reopens a held payment, verifies that retirement invalidates it at an unchanged nonce, enrolls a fresh tree and pays. The direct test races two tabs for the same payment leaf.

Run `npm run flat:extension` with Node 24 and Playwright Chromium to exercise the [flat side panel](src/screens/flat-sites.tsx) in a temporary development build. The test starts its own loopback Anvil and opens a fresh browser profile. A local page discovers Winterlock through EIP-6963, requests the single-owner Safe, and asks for a personal message and EIP-712 signature. The test checks both signatures with that Safe and verifies loss of access after navigation. The page then sends a test-token payment and a token approval, which the panel reviews and the chain executes, and requests the wallet refuses or the member rejects. `npm run flat:wallet` also loses one approval's delivery: the page hears that the outcome is pending, the wallet refuses its next transaction, and the member cancels the signed one on the pending screen.

The [flat listener](src/lib/flat-dapps.ts) uses the browser’s top-level origin and tab. Hold to approve each connection, signature and transaction. The panel checks the Safe owner, threshold and device registration before signing with the reusable device. The Safe must accept the signature before the page receives it. This route refuses 32-byte personal messages and requires a signed local chain ID in typed messages. Connections stay in memory and end when the page navigates, the wallet closes or another wallet operation takes over the screen.

A connected page's `eth_sendTransaction` is [one call from the Safe](src/lib/flat-site-tx.ts). `from` must be the connected Safe, `to` an address (no contract creation) and `chainId`, if present, the wallet's chain. The wallet ignores the site's gas, fee and nonce fields and refuses any other field. Exactly `transfer(address,uint256)` with value 0 on a token the wallet lists is reviewed as a token payment, anything else as a call with its balance changes and warning-list hits. The wallet's own payment checks run before the review: no open payment, no call to the Safe or its owner, a balance that covers value and fee. A refusal never signs. After approval the page receives the transaction hash once the wallet has verified the receipt. If delivery fails after signing, the page receives error -32000 and the payment stays pending in the wallet, which refuses further site transactions (-32002) until the member checks, resends or cancels it there. Batches (`wallet_sendCalls`) are not supported. Connected pages can read through the local node with `eth_chainId`, `eth_blockNumber`, `eth_getBlockByNumber`, `eth_getBlockByHash`, `eth_call`, `eth_estimateGas`, `eth_getBalance`, `eth_getCode`, `eth_getTransactionByHash`, `eth_getTransactionReceipt`, `eth_getTransactionCount`, `eth_getLogs`, `eth_getStorageAt`, `eth_gasPrice`, `eth_maxPriorityFeePerGas`, `eth_feeHistory` and `net_version`. Site libraries read the latest block and fees for their own estimates; the wallet ignores those fees. Every other method is answered with 4200.

The [reservation log](src/lib/flat-tree.ts) uses Web Locks, strict IndexedDB transactions and a sealed commitment to the recorded uses. This detects a missing individual record while the descriptor remains current. A coherent rollback or a copied profile can still reuse a key. Never restore one-time keys. Issue a new tree after loss of history.

## Review a local payment request

With a funded direct Anvil wallet and no D6 tree, paste the following under **Import a local payment request**. Replace the placeholder with the Safe address above. The value is 100 wei. Confirm the recipient, chain, nonce, registration and Safe transaction hash before signing.

```json
{
  "method": "eth_sendTransaction",
  "params": [{"from": "<your Safe>", "to": "0x0000000000000000000000000000000000001234", "value": "0x64", "chainId": 31337}]
}
```

This uses the extension’s request parser with a narrower set of fields. Pasting JSON carries no verified site origin. Only a single ETH transfer with empty data and no refund is allowed. The wallet verifies the owner set, threshold and registration again at approval.

For a local Safe already converted to 2-of-2, supply top-level `cosigner` and `signature` fields alongside `method` and `params`. The second owner must be an EOA that has already signed the exact Safe EIP-712 transaction hash at the current nonce, with a 65-byte signature ending in 27 or 28. Import this request directly after unlocking. Open the wallet normally to resume a pending submission. The wallet combines the two signatures and simulates before execution. It cannot change the owners, cancel alone or collect approvals from a service. Run `npm run flat:browser` for the full fixture, including a signed change of threshold outside the request UI, an interrupted submission, a restart and replay rejection.

## Rotate and recover on two local chains

After the builds above, run `npm run flat:chains` in `app`. This starts disposable Anvil chains 31337 and 31338 with separate wallet and guardian URLs. Use fresh browser profiles and different passwords. Anvil pays gas directly. This exercise has its own test identity, separate from the single-chain D6 wallet.

1. Open the wallet URL, create the two Safes and save the public **Signing identity** address. Both chains use the same addresses. Each panel shows the verified block, manager, recovery authority, verifier status and outstanding changes.
2. Choose **Rotate and retire leanSphincsF**. Each chain admits original leanSphincs, replaces the manager with a consenting key, permanently retires the F profile and grants a new key transaction permission for this Safe only. The wallet drops the bootstrap seed from its record after confirming both retirements. **Simulate on both chains** signs a zero-value Safe call and checks it without consuming the nonce. You can stop here.
3. For optional recovery, open the guardian URL in another profile. Copy its public key into the wallet. Transfer the enrollment request to the guardian, check the member, manager and chains, sign, then paste the response back. Verify enrollment on both chains before discarding the original wallet. One guardian can choose a replacement it controls. It has no direct payment or message permission.
4. To exercise complete wallet loss, open the wallet URL in a third, empty browser profile. Choose **Find enrolled identity** using only the signing identity address. The wallet checks the public enrollment history and Safe ownership. **Prepare recovery** creates a fresh manager and device. Before the guardian signs, independently check the replacement public key and compare **era 1 → 2** for each requested chain on both screens. The new manager countersigns each reset. The reset removes every previous key, including the guardian. The replacement manager then grants its new device. The owner and Safe addresses stay fixed.
5. Keep the replacement profile throughout recovery. Reopen it after an interruption. **Check both chains** reads state. **Resume missing changes** continues incomplete steps and asks for approvals only where required. A disconnected chain retains its previous authority until its own update lands. An unknown status shows the last verified state, if available. A regression from recorded progress or unexpected authority history stops that chain.

The guardian derives the initial era from the bootstrap plan it reconstructs offline. It cannot verify current chain state. It reads `nextEra` as a decimal string, requires a common destination on both chains and includes it in the signed plan. The contract permits jumps of up to 2³² eras so chains can catch up. This exercise warns and blocks signing if the request skips an era. Regenerate any older release request that lacks `nextEra`.

The [Chromium exercise](scripts/flat-chains.mjs) runs with `npm run flat:chains:test`. It cuts access to one RPC during rotation and again during recovery, discards the original browser context, checks rejection of an era skip, reloads the replacement wallet and checks that the first chain receives no duplicate writes. The [integration test](test/flat-chains.test.ts) also loses a rotation response, checks stale and foreign proofs, removes the retired verifier’s code and rejects an old payment at the same Safe nonce.

**Limits.** This fixture recognizes one fixed sequence of grants and one reset. The two profiles are variants of the same signature family. It assumes honest local RPCs, complete logs and intact browser storage. Inclusion at the observed block gives no finality guarantee. There is no cross-chain synchronization protocol or global operation counter. The guardian records a single successor before signing. Losing that successor mid-reset can strand recovery, and a copied or rolled-back guardian vault can defeat that local restriction. This is a single recovery credential. Quorums, delay and veto are separate choices. No WOTS key is copied or restored.

## Run

Install Node 24, Foundry, Rust with the `wasm32-unknown-unknown` target, and `wasm-bindgen-cli` 0.2.130. Follow the [loopback setup](#flat-owner-on-local-anvil) to compile the Safe release contracts, owner and WebAssembly, then start the app with an explicit local RPC. Use a disposable Anvil. Its unlocked accounts pay for deployment and transaction fees.

The design catalog (`npm run play`) is separate. Its sample accounts and stand-in core cannot operate this wallet. Token charts, multi-owner join screens and recovery-word examples in the catalog use simulated accounts. They do not enable these operations in the flat wallet.

In the local extension, approving a site connects that tab to the Safe. Home shows the connected host and a **Disconnect** button. Another tab at the same origin needs its own approval. Disconnecting cancels any outstanding request from that tab. Run `npm run flat:wallet` to check the flow in Chromium.

For round 3 of the design, run `npm run play` and append `?state=site-bar-connected`, `?state=waiting-top`, `?state=token-usdc` or `?state=activity-networks` to the catalog URL. The catalog simulates account switching, pending signatures, token quotes and notifications. The packaged extension has no background queue polling, notification permission or favicon permission.

The amber # beside a Safe requires a verified quorum on that network. Verified hash-based or lattice signers must meet the threshold, and the remaining owners must fall short even if every unknown signer joins them. An unchecked module prevents the mark. The current checks recognize hash-based implementations only. In the catalog, compare `?state=join-quorum` with `?state=join-add`. Both require a hash-based signer, but only the first has enough verified signers to act alone.

## Test

After the builds above, run these checks in `app/`.

```sh
npm run typecheck
FLAT_OWNER_TESTS=1 npm test -- test/flat
npx --no-install playwright install chromium
node e2e/ci.ts public
```

The public browser checks start disposable chains, run the web app and installed Chromium side panel, and verify password changes, auto-lock, profile refusal, payment recovery, site messages, D6, two-chain recovery and release refusal. They require both Chromium and its headless shell. Missing prerequisites, expected failures, skips and flakes fail the gate.

### Browser regression checks on a trusted second host

Run `RELAYER_DIR="$PWD" REGRESSION_PREPARED=1 winterlock/app/scripts/regression.sh full` from the reviewed private relayer checkout. Its `winterlock/` must resolve to the public checkout you are testing. Install the private dependencies from the lockfile and complete the public contract and app builds above. Install full Chromium and Firefox with `npx --no-install playwright install chromium firefox` from `app/`. On an unprepared public checkout, omit `REGRESSION_PREPARED` to also build the contracts and WebAssembly and install the app dependencies.

Both `full` and `smoke` run all supported checks. They add installed Chromium and Firefox package refusal, feedback privacy and sponsored loopback setup and payment exercises, in a page and in the [installed side panel](extension/README.md#sponsored-side-panel-exercise), to the public suite. Trusted GitHub workflows use the read-only deploy key and a reviewed, exact revision supplied through `RELAYER_REPO_KEY` and `RELAYER_REVISION` secrets. Private fixture output stays out of public reports.

`scripts/regression.sh extension` tests the local wallet, feedback and packaged browsers without the private fixture. `scripts/regression.sh store` checks only the closed packages. Neither command authorizes publication. The release workflow can reproduce disabled packages and refuses submission.

These checks do not cover the retired account, queue, board, companion, WalletConnect or saved-state paths. Live tests do not run. The ordinary wallet remains limited to the supported actions above.

## Build

```sh
npm run build       # WebAssembly, type check and web package in dist/
npm run extension   # Chromium side panel in dist-extension/
```

The normal [extension package](extension/README.md) contains only an unavailable screen and supporting assets. Use `npm run flat:wallet` for a disposable installed wallet.

The [production release checklist](../docs/production.md) covers Ethereum (1), Arbitrum One (42161) and Base (8453). The [flat candidate](../contracts/flat-owner.json) is local only. Builds reject any request to enable mainnets, even when supplied with edited flags or an HTTPS relayer.

The testnet and mainnet ERC-7730 clear-signing registries come from the [same pinned upstream commit](https://github.com/ethereum/clear-signing-erc7730-registry/tree/39ec54235d61581ada2ce7db92a2b50703e729a4). Each build loads only the appropriate registry. Without a matching descriptor the app falls back to its other decoders or raw calldata. To refresh them together from a reviewed checkout, run these commands from `app/`.

```sh
node scripts/erc7730-extract.mjs "$REGISTRY_CHECKOUT" "$REGISTRY_COMMIT"
node scripts/erc7730-extract.mjs "$REGISTRY_CHECKOUT" "$REGISTRY_COMMIT" 1,42161,8453
npm test -- test/erc7730.test.ts
```
