# What can prevent a second WOTS signature?

**Recover the owner address. Retire the affected device group on each chain. Give the replacement fresh keys and fresh trees.** One tree per device, chain and Safe is enough only if one signer controls the entire history of each tree. Two browser profiles can each obey the local log perfectly and still choose the same leaf for different transactions.

The [coverage examples](Flat/Safe/CoverageTests.lean) show how a signer with an old log can miss a previous release even with an honest endpoint and an accurate Safe nonce. The first client records a use, signs and sends the signature for validation. The flow stops there. A copy sees the correct Safe nonce and empty queues. Its view is consistent with a tree that never signed. The signatures need not be used concurrently. A separate race exists if two clients check before either publishes.

## Evidence at the boundary

The following cases describe the model's visibility assumptions. An RPC that receives a signed transaction during simulation can see the signature even if it never appears in an execution or a proposal queue. In the [flat wallet](#flat-v1-device-boundary), a local hold and a submitted payment have different disclosure risks. Both require a durable reservation before signing.

| What the second signer has | Result for the same leaf |
|---|---|
| One complete log, even with bad RPC or queue data | A different digest cannot use it. Bad data may still prevent progress or mislead the user about a transaction. |
| Old log, honest relayer reporting a prior recorded use | The stale-log check stops the signer even if the RPC hides that use. A relayer cannot report a signature it never received. |
| Old log, accurate RPC, pending confirmation hidden by a relayer | An execution scan cannot see the pending confirmation. A matching record from the other queue would help. |
| Old log, two honest sources, validation only or overlapping checks | Both checks can pass for different digests at the same nonce. |
| Reported nonce above the requested nonce | The request fails. An accurate advancing nonce excludes spent leaves on that history. It says nothing about unseen signatures at current or future nonces. |

An empty queue is evidence about publication. It cannot certify that a backup is current. Local validation can reduce disclosure to the RPC. A lost queue write and concurrent checks remain possible.

## The proof and its limits

[Coverage](Flat/Safe/Coverage.lean) treats an event as a disclosure, even if nobody executes the transaction. For an accepted release, every earlier disclosure at that index must either be in the local log or appear in the verified evidence checked against it. Under that condition, `no_reuse` proves one digest per index for arbitrary finite histories. Conversely, `missed` says a conflict requires both missing local history and absence from **all** checked sources. Sources can report an earlier snapshot. The model assumes verified evidence stays reflected in the log through signing. It does not derive complete visibility from endpoint honesty.

[Examples](Flat/Safe/CoverageTests.lean) run the existing write, read and decide rules on symbolic digests. They exhibit allowed views for missed uses and the refusals when a use is visible. These are snapshots of a protocol, without a network scheduler or an assumption of RPC finality. The [Safe execution model](SAFE.md) covers the separate question of whether an already released signature can still count.

`rotation` applies [the device proof](../device/Device/OneTime.lean) to every signer lifetime, including retired ones. It requires a single append-only history per actual secret instance and disjoint physical leaves across instances and indices. A change of name, chain identifier or registration cannot prove that two secrets differ. `retry_preserves` permits a narrower operation on uncertain history, returning an authenticated prior output verbatim. It assumes the old history was safe. It cannot repair an earlier conflict.

## Recovery rule for Winterlock

1. Recover a still-authorized stateless management key or use the surviving recovery authority. Check the owner and live registrations separately on every network. A phrase alone cannot restore authority after rotation or reconstruct a signing budget.
2. On loss, rollback, migration or suspected copying of the signer, stop allocating from the old instance. Retire the affected group on every chain, confirm each new device registration and enrol fresh trees for each Safe. A lagging chain can still accept the old registration. Replacing a tree alone leaves any enrolment authority held by the old device intact.
3. Keep the WOTS material and one authoritative usage log together. Persist and read back a use before releasing any signature, including responses to a browser. Do not copy the signer into a browser backup. A restored browser can request a signature from the same intact, sole signer. If that signer's history is doubtful, retire it. The simplest product policy disables all old-instance retries on restore.
4. Keep queue and chain checks as additional warnings. For a profile whose active memory or storage can be copied, use a stateless signing scheme where supported or a separate signer that protects its state. The browser-only WOTS path has no demonstrated protection against whole-profile rollback. See the device assumptions below.

Removing only a device's issuing credential leaves sibling roots active. Retire the entire group epoch to revoke those registrations. A tree is scoped to one Safe and chain. Revocation must reach each chain independently.

The local flat wallet exercises this rule on one chain at a time. [ERC-8499 on stateful keys](https://eips.ethereum.org/EIPS/eip-8499#stateful-keys) requires new instances after restoration from the root. Reconstituting an instance requires the latest state. An uncertain backup allows only a byte-identical repeat for an already recorded digest and index. The ERC also rules out holding the instance on a signer copyable while running. See [restoration and signature limits](https://eips.ethereum.org/EIPS/eip-8499#restoring).

## One remaining derivation check

The [D6 profile](../../contracts/src/flat/Profiles.sol) accepts a commitment to the root and a device-supplied public seed. The [flat signer](../../core/src/flat_owner.rs) binds both seeds to a fresh secret salt and the placement, including the chain, owner, reset plan, issuing registration, row, Safe and nonce range. The secret derivation also uses the device root. See the [derivation tests](../../core/tests/flat_owner.rs).

The issuer's registration is available before tree construction. The tree's own stamp depends on the new root and cannot serve as that input. Repeating every input repeats the instance. Use fresh secret randomness for every candidate, even an abandoned or replaced one. The [containment proof](CONTAINMENT.md) assumes independence across registrations. A new stamp alone cannot restore security after a copied secret or rolled-back history.

The [WASM bridge](../../core-wasm/src/flat_owner.rs) checks the selected leaf and typed approval against the caller's records. The [Anvil exercise](d6.mjs) records the reservation before signing and refuses a third distinct payment for one nonce. A restored or concurrent writer can present a different history. No contract or WASM check detects all such copies. Keep a single continuous log, abandon the tree if continuity is uncertain and enroll a fresh instance after recovery.

## Flat v1 device boundary

The local [wallet](../../app/README.md#flat-owner-on-local-anvil) places a reusable device and a D6 tree in separate rows of group 1. The manager in group 0 authorizes both. New keys use the same ERC-8499 EVM sub-root as the rest of the wallet. The encrypted device and tree records pin the derivation ID. A mismatch stops signing before reservation. The device has no authority to issue trees. Before a reservation the wallet checks the chain, member and manager registration, reusable device, Safe owner and threshold, exact nonce, active profile, tree stamp, material, scope and range. It repeats these checks under the tree lock. The RPC supplies a view of chain state. It cannot certify log continuity.

At each nonce the wallet allows one payment digest and reserves the second leaf for a zero-value Safe self-call with empty data. A retry of the same approval uses the same leaf. A cancellation takes effect on execution. The wallet encrypts a held signature without showing it to the RPC. Sending it simulates the signed transaction, which already discloses the approval. A lost submission response and an unsent local hold require different handling. An unresolved relayed submission currently blocks replacement in the test wallet.

The manager signs a retirement and a grant for the next epoch's empty group. The browser and sponsor batch both calls. Because someone can submit the retirement separately, the browser saves the new device and expected stamp before signing. It can resume at that exact empty epoch. Loss of the tree or device secret still permits retirement if the manager and public registration details survive. Whole-profile loss requires a separate surviving authority, outside this fixture.

| Platform | Flat D6 support and assumptions |
|---|---|
| Development browser on local Anvil | One continuous profile and origin, Web Locks, strict IndexedDB commits, readback before signing. The [reservation log](../../app/src/lib/flat-tree.ts) binds its digest to a sealed descriptor in the same transaction. Loss of a use with a current descriptor stops signing. A coherent rollback, forked profile or live copy can defeat this. |
| Extension and release browser | Disabled. Validate restarts, storage partitioning and a single writer shared across background and panel lifetimes before enabling. |
| [Android phone](../../android/README.md) | Standard APKs disable D6. The [Flat Lab debug build](../../android/lab/README.md) supports a disposable local Safe. Host tests use substitute sealing keys. Storage and Keystore behavior still needs verification on physical devices. |
| [Physical and virtual board](../../hardware/board-signer/README.md) | Flat D6 disabled. The host tests exercise the flash log with a candidate storage layout. The firmware signs with a reusable key only and is not released. A copied virtual flash image cannot establish unique custody. |

The [Chromium test](../../app/scripts/flat-browser.mjs) checks two real tabs and the deployed Safe. [Reservation tests](../../app/test/flat-tree.test.ts) inject interruptions and damaged records. [Wallet tests](../../app/test/flat-d6.test.ts) cover stale approvals, device loss and enrollment after retirement. These tests provide no guarantee against whole-profile rollback or physical storage failure.

### Offline signer tests

The [shared fixture](../../core/tests/common/offline_d6.rs) uses public test secrets, independent device trees and a fixed Safe at nonce 7 on chain 31337. It derives the typed approval using the core, reserves a leaf, then requires the exact digest on a separate readback before signing. It verifies the returned D6 proof against the tree root. The fixture accepts two competing payments and a cancellation. Once one payment wins, only that payment and the cancellation can be retried. No device API or network is involved.

* The [phone tests](../../android/signer/src/test/java/eth/winterlock/admin/FlatD6StoreTest.kt) run the companion's encrypted file transaction on a host filesystem. A second JVM competes for the same lock. Separate cases interrupt directory sync after rename, halt a JVM after commit and before signing, roll back ciphertext after alias retirement, delete the file, and present an old request to a replacement. Disposable files stand in for Android Keystore keys. The [helper](../../android/testtool/examples/flat_d6.rs) runs only in host tests.
* The [board tests](../../hardware/board-signer/logic/tests/flat_d6.rs) run the firmware log on simulated flash under a host mutex. A second test sector records a write-once hash of each journal prefix. A missing tail, torn record or mismatched hash stops signing. The tests interrupt each of three writes at 16 patterns for both payment and cancellation, inject corruption and failed writes, race two requests and check replacement. This layout uses two disposable sectors for simulated storage.

Run the following from the repository root with the [Android build prerequisites](../../android/README.md) installed.

```sh
cargo test --locked -p winterlock-board --test flat_d6
(cd android && ./gradlew --dependency-verification strict -PcompanionPhone=true :signer:testDebugUnitTest --tests '*FlatD6StoreTest*')
```

**What remains before enabling either device.** Wire the actual review, registration checks and response transport through the same exclusive transaction. Repeat interruption and contention tests on real devices, including power loss across flash writes or file sync and Keystore retirement, restart, backup exclusion and firmware or app replacement. Verify that no response bytes escape before durable readback. The fixture supplies the expected registration and nonce. A disconnected signer cannot infer that its registration was retired. Rolling both sectors back together, or restoring both the encrypted file and its keys, can defeat these checks. If custody or continuity is uncertain, retire the affected registrations on every chain and enroll fresh keys and trees. Never restore a one-time key.
