# What can prevent a second WOTS signature?

**Recover the owner address. Retire the affected device slot on each chain. Give the replacement fresh keys and fresh trees.** One tree per device, chain and Safe is enough only if one signer controls the entire history of each tree. Two browser profiles can each obey the local log perfectly and still choose the same leaf for different transactions.

The falsifying example needs neither a dishonest endpoint nor a wrong nonce. An earlier browser snapshot has an empty log. The original records a use, signs, and sends the signature to the RPC for validation. The flow stops there. The snapshot sees the correct Safe nonce and empty queues. Nothing it can read distinguishes this situation from a tree that never signed. The signatures need not be used concurrently. A separate race exists if two clients check before either publishes.

## Evidence at the boundary

[adminPrepare and adminSign](../../app/src/lib/admin-flows.ts) perform the stale-log check, get a signature from the browser or phone, and submit the signature to the RPC for the owner's ERC-1271 check. Only then can the proposal or confirmation reach the relayer and subsequently Safe's service. Direct submission also uses the validation step. The phone has already released its response to the browser at this point.

A browser regression to reproduce this boundary should stop the validation RPC after it receives a valid signature. Check that the signing profile has recorded the use, neither queue has changed and an earlier copy still passes the stale-log check. The copy need never sign. The [existing browser tests](../../app/test/admin-flows.test.ts) exercise stale-log detection when a queue actually contains the missing signature.

| What the second signer has | Result for the same leaf |
|---|---|
| One complete log, even with bad RPC or queue data | A different digest cannot use it. Bad data may still prevent progress or mislead the user about a transaction. |
| Old log, honest relayer reporting a prior recorded use | The stale-log check stops the signer even if the RPC hides that use. A relayer cannot report a signature it never received. |
| Old log, accurate RPC, pending confirmation hidden by a relayer | An execution scan cannot see the pending confirmation. A matching record from the other queue would help. |
| Old log, two honest sources, validation only or overlapping checks | Both checks can pass for different digests at the same nonce. |
| Reported nonce above the requested nonce | The request fails. An accurate advancing nonce excludes spent leaves on that history. It says nothing about unseen signatures at current or future nonces. |

An empty queue is evidence about publication. It cannot certify that a backup is current. Keeping validation local could reduce disclosure to the RPC, but a lost queue write and concurrent checks would remain. Preserve the owner check until an equivalent replacement has been evaluated.

## The proof and its limits

[Coverage](Flat/Safe/Coverage.lean) treats an event as a disclosure, even if nobody executes the transaction. For an accepted release, every earlier disclosure at that index must either be in the local log or appear in the verified evidence checked against it. Under that condition, `no_reuse` proves one digest per index for arbitrary finite histories. Conversely, `missed` says a conflict requires both missing local history and absence from **all** checked sources. Sources can report an earlier snapshot. The model assumes verified evidence stays reflected in the log through signing. It does not derive complete visibility from endpoint honesty.

[Examples](Flat/Safe/CoverageTests.lean) run the existing write, read and decide rules on symbolic digests. They exhibit allowed views for missed uses and the refusals when a use is visible. These are snapshots of a protocol, without a network scheduler or an assumption of RPC finality. The [Safe execution model](SAFE.md) covers the separate question of whether an already released signature can still count.

`rotation` applies [the device proof](../device/Device/OneTime.lean) to every signer lifetime, including retired ones. It requires a single append-only history per actual secret instance and disjoint physical leaves across instances and indices. A change of name, chain identifier or registration cannot prove that two secrets differ. `retry_preserves` permits a narrower operation on uncertain history, returning an authenticated prior output verbatim. It assumes the old history was safe. It cannot repair an earlier conflict.

## Recovery rule for Winterlock

1. Recover a still-authorized stateless management key or use the surviving recovery authority. Check the owner and slot state separately on every network. A phrase alone cannot restore authority after rotation or reconstruct a signing budget.
2. On loss, rollback, migration or suspected copying of the signer, stop allocating from the old instance. Replace the affected slot with a fresh device key, confirm its new setting on each chain and enrol fresh trees for each Safe. A lagging chain can still accept the old registration. Replacing a tree alone leaves the old device's enrolment authority intact.
3. Keep the WOTS material and one authoritative usage log together. Persist and read back a use before releasing any signature, including responses to a browser. Do not copy the signer into a browser backup. A restored browser can request a signature from the same intact, sole signer. If that signer's history is doubtful, retire it. The simplest product policy disables all old-instance retries on restore.
4. Keep queue and chain checks as additional warnings. For a profile whose active memory or storage can be copied, use a stateless signing scheme where supported or a separate signer that protects its state. The browser-only WOTS path has no demonstrated protection against whole-profile rollback. The [phone](../../app/src/lib/companion.ts) separates the signer from the browser. Android [excludes backups](../../android/signer/src/main/AndroidManifest.xml) and uses [no-backup storage](../../android/signer/src/main/java/eth/winterlock/admin/MainActivity.kt). Those settings alone do not prove that the phone cannot be cloned or rolled back.

The current owner ties its trees to the slot setting. In the [flat alternative](DESIGN.md), retire the device's whole group epoch, including every issued root. Removing only its enrolment credential leaves independent roots active. Both designs need the same signing discipline before revocation reaches the chain.

These are design recommendations. No new recovery path or enforcement was introduced. [ERC-8499 on stateful keys](https://eips.ethereum.org/EIPS/eip-8499#stateful-keys) requires new instances after restoration from the root. Reconstituting an instance requires the latest state. An uncertain backup allows only a byte-identical repeat for an already recorded digest and index. The ERC also rules out holding the instance on a signer copyable while running. See [restoration and signature limits](https://eips.ethereum.org/EIPS/eip-8499#restoring).

## One remaining derivation check

The [tree builder](../../core-wasm/src/lib.rs) uses a [secret derivation](../../core/src/derive.rs) with the device root, height, context and fresh salt. Reproducing the root with all inputs copied and comparing it after changing the salt, device or slot setting would test the derivation on samples. The [existing log tests](../../app/test/keylog.test.ts) check signing and durable use records. They cannot establish cryptographic independence.

The [public seed](../../core/src/admin_owner.rs) takes the first 16 bytes of the context digest over chain, owner, Safe, slot, setting and start. It does not include the salt. Two candidates with different salts at the same place have the same public seed. Successful enrolments advancing the start on one chain history do not establish uniqueness across discarded candidates, competing copies or forks. Before claiming ERC-8499 compatibility, establish whether a context can ever be reused across instances. If so, review a versioned instance-dependent public seed or equivalent domain separation with the verifier. Do not publish a secret salt or silently change existing derivations.

The [candidate D6Profile](../../contracts/src/flat/Profiles.sol) accepts a key commitment covering both the root and a device-supplied public seed. This allows instance-dependent seeds. The legacy derivation remains unchanged. For flat v1, [tree_seeds](../../core/src/flat_owner.rs) binds both seeds to a fresh secret salt and the placement, including the issuing registration, row, Safe and nonce range. The secret derivation also uses the device root. See the [derivation tests](../../core/tests/flat_owner.rs). Repeating every input repeats the instance.

The [WASM bridge](../../core-wasm/src/flat_owner.rs) checks the selected leaf and typed approval against the caller's records. The [Anvil exercise](d6.mjs) records the reservation before signing and refuses a third distinct payment for one nonce. A restored or concurrent writer can present a different history. No contract or WASM check detects all such copies. Keep a single continuous log, abandon the tree if continuity is uncertain and enroll a fresh instance after recovery. The payment form uses a reusable key. A separate [Chromium exercise](../../app/test/flat-d6.browser.ts) creates a fresh D6 tree in the encrypted test profile and uses [the browser log](../../app/src/lib/flat-tree.ts) with a deployed Safe. The log checks the sealed descriptor and writes each use and its new history commitment in one strict transaction. [Failure tests](../../app/test/flat-tree.test.ts) cover reopening, concurrent requests, interrupted signing and partial loss of records. A successful local test cannot establish device durability across all power failures or exclude copies of the entire database.
