# Can Safe prevent WOTS key reuse?

**Safe alone cannot prevent two signatures from leaving two copies of a device.** A proposal can reach a co-signer, a service or a network observer before anything reaches the Safe. The cryptographic rule is one distinct digest per one-time key, including signatures on abandoned proposals. See [RFC 8391 §1](https://www.rfc-editor.org/rfc/rfc8391.html#section-1).

## What happens at nonce 10

Suppose a laptop and its restored backup both see the same Safe at nonce 10. The enrolled tree starts there. Each copy runs the existing device algorithm on its own empty log.

| Step | Laptop | Restored copy | Safe nonce |
|---|---|---|---|
| Propose payment A | Signs A with leaf 0 | Has no record of A | 10 |
| Propose replacement B | Has no record of B | Signs B with leaf 0 | 10 |
| Submit B | A's signature still exists | B commits | 11 |
| Submit A | Execution rejected | | 11 |

Reuse already happened on the second line. A second owner refusing to co-sign, a guard rejecting execution or the relayer losing the request cannot undo it. [ERC-1271](https://eips.ethereum.org/EIPS/eip-1271) requires a read-only signature check. Even a stateful check at submission would arrive too late.

[The examples](Flat/Safe/Examples.lean) use the existing device decisions and the independent-group verifier. They also show a limit for any offline algorithm that always chooses one of two leaves from the same snapshot. Among three individually executable proposals at the same nonce, some pair must use the same leaf. Random selection cannot give an absolute guarantee across independent copies either. Refusal or fresh independent state changes the premise.

## Reserve before signing

Use one authoritative log for all copies of the same tree. A signer must never have a second path that can sign without consulting the log or a previously authenticated receipt.

1. Compute the exact Safe transaction digest locally, including the chain, account, nonce and every transaction field. Obtain user authorization.
2. Ask the log to reserve one of the nonce's two leaves for that digest. Authenticate the requester to prevent other parties exhausting the leaves. The log needs no WOTS secret.
3. In a single serialized operation, return the existing reservation for a retry, allocate an unused leaf, or refuse a third distinct digest. Make the assignment durable before returning a receipt.
4. Verify an authenticated receipt binding the tree identity, exact leaf index, nonce and digest before invoking WOTS. Preserve the existing local log and check the returned choice against it. A restored client must reconcile missing entries from authenticated records. On conflict, stop.
5. Keep the reservation through dropped replies, cancellation, rejection, expiry, full transaction revert and chain reorganization. Never assign that leaf to a different digest. When both leaves are occupied, an authorized retry can reuse the same digest. Further changes require another authorized signing route or a fresh tree with independent secrets where enrolment permits it.

A reservation can consume a leaf even if nobody ever signs. The benefit is that a lost response and a successful signature are equally safe to retry. Existing trees with uncertain prior use cannot be safely initialized with an empty log. Start with fresh secrets.

[The proof](Flat/Safe/Reserve.lean) reuses the device's [one-time key machine](../device/Device/OneTime.lean) as a serialized allocator. Its output represents receipts. The separate signing step allows any copy to present any previously issued matching receipt. The proof covers all finite interleavings of those steps with log restarts, damaged writes under the device rules, Safe attempts and Safe nonce rewinds. Even an unsubmitted signature counts. The log is independent of Safe state.

### Where trust lives

- **One log per underlying secret tree.** Tree identity is implicit in this proof. A deployment needs a stable identifier fixed when the tree is made and shared by every backup. Changing a device ID, chain, owner registration or log provider must never open a fresh log for the same secrets. Use separate secrets on different chains.
- **No conflicting receipts.** A single trusted service can serialize requests if its state survives failures and restores without forking. Moving this step into the relayer would give it a new trust and availability role. A signed receipt alone cannot stop a service from signing two conflicting receipts. An on-chain variant would need an authenticated, finalized reservation before signing and a shared finality assumption. The model below explores such a registry.
- **Signers obey the gate.** Someone who copies the raw WOTS secret can bypass a software check. For that threat, keep the secret inside a signer with durable rollback protection, exclude it from backups and enrol a fresh tree after loss. A hardware implementation would need its own evidence. If the signer cannot enforce these conditions, use a reusable signature scheme for those transactions where supported.

## Can we avoid an extra transaction per signature?

**Yes for known payments. An unplanned payment still needs a prior commitment in this design.** If the first place that records the digest is the transaction that uses its WOTS signature, a restored copy could already have signed something else.

For example, consider payments A and B at consecutive Safe nonces. Suppose an external registry authenticates an initial plan at tree enrolment. The initial plan binds leaf 0 to the hash of A. The signer checks the reservation before invoking WOTS. Each signature still needs the user's approval.

| Strategy | Where leaf 2 is bound to B | Earliest time B can be signed |
|---|---|---|
| Reserve both up front | Together with A in the tree enrolment transaction | Once enrolment is final, even before signing A |
| Reserve B while paying A | A uses Safe's MultiSendCallOnly to pay and call the registry | Once A succeeds and the reservation is final |
| Change B later | A separate device-authorized write to the unused leaf 3 | Once that new write is final |

**Prefer the up-front plan for known payments.** Both payments use ordinary Safe transactions. A later change to a payment needs another leaf. Every field affecting the Safe digest matters, including refund settings. Reserving or replacing a payment never cancels a signature already released.

The second approach has a subtle constraint. Because the call containing B's hash is part of A's signed data, B must be fixed before reserving A. If B also reserves C, this applies recursively. A lost or reverted A leaves no reservation for B. Even when Safe consumes A's nonce, its inner batch may have failed. A signer must check the actual storage entry.

### Evidence and limits

[Chain](Flat/Safe/Chain.lean) separates the finalized checkpoint from the provisional state. The trace allows competing writes, arbitrary client restores, Safe attempts, discarded branches and new finalized checkpoints. A valid earlier positive proof stays valid. For every signature that leaves a compliant signer, the finalized ledger contains the exact digest at its leaf. Consequently a single leaf never signs two different digests. The theorem covers one pinned registry and one actual tree secret. It assumes the digest and batch decoder are correct for the intended chain. The proof of a fixed plan requires digest binding for the two transactions compared.

[ChainTests](Flat/Safe/ChainTests.lean) shows why the finality assumption is essential. Two branches can each assign a different digest to the same unused leaf. A signer using provisional reads would be willing to sign both. A deployment needs a trusted finalized state root for the right chain and evidence of the matching registry code and storage, for example [an EIP-1186 proof](https://eips.ethereum.org/EIPS/eip-1186) verified against that root. An RPC response alone gives no such assurance. [Ethereum finality](https://ethereum.org/en/developers/docs/consensus-mechanisms/pos/) is an external assumption. Each network needs its own finality rule.

This is a model of a separate reservation service. It assumes every backup pins the same registry for the same tree. A second registry for the same secret would defeat that guarantee. An authorized writer can waste leaves, and the registry cannot force someone with the raw secret to consult it. The model abstracts deployment, writer authentication, enrollment and gas costs. The flat wallet uses a [local reservation log](SIGNING.md#flat-v1-device-boundary).

## What was checked

[Safe model](Flat/Safe/Model.lean) covers a single Safe's ordinary transaction path. It checks account binding, a positive threshold, membership, ordered distinct owners, the signature prefix and the nonce. The owner adapter binds transaction purpose, nonce and digest before asking the flat verifier. A committed outer call advances the nonce even when an allowed inner call fails. A full revert preserves the nonce. The once-per-nonce theorem assumes a forward history without nonce wrap or arbitrary storage changes.

[Leaf containment](CONTAINMENT.md) uses the integrated flat owner's approval rule in that Safe model. It compares a fixed transaction with and without arbitrary verifier success for one leaf. The [Safe tests](../../contracts/test/flat/FlatSafe.t.sol) exercise ordinary payments, retries and rejection after nonce advancement on Safe 1.4.1 and 1.5.0. The [threshold tests](../../contracts/test/flat/FlatThreshold.t.sol) exercise two counted owners. The copied-client, conflicting-release and finality scenarios use symbolic inputs in Lean.

The Lean model abstracts digest construction, verification, calldata decoding, guard and refund behavior. It excludes modules, nested execution and arbitrary storage writes. It is not a bytecode proof of Safe. The reservation experiment does not change deployed contracts, the browser or the relayer.

Run from the repository root.

~~~sh
(cd formal/flat-owner && python3 check.py)
(cd contracts && forge test --isolate --match-path 'test/flat/*.t.sol' -vv)
~~~
