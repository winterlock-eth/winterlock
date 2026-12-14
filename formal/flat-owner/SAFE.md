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

[The examples](Flat/Safe/Examples.lean) use the existing device decisions and the experimental flat owner verifier. They also show a limit for any offline algorithm that always chooses one of two leaves from the same snapshot. Among three individually executable proposals at the same nonce, some pair must use the same leaf. Random selection cannot give an absolute guarantee across independent copies either. Refusal or fresh independent state changes the premise.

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
- **No conflicting receipts.** A single trusted service can serialize requests if its state survives failures and restores without forking. Moving this step into the relayer would give it a new trust and availability role. A signed receipt alone cannot stop a service from signing two conflicting receipts. An on-chain variant would need an authenticated, finalized reservation before signing and a shared finality assumption. The experiment below tests a local registry fixture.
- **Signers obey the gate.** Someone who copies the raw WOTS secret can bypass a software check. For that threat, keep the secret inside a signer with durable rollback protection, exclude it from backups and enrol a fresh tree after loss. A hardware implementation would need its own evidence. If the signer cannot enforce these conditions, use a reusable signature scheme for those transactions where supported.

## Can we avoid an extra transaction per signature?

**Yes for known payments. An unplanned payment still needs a prior commitment in this design.** If the first place that records the digest is the transaction that uses its WOTS signature, a restored copy could already have signed something else.

For example, consider payments A and B at consecutive Safe nonces. In both tests the device authorized the initial plan with a separate reusable signature and the existing owner checked its ordinary tree enrolment signature. The initial plan binds leaf 0 to the hash of A. The signer checks the reservation before invoking WOTS. Each signature still needs the user's approval.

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

[The registry fixture](../../contracts/test/utils/LeafReservations.sol) pins one Safe, owner, reusable device key, chain and tree. The [Forge tests](../../contracts/test/integration/SafeAdminOwner.t.sol) use synchronous reads in place of authenticated finalized proofs. The Safe can also make reservations through its own authorized calls. A malicious authorized writer can waste leaves. The registry cannot force someone with the raw secret to consult it. All backups must pin the same registry for this tree permanently. A new registry for old secrets would defeat the design. Registry deployment, rotation of the reusable device authority, handling a separately submitted enrolment, and a production client remain open engineering work.

### Costs in the local fixture

Forge with isolated calls, Prague pricing, a 1-of-1 Safe and a height-four tree. These figures exclude deploying the per-tree test registry, initial device setup, off-chain signing and proof retrieval. They are measurements of the indicated calls, not estimates of total deployment cost.

| Call | Safe 1.4.1 gas | Safe 1.5.0 gas | Calldata bytes |
|---|---:|---:|---:|
| Ordinary tree enrolment | 230,430 | 230,418 | 4,900 |
| Enrol and reserve A, with B embedded in A | 431,872 | 431,884 | 9,572 |
| Enrol and reserve both ordinary payments | 454,926 | 454,974 | 9,604 |
| First payment with reservation for B | 199,088 | 197,864 | 2,500 |
| First ordinary payment | 166,530 | 165,297 | 2,180 |
| Second ordinary payment | 149,406 | 148,245 | 2,180 |
| Separate replacement reservation | 221,631 | 221,679 | 4,804 |

At the same first nonce, adding the reservation to A cost about 32,500 gas. Adding B to the initial plan cost about 23,000 gas. The second reusable signature makes the initial reservation expensive. A single enrolment signature covering the plan could reduce that cost, but would require changing the owner protocol. For spontaneous payments, compare direct reusable signing before adding a standalone reservation to each payment.

## What was checked

[Safe model](Flat/Safe/Model.lean) covers a single Safe's ordinary transaction path. It checks account binding, a positive threshold, membership, ordered distinct owners, the signature prefix and the nonce. The owner adapter binds transaction purpose, nonce and digest before asking the flat verifier. A committed outer call advances the nonce even when an allowed inner call fails. A full revert preserves the nonce. The once-per-nonce theorem assumes a forward history without nonce wrap or arbitrary storage changes.

[Integration tests](../../contracts/test/integration/SafeAdminOwner.t.sol) use the existing AdminOwner and real verifiers on [Safe 1.4.1](https://github.com/safe-global/safe-smart-account/blob/v1.4.1/contracts/Safe.sol) and [1.5.0](https://github.com/safe-global/safe-smart-account/blob/v1.5.0/contracts/Safe.sol). They use different leaves for competing proposals. Deliberate reuse is confined to the symbolic model. The tests distinguish two successful read-only checks from one committed execution, and a reverted transaction from a committed inner failure.

The Lean model abstracts digest construction, verification, calldata decoding, guard and refund behavior. It excludes modules, nested execution and arbitrary storage writes. It is not a bytecode proof of Safe. The reservation experiment does not change deployed contracts, the browser or the relayer.

Run from the repository root.

~~~sh
(cd formal/flat-owner && python3 check.py)
(cd contracts && forge test --isolate --match-path test/integration/SafeAdminOwner.t.sol -vv)
~~~
