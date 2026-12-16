# Credential history and block cutoffs

A treasury can allow an old verifier for grants completed before a deadline while requiring a different verifier for today's payment. Each counted credential has its own path. A later grant by an approved replacement key can still pass. This says nothing about unrelated keys in the wallet or when anyone signed.

## Current local candidate

The owner keeps a predictable registration stamp and a separate dated history root. Wallets can prepare a bootstrap, sign an edit and reconcile a lost receipt using the original stamp formula. The contract supplies the block timestamp when installation actually executes. The extra storage cost is one 32-byte mapping value per installed row. See the [wire format](SOLIDITY.md#wire-format-v1) and [measured call costs](guard/README.md).

1. Read `rowAt(row)` and `historyRoot(row)` at the same block from the pinned owner or member. A zero stamp means the row cannot authorize a payment. A raw root may remain after group retirement or an era change.
2. Follow the indexed prior stamp in each `Installed` event to bootstrap. Retain all four data words for every step. Concatenate the 128-byte payloads oldest first. A self-rotation uses the old row as its issuer. A reset follows the releasing credential, even when the successor uses the same row number.
3. Start with zero stamp and zero root. For each payload, reconstruct the next stamp from the prior stamp, context, authority and acceptance. Hash the domain tag `Winterlock.history.v3`, prior root, new stamp and installation time using [Registration.date](../../contracts/src/flat/Registration.sol). Both hashes must be nonzero. Strict checking compares the final root with live storage.
4. The Safe must allow each applicable historical role/profile fact. `setCutoff(fact, limit)` additionally requires `installedAt < limit` when the limit is nonzero. It cannot grant permission. Bootstrap, grant, possession, release and acceptance are checked on their corresponding installation. The current transaction profile is checked separately. A zero link cap uses empty evidence and skips the root query.

For example, a grant by a legacy key installed at time 1,799,999,999 can pass a cutoff of 1,800,000,000. The same grant installed at 1,800,000,000 fails even if the request was signed earlier. A later WOTS grant authorized by the new key is checked under its own grant fact.

## Reorgs and chain clocks

A cutoff uses the executing chain’s EVM `TIMESTAMP`, in Unix seconds, so the same cutoff means the same date on every chain. Until 15 December 2026 the candidate used `NUMBER`, whose unit differs between chains: on [Arbitrum](https://docs.arbitrum.io/build-decentralized-apps/troubleshooting-building), Solidity’s `block.number` tracks an approximate L1 height. On rollups the sequencer chooses the timestamp within bounds the rollup defines, so a cutoff is accurate to those bounds, not to the second. Ethereum's time is fixed by the slot, and Base (OP Stack) advances in fixed 2-second steps. [Arbitrum](https://docs.arbitrum.io/build-decentralized-apps/arbitrum-vs-ethereum/block-numbers-and-time) only requires a block's time to be no earlier than the previous block's and within 24 hours before and one hour after the sequencer's clock. A transaction forced in through the delayed inbox gets the time it entered that inbox. So on Arbitrum a grant made after a cutoff can carry an earlier time and pass. A wallet that writes `setCutoff` on Arbitrum must set the limit 24 hours before the intended date. The order of a history does not depend on block times: it comes from the hash chain, so blocks that share a time change nothing.

Each link commits to its exact profile ID, so one link names one adapter and at most one verifier, with no fallback form. If checkpoints are ever added to get past the guard's link limit, the Safe must set them in advance by its own vote and never accept one supplied with a transaction. A cutoff on one chain makes no statement about delivery on another.

After a reorg, refresh both the live row and its evidence. Replaying a signed request in another block produces the same stamp but changes the dated root when the time differs. A stale opening then fails. Replaying the same path at the same times is indistinguishable. These commitments contain neither block hashes nor a finality proof.

Old three-word openings have no authenticated time. Strict mode cannot accept them. Start the new local fixture from a fresh bootstrap. Do not copy a previous guard, member address, or undated log index into this candidate.

## Verification scope

The edit, reset and creation results below cover runtime `05870c16`, which dates history by block timestamp. The guard results were proved for the previous runtime, which dated history by block number. They are not checked for this runtime.

The abstract model covers the timestamp version in [Dated](Flat/External/Dated.lean). Each emitted link carries its block time. The dated root binds the path with its times (`binding`, `retimed`), and the root at a live approval's row opens to an actual dated path (`checked`). It does not assume times increase. Ordering results take the explicit hypothesis that one chain's block times never decrease, which Ethereum, Base and Arbitrum guarantee (`newest_first`, `chain_sorted`). How far a time may lie from real time is outside the model.

The [edit](implementation/edit/README.md), [reset](implementation/reset/README.md) and [constructor](implementation/creation/README.md) results cover individual updates. The [guard](guard/README.md) checks the live root, link encoding and cutoffs for the counted approvals. The [bundle proof](implementation/guard/BUNDLE.md#dated-history) states the remaining assumptions about Safe execution, storage continuity, local hash binding and agreement of the dated path with the canonical journal. [Guard.replay_chain](implementation/guard/GuardReplay.lean) reuses the stamp journal proof twice. The first pass computes predictable stamps. The second follows each issuer and binds the child stamp and height. Lean derives the dated opening for any chain in that journal. Connecting a particular on-chain snapshot and the supplied heights to the canonical journal still requires evidence. Keeping logs available and selecting a finalized snapshot are operational responsibilities.

## Earlier experiments

The following design comparisons and measurements predate the separate dated root. They explore what can be recovered with receipt proofs or with only a predictable stamp. Their sizes and costs apply to those experiments.

## Why some evidence must survive

The [two-manager experiment](Flat/External/Examples.lean) starts twice with manager A and adds manager B in the same way. On one run A grants the laptop. On the other B grants exactly the same laptop with identical rights. Neither manager changes its own row by making the grant.

| What the treasury sees | A grants | B grants |
|---|---|---|
| Entire final owner state, including existing group commitments | Identical | Identical |
| Current laptop and ordinary signature | Valid | Valid |
| Actual history under a rule forbidding grants by B | Accept | Reject |

No function of the remaining owner state can tell these histories apart. An unauthenticated list lets someone present A's history in B's run. A signed proposal alone does not establish which grant took effect. The historical fact that matters is **which transition committed on this chain**.

## The smallest event in the experiment

A registration reference names the chain, owner, reset generation, group, row, group epoch and write number **at installation**. The first two come from the chain and log emitter. The rest can come from the registration stamp already needed for replay protection. The owner returns this reference with a verified approval. It stays fixed when a sibling row changes. It need only be unique within one canonical history of one owner incarnation.

| Successful change | Link from the new registration to | Facts recorded |
|---|---|---|
| Bootstrap | No parent | Initial scheme |
| Grant a reusable key or rotate in place | Issuer's exact previous registration | Grant scheme and possession scheme |
| Issue a WOTS tree | Issuing device's registration | Grant scheme |
| Atomic reset | Releasing manager or recovery credential's registration in the **old** era | Release and acceptance schemes |
| Remove row, retire group or configure verifier | No new registration | No link required for this question |

Read the issuer before replacing it. Emit the link from the committed owner transition, including initialization. A revert leaves no committed event. A reset preserves historical accountability. The live owner remains authoritative about revocation. An old receipt alone can never revive a registration.

For a manager → laptop → tree approval, the account verifies the tree installation, the laptop grant and the manager's bootstrap. Other owners, branches, admissions and unrelated sibling edits do not enter this proof. No proof that the supplied log contains the latest event is needed. The current signature check identifies the exact starting reference.

## How a strict account gets the facts

1. Obtain the verified report from the known owner for the exact approval the account is counting. Use its live registration reference as the starting point.
2. A wallet or indexer provides the relevant links. Validate each inclusion against that chain's canonical history, the owner address, event type and exact contents. Each link must name the requested child. Its parent determines the next request. Only the authenticated bootstrap can end the chain.
3. Apply the account's rule to the signing scheme and the reconstructed facts. Reject missing, foreign, reordered, extra or over-limit evidence. Bound encoded lengths, fact count and proof work before processing untrusted inputs. The Lean model checks the semantic fact cap and uses finite lists. It does not impose EVM gas limits.
4. Optionally amortize verification in an account-selected cache. Import authenticated links parent first. Cache a commitment per registration if future policies may change, or a verdict keyed by policy version for a fixed policy. Always match the owner's live reference. Bind the cache to the same chain, owner incarnation and canonical history. Never use an observer's unsigned “latest” assertion.

**The cost moves to accounts requiring history.** [Solidity contracts cannot read past logs directly](https://docs.soliditylang.org/en/latest/contracts.html#events). A trust-minimized implementation could verify a [receipt inclusion proof](https://ethereum.org/developers/docs/data-structures-and-encoding/patricia-merkle-trie/#receipts-trie) under a block header authenticated for that chain. The account needs a durable way to anchor older headers. [EIP-2935](https://eips.ethereum.org/EIPS/eip-2935) supplies a rolling 8,191-block window on supporting chains. That alone cannot cover a permanent identity. A receipt also cannot be supplied before its transaction has committed. A newly enrolled credential may need to wait before its first strict use.

A treasury can instead explicitly trust an external attester, with the corresponding risk of false statements and outages. Proof availability affects progress. False inclusions affect safety. Historical data can be archived off chain by anyone, but an RPC response by itself authenticates nothing. A cache populated on chain must be updated before [read-only ERC-1271 validation](https://eips.ethereum.org/EIPS/eip-1271). Keep receipt import outside the owner's edit and validation path.

## What was proved

| Result | Scope |
|---|---|
| [erasure](Flat/External/Core.lean) and [lift](Flat/External/Comparison.lean) | The smaller state machine gives the same successes, failures and remaining state as the integrated model. Every execution lifts to a reference execution with the same emitted links. |
| [immutable](Flat/External/Journal.lean) | No two different links can claim one registration reference along a forward history with non-wrapping counters. |
| [complete and unique](Flat/External/Route.lean) | Every live row has an authenticated route to bootstrap and all valid routes yield the same role and scheme facts. |
| [authentic and no_false_positive](Flat/External/Consumer.lean) | A sound inclusion checker suffices for safety even when other evidence is unavailable. The resolver can be given arbitrary lists. |
| [equivalent](Flat/External/Comparison.lean) | Given sound and available inclusions, a successful presentation exists exactly when the previous stored-root consumer would accept the actual history. This includes current-only policies and the existing protocol compatibility check. |

The full lists and journal are mathematical reference data. The smaller owner has neither. The comparison uses the correct opening of the old commitment. It does not establish cryptographic collision resistance, finality, canonical receipt verification, historical data retention, on-chain cost bounds or the deployed bytecode. Forks can have the same reference and different grants. Proofs must refer to the branch used for the live approval. The existing [Safe enforcement conditions](BOUNDARY.md) still apply.

## Isolated Solidity measurements

The [Forge fixture](../../contracts/test/ExternalHistory.t.sol) compares two small contracts with identical installation calldata, an existing parent and one new reusable row. The stored variant computes the two-fact root, writes one new storage slot and exposes a getter. The emitting variant logs two indexed references and two fact digests. Both assume the grant has already been authorized.

| Fixture | Runtime | Isolated install gas |
|---|---:|---:|
| Store and expose the root | 342 bytes | 46,974 |
| Emit the link | 173 bytes | 24,344 |
| Owner-side reduction | 169 bytes | 22,630 |

These are fixture results with Solidity 0.8.28 and the repository's Prague settings. They do not predict whole-owner bytecode, repeated writes, calldata costs on every network or net system savings. The test cache imports actual recorded fixture logs using a trusted test runner in place of a receipt verifier. Its tests cover skipped branches, missing parents, altered claims, domain changes and reset ancestry. It is not a production proof service.

## Can we skip receipt authentication?

**A promising alternative is to bind the issuer into the existing registration digest.** In the [compact layout](Flat/Store/Model.lean), each row stores the group head at installation. Keep the actual group head and its edit rules unchanged. Replace the digest in the row's copy with a hash of the old registration context, the issuer's previous row stamp and the facts of this installation. Keep the row's epoch and write number. This requires a layout that already stores that full digest per row.

~~~text
context = H(typed domain, chain, owner, era, group, row, epoch, write number, original group digest)
stamp   = H(registration tag, issuer stamp, context, first fact, optional second fact)
~~~

Use fixed typed fields and [unambiguous encoding](https://docs.soliditylang.org/en/latest/abi-spec.html#non-standard-packed-mode). Reserve zero for the bootstrap predecessor and absent facts. Reject a zero output. The owner derives all inputs from the approved transition, including the previous issuer stamp before any overwrite. A reset continues from the releasing manager. Bootstrap is the only fresh start. Bind each subsequent signature that used the old registration head to the new row stamp. Keep target-group preconditions on the original group head.

Emit the new stamp, predecessor, context and facts for discovery. A strict account takes the live stamp from the verified approval. An untrusted archive supplies the steps oldest first. Recompute from the bootstrap predecessor and compare with the live stamp. Each step needs one context word and two fact words in the fixture. The predecessor is the previous result. The account still needs to interpret the facts, for example by matching digests against known role and profile pairs. A policy that needs manager identities or other fields hidden inside context also needs their openings. The stamp establishes the recorded ancestry, never an Ethereum block number, receipt or timestamp.

An ordinary account needs no opening. A strict account can start at a previously authenticated prefix if it also has the relevant policy result for that exact stamp and policy version. Otherwise start at bootstrap. Cap the work and reject unavailable evidence. A public archive can withhold data. It cannot change a step while preserving the live stamp under the hash binding assumption.

The [Solidity experiment](../../contracts/test/RegistrationStamp.t.sol) compares writing one plain row digest and emitting its link against writing one linked digest and emitting its link with an extra context word. Both already have the context and issuer stamp. With the same settings as above, runtime grew from 345 to 448 bytes and installation from 47,019 to 47,541 gas. These fixtures include the common row write omitted from the earlier experiment.

| Steps | Opening data, excluding ABI envelope | Checker gas |
|---:|---:|---:|
| 3 | 288 bytes | 1,699 |
| 8 | 768 bytes | 3,618 |
| 16 | 1,536 bytes | 6,696 |
| 32 | 3,072 bytes | 12,880 |

These are isolated checker calls. Budget separately for transaction calldata, original context construction, live verification, decoding policy facts and policy evaluation. The fixture takes already authorized inputs and tests the hash operation. It omits production input derivation and access control. Its 32-step cap is illustrative.

## Reproduce the experiments

Run from the repository root.

~~~sh
(cd formal/flat-owner && python3 check.py)
(cd contracts && forge test --isolate -vv --match-path test/ExternalHistory.t.sol)
(cd contracts && forge test --isolate -vv --match-path test/RegistrationStamp.t.sol)
~~~
