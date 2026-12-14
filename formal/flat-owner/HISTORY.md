# Can the owner drop the authorization-history commitment?

**Yes, if a strict account can authenticate individual registration events.** Keep the existing registration version in the owner. Emit one link when a registration is installed. Accounts checking only today's signature need no history service. A strict account can reconstruct just its signer's ancestry, even if nobody was following the owner when it enrolled that key.

This removes the extra policy-history slot per row. It preserves the group commitment used to order edits, the registration stamp, revocation epochs, the reset era, verifier admission and all signature checks. It adds no owner callback, subscriber registry or new global counter. A failed external service cannot stop the owner rotating a credential. It can stop a strict account accepting a vote.

A [follow-up experiment](#can-we-skip-receipt-authentication) reuses the registration digest so that even a strict account can skip receipt verification.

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

## Recommendation

The [Solidity implementation](SOLIDITY.md) uses the linked stamp. The [binding proof](Flat/External/Stamp.lean) covers false openings and reuse of a previous stamp by a later installation. The [incremental update proof](Flat/External/Update.lean) connects the issuer's previous stamp to the complete reference path through every modeled transition. It uses a ghost map of original group digests and the exact installation facts. Proving that the concrete encodings, verifier calls, signed statements and deployed bytes preserve this model remains open. The stored-root approach remains available when the row layout lacks a digest to reuse.

Run from the repository root.

~~~sh
(cd formal/flat-owner && python3 check.py)
(cd contracts && forge test --isolate -vv --match-path test/ExternalHistory.t.sol)
(cd contracts && forge test --isolate -vv --match-path test/RegistrationStamp.t.sol)
~~~
