# Claims and their evidence

Use the [verification record](flat-release-evidence.md) to match each claim to the exact code, proof and assumptions. For a deployment on Ethereum, compare the code at each address with the [reproducible build](../contracts/FLAT-DEPLOYMENT.md) and check the [release record](production.md) for that chain.

The [previous evidence record](https://github.com/winterlock-eth/winterlock/blob/1e34ae447647ae3039ff40348254b25f5e452d49/docs/claims.md) applies to earlier software. Use the source and proofs at the matching revision when investigating a previous release.

## What counts as evidence

- A bytecode theorem is about particular bytes in Jaune’s EVM semantics, on the forks and under the assumptions in its statement. A proof of what follows from success does not establish that the call succeeds.
- A model theorem concerns the rules in that model. A connection to executable code needs its own argument. Aeneas proofs of translated Rust functions stop at the translated interface.
- A fixture demonstrates the selected cases. A bounded search tests a model within the chosen bounds. Neither establishes an invariant for arbitrary executions.

## The member and its implementation

### Creation and forwarding

The [constructor proof](../formal/flat-owner/implementation/construction/README.md) checks installation from a valid creation image. The [proxy proof](../formal/flat-owner/proxy/README.md) follows the 45-byte runtime through delegation and a normal return or explicit revert. It preserves member context. Check the actual implementation target, code, available gas, depth and storage separation on each network.

The [refinement theorem](../formal/flat-owner/implementation/refinement/README.md) ties successful implementation calls to represented changes, counted approvals or storage-preserving reads. `All.refines` and `All.member_refines` cover implementation and proxy entry. The relation covers selected lookups. A new observation can require additional premises. [Getter results](../formal/flat-owner/implementation/views/README.md) distinguish returned values from the existence of successful calls.

### Authorization and changing schemes

A manager can change other credentials and verifier profiles. The [authority table](../formal/flat-owner/FREEZE.md) gives the rights and their combinations. `Agile.retired` rules out restoring a retired profile. A remaining manager is a structural property. The contract cannot establish that its secret remains available.

- [Edits](../formal/flat-owner/implementation/edit/README.md), [configuration](../formal/flat-owner/implementation/configure/README.md), [group retirement](../formal/flat-owner/implementation/retire/README.md) and [reset](../formal/flat-owner/implementation/reset/README.md) identify authorization and storage conditions for each operation.
- [Signed history](../formal/flat-owner/implementation/history/README.md) traces a live key back to the initial trust anchor. `Signed.initial`, `Signed.advance` and `keys_valid` require consistent represented history across calls. Concrete historical management signatures use the pinned leanSphincs-f profile.
- [Manager migration](../formal/flat-owner/implementation/migration/README.md) composes admission, self-rotation with successor acceptance and retirement of the original profile. `member_migrate` constructs the three proxy executions with signed frames, consistent storage, available code, verifier answers and sufficient gas. These premises must be established separately on each chain.

### Safe approvals

[Signature checks](../formal/flat-owner/implementation/signature/README.md) bind the approval to the account, chain, live registration and requested digest. A reusable key can approve a message only with the corresponding right. A one-time tree can approve only transactions in its account and nonce range.

`Sign.tx_valid_d6` connects a counted D6 signature to the enrolled tree and reference root. `Sign.valid_lsf` covers the reusable voter. The [reference proof](../formal/flat-owner/implementation/reference/README.md) requires the correct code and ordinary dispatch. It does not make an arbitrary caller a Safe. Check the actual account implementation and nonce behavior.

An optional [transaction guard](../formal/flat-owner/SOLIDITY.md#optional-transaction-guard) can constrain which registrations the account accepts. The [event proofs](../formal/flat-owner/implementation/creation/README.md#replay-across-member-calls) connect creation and successful member calls to the selected journal. The consumer must still establish receipt completeness, ordering, finality and the binding conditions in `Flat/External/Stamp.lean`.

For the two [local guard fixtures](../formal/flat-owner/guard/README.md), a successful hook checks the live row and evidence of each counted contract signature. The [Safe assumptions](../formal/flat-owner/implementation/guard/BUNDLE.md) include dispatch and call order, the shared signature bytes, threshold, nonce, code and state continuity. The proof covers the ordinary transaction path. It excludes modules, message handlers and deployments with other immutable values.

### Execution and gas

[Forward execution](../formal/flat-owner/implementation/liveness/README.md) constructs successful runs for the four mutations and two signature methods from valid inputs, explicit gas bounds and external answers. `Vote.succeeds` still requires the nonce response for a transaction and, on the legacy `isValidSignature(bytes,bytes)`, the caller's `VERSION()` answer. `Vote.succeedsVoting` covers a signer whose key's `_verify` returns (`VerifyWalk`, the premise retirement uses): a built-in leanSPHINCS-f or D6 key, an original leanSPHINCS key, or a key in a configured table profile, with the verifier's or adapter's answer as a premise. `Vote.succeeds` and `Catalog.succeeds` cover a signer whose key is the built-in leanSPHINCS-f. `Vote.succeedsD6` covers a transaction signed with the built-in D6 key in its nonce window, with the pinned D6 verifier's answer (`RootAnswer`) as a premise. `Vote.d6_succeeds` derives that answer from the WOTS verifier proofs. It needs the reference D6 verifier's acceptance of the signature and the verified runtime at the pinned address. Keys in configured profiles are open for configure. `retire_succeeds` covers an issuer key that is the built-in leanSPHINCS-f or belongs to a configured table profile, with the verifier's or adapter's answer as a premise. The bounds apply at frame entry. Proxy overhead, transaction inclusion and fees are separate.

`WotsEvm.returns` and `LsfEvm.returns` relate successful verifier calls to the reference functions. `WotsEvm.succeeds` and `LsfEvm.succeeds` prove the forward direction under their own input and gas conditions. For the [built-in leanSphincs-f verifier and the two pinned adapter and verifier pairs](../formal/flat-owner/implementation/adapters/README.md), reference acceptance supplies the positive answers under the stated input, code, call depth and gas conditions. In this version that covers retirement, configure, edit (with a reusable new key's possession proof) and reset with a leanSphincs-f key on either path (built in, or a configured profile with the `LeanSphincsProfile` adapter whose presence is a premise; a reset's successor accepts on the built-in path), both Safe approval methods with a leanSphincs-f key on either path (`lsf_vote_succeeds`, `lsf_table_vote_succeeds`), and Safe transactions signed with a built-in D6 key (`Vote.d6_succeeds`) or a D6 key in a configured profile with the `D6Profile` adapter (`d6_table_vote_succeeds`). For the other methods, `d6_verifies` supplies a built-in D6 key's verify facts (`D6Verifies`, the verifier's answer included) from the reference acceptance in the same way, but no corollary states it yet. The [callee theorem](../formal/owner-evm/OwnerEvm/Callee.lean) connects a STATICCALL answer to its child execution. Additional profiles need their own arguments.

## Signing and recovery

The [one-time signing analysis](../formal/flat-owner/SIGNING.md) separates two questions. The [reviewed Safe versions](../formal/flat-owner/implementation/guard/BUNDLE.md#reviewed-safe-releases) use the old nonce in the transaction digest and advance it before checking signatures. Reverting the outer call rolls that change back. A device can already have disclosed a signature during simulation, before any execution or public queue entry.

- `Built.oneHash` and `Built.twoVersions` describe one signing log. `Vectors.vectors_pass` checks the shared cases in `core/tests/vectors/keylog.json`.
- `OneTime.decide_spec`, `OneTime.read_spec` and `OneTime.new_spec` check the translated Rust rules in `device/src/onetime.rs`. `OneTime.safe` and `OneTime.two_per_nonce` give the limits in a run of one tree. `KeylogRule.pickSlot_eq` connects the abstract picker to these rules on the same log.
- `Coverage.no_reuse` requires visibility of all relevant disclosures. `Coverage.missed` identifies what must be missing if two different digests use one leaf. These results cannot establish exclusive storage on a physical device.
- The [nonce recovery model](../formal/recovery/README.md) requires enough distinct owners prepared to approve the same cancellation, fair delivery and execution. Another payment can advance the nonce first.

Persist and read back a reservation before releasing a signature. Never restore one-time trees. After suspected copying or loss of history, retire the group on every chain and issue fresh keys. The same address on another network may have different active credentials.

## Tests and deployment

`test_manifest_matches_compiler_and_predictions` and `test_candidate_cannot_claim_approval` check the deployment manifest. `test_rehearseDeployment` covers deployment, repeat execution, a scheme change, stale approvals and payments in disposable state. Record separate results for pinned forks. A fixture cannot verify public code, fees, client or relayer configuration, or finality.

Follow the [production checklist](production.md) and [repository checks](../README.md#build-and-test). Check the manifest’s runtime hashes against independent nodes before claiming a deployed match. The existing testnet checks for the two shared verifiers say nothing about a deployment of the new owner.

## What nothing covers yet

A proof of correct verifier execution assumes its specification and hash primitives. No theorem here establishes cryptographic hardness, equivalence of the EVM semantics to every client, trustworthy device displays or reliable flash storage. Review the selected builds, firmware, signer budgets, network assumptions, relayer availability, recovery credentials and each account’s actual guards. Check what happens if a key is registered more than once, the RPC is wrong or one network misses a revocation.

## Security history

The [failed-write advisories for the previous signer](https://github.com/winterlock-eth/winterlock/security/advisories/GHSA-vj3m-6qrh-548w) and [board flash log](https://github.com/winterlock-eth/winterlock/security/advisories/GHSA-hjvr-3764-ppgv) motivate interruption tests. Keep the [verifier limitations](../formal/wots/README.md) in view when selecting parameters. [Report problems privately](../SECURITY.md).
