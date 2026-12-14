# Flat owner v1 permission freeze

**Decision, 14 December 2026.** Freeze the authority model below for implementation and verification. The existing [AdminOwner](../../contracts/src/safe/AdminOwner.sol) remains the wallet and deployment target. This freeze gives client and proof authors a common reference. It grants no deployment approval and makes no claim of equivalence between the Lean model and the EVM.

## What a credential may do

The owner has one flat table. A row number confers no authority. The first five permissions can be combined on reusable keys. Zero is reserved for an empty row. A zero account scope means all accounts on that chain.

| Bit | Right | Direct authority |
|---:|---|---|
| 1 | MANAGE | Manage other rows, admit or permanently retire verifier profiles, retire other groups and release a reset. Global only. |
| 2 | ROTATE | Replace the signing key in the same row while preserving rights and scope. |
| 4 | ISSUE | Together with TX, fill an empty row in the same group with a transaction tree for an account already in scope. |
| 8 | TX | Approve a transaction in scope. A one-time tree must have exactly this bit, one specific account and a valid nonce range. |
| 16 | MESSAGE | Approve a message in scope using a reusable key. |
| 32 | RECOVER | Release a reset. Exclusive, global and reusable. Never counts as a surviving manager. |

A reset requires a distinct successor's acceptance, the live releasing registration and group head, a higher era and both active profiles. It clears prior rows and admissions and preserves permanent bans. The new manager starts with MANAGE and ROTATE. Every mutation must leave an active manager. This is a structural check and cannot establish continued possession of a secret.

Group retirement revokes all siblings including issued trees. A single row removal does not. Ordinary edits have no global operation counter. Each chain requires its own authorizations and inclusion.

Recovery is optional. A quorum can choose a successor it controls. An unrestricted manager can remove recovery immediately. Thresholds belong in verifier profiles. An optional recovery delay and veto remain research ideas. The owner imposes no timer or spending rule. Accounts choose which signature and installation histories to accept.

## Compatibility and next release

Review changes to the table, scope, delegation, reset or survivor rules as changes to this decision. Keep the [wire format](SOLIDITY.md#wire-format-v1), [Lean rights](Flat/Model.lean), [Solidity owner](../../contracts/src/flat/FlatOwner.sol) and [permission vectors](test/permissions.lean) consistent. The [checks](SOLIDITY.md#verification-boundary) exercise two Safe releases and two local networks. The older removal-delay experiment is excluded.

The next milestone is **one end-to-end migration using the actual wallet and signer**. The Solidity harness already performs an authorized Safe owner swap. Before changing the default owner, close these gaps.

1. Produce shared vectors from the Rust core and check them against the contract. Cover CREATE2 prediction, verifier admission, grants, registration stamps, votes, reset, revocation and chain-specific replay rejection. Version the new path so old accounts remain readable and recoverable.
2. Teach the wallet, signing devices and relayer the new domains and signature envelopes. Replace counter-based catch-up with per-chain state checks. Simulate full Safe execution for transaction validation. Retire old one-time trees and establish a fresh instance and continuous signing log on each chain.
3. Exercise an authorized owner swap and payment on both Safe releases, including interrupted migration on a second network. Keep the old implementation available for unmigrated accounts. A fixed proxy cannot be upgraded in place.
4. Connect the model to the compiled runtime and proxy, document outstanding assumptions and update proof inputs, deterministic deployment scripts, manifest, client addresses and release checks together. Preserve the existing proof targets for legacy accounts. Review the release policy separately.
