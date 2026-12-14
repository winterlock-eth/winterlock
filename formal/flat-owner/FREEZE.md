# Flat owner v1 permission freeze

**Decision, 14 December 2026.** Freeze the authority model below for implementation and verification. FlatMember is the replacement target. The [local wallet](../../app/README.md#flat-owner-on-local-anvil) uses it today. The ordinary wallet and release scripts still target [AdminOwner](../../contracts/src/safe/AdminOwner.sol). This freeze gives client and proof authors a common reference. It grants no deployment approval and makes no claim of equivalence between the Lean model and the EVM.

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

## Replacement checklist

The project has only disposable test accounts. Recreate them with fresh keys. There is no account migration or old-vault import requirement. A new CREATE2 identity has a new address. Never copy a one-time tree into a new profile. Retain the old owner as a comparison fixture while it still has callers.

| Area | Verified locally | Remaining before switching the default |
|---|---|---|
| Contracts | FlatMember, two verifier profiles, scoped grants, retirement, recovery and Safe 1.4.1 and 1.5.0 fixtures. | Match the [model and runtime](SOLIDITY.md#verification-boundary), including the parser, proxy, adapters and guard. Keep account policy external. |
| Signing | [Rust](../../core/src/flat_owner.rs), WASM, typed approvals and [two-leaf D6 exercise](d6.mjs). | Integrate the reservation log on each supported device. Fail closed after loss of history. Never restore one-time keys. Document the single-writer assumption. |
| Wallet | Chromium on Anvil creates a Safe, pays, signs a message, reopens its encrypted keys and replaces a scoped device. The client test recovers after a lost receipt and confirms that the old signature fails. | Replace ordinary onboarding, review, extension and signing flows. Support revocation, key rotation, verifier changes and the chosen phone and board paths. |
| Recovery | [Two local chains](recover.mjs) can accept a common successor independently. The test checks stale and foreign approvals. | Show live state per chain and resume incomplete changes. Test loss of the device with a separately held recovery key. Recovery stays optional. |
| Delivery | The browser uses a local gas sponsor. Shared refund estimates cover a reusable flat vote. | Connect browser setup and payment to the relayer. Exercise partial and full votes, fee review, failure, retry and L2 costs with each supported proof type. |
| Deployment | [Deterministic local deployment](../../contracts/FLAT-DEPLOYMENT.md), pinned code and address checks. | Replace legacy release inputs, proof targets, client addresses and instructions together. Follow the [unaudited release checklist](../../docs/production.md). Public deployments remain blocked. |

**Next acceptance test.** From an empty browser profile, create a fresh flat Safe through the normal wallet, review a relayer quote, sign a payment, receive its execution receipt and reopen the same account. Revoke the device, confirm an outstanding approval fails, then sign with a replacement. Run on disposable networks before changing release defaults.
