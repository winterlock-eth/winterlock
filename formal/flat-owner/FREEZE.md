# Flat owner v1 permission freeze

**Decision, 14 December 2026.** Freeze the authority model below for implementation and verification. FlatMember is the replacement target. The [local wallet](../../app/README.md#flat-owner-on-local-anvil) uses it today. The release wallet and deployment scripts still target [AdminOwner](../../contracts/src/safe/AdminOwner.sol). This freeze gives client and proof authors a common reference. It grants no deployment approval and makes no claim of equivalence between the Lean model and the EVM.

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
| Contracts | FlatMember, three verifier profiles, scoped grants, retirement, recovery and Safe 1.4.1 and 1.5.0 fixtures. | Prove the [implementation step](SOLIDITY.md#verification-boundary) for storage, the parser, adapters and guard. The [runtime proof](implementation/README.md) covers dispatch and static calls. [Group retirement](implementation/retire/README.md) has proved storage effects, manager checks and a successful verifier response. The proof derives allocator bounds and connects the verifier call to the registered adapter and canonical ABI. Lean checks profile code and preserves storage for all 20 read-only methods. The leanSphincs-f adapter proof reaches reference verification under code and dispatch premises. The [edit proof](implementation/edit/README.md) covers permission checks and all six stored fields for non-deletion. It binds both edit roles to the intended keys, digests and adapter calls. It proves registration stamps and, under local slot separation, live lookup and preservation of unrelated rows. It checks the named manager after every edit and proves deletion clears the row. Excluding self-deletion requires the [blank hash premise](implementation/edit/README.md#survivor-and-deletion). The [edit step](implementation/edit/README.md#from-a-call-to-a-model-step) preserves the represented lookups and reference journal under stated premises. Prove the emitted event contents and remaining adapters. Keep account policy external. |
| Signing | [Rust](../../core/src/flat_owner.rs), WASM, typed approvals and [two-leaf D6 exercise](d6.mjs). [Chromium](../../app/scripts/flat-browser.mjs) reviews D6 payments, reserves a cancellation leaf, retires the device group and pays with a fresh tree. | Qualify offline signers against the [storage assumptions](SIGNING.md#flat-v1-device-boundary). Require one continuous writer. Never restore one-time keys. |
| Wallet | With a local sponsor, Chromium starts at **Create a new wallet**, creates a Safe, pays, reopens its encrypted keys and replaces a scoped device. The client test verifies that the old signature fails. A [manual import](../../app/README.md#review-a-local-payment-request) uses the extension parser for direct ETH payments, including one EOA plus a scoped device in a 2-of-2 Safe. | Complete origin-authenticated extension review, general multisig and proposal collection before switching release defaults. Integrate the local rotation and recovery flows into the chosen wallet, phone and board paths. |
| Recovery | [Chromium](../../app/README.md#rotate-and-recover-on-two-local-chains) rotates the verifier, retires the old profile, loses the wallet and recovers with a separate guardian. It displays inclusion per chain and resumes the missing changes. [Contract tests](recover.mjs) reject stale and foreign approvals. | Specify the supported custody and finality assumptions, including loss of the successor during a partial reset. Recovery stays optional. |
| Delivery | A local sponsor funds the first grant. The browser uses read-only RPC, checks quotes and refunds, and recovers lost setup and payment responses. It seals approvals before simulation. A refused solo submission can be cancelled or its signing group retired. [Resolution](../../app/src/lib/flat-receipt.ts) checks historical nonce state and the winning direct execution, or verifies retirement of every signing row. | Missing or ambiguous history keeps the payment pending. Cover indirect execution, public-chain finality, setup reimbursement and partial votes in the browser. Measure fees on L2 and with each supported proof type. |
| Deployment | [Deterministic local deployment](../../contracts/FLAT-DEPLOYMENT.md), pinned code and address checks. | Replace legacy release inputs, proof targets, client addresses and instructions together. Follow the [unaudited release checklist](../../docs/production.md). Public deployments remain blocked. |

**Browser acceptance test.** Direct and sponsored Chromium runs verify that a previously valid D6 approval fails after group retirement at the same Safe nonce. A fresh tree pays from the same Safe. A single row edit still leaves siblings live. The client always requests retirement when replacing the device.

**Next acceptance test.** Run the same sequence through extension review, including a restart with a held payment. Verify the device registration again before approving an external request. Keep the release default unchanged until that path and the implementation proofs are ready.
