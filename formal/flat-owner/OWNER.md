# A permanent owner with replaceable signature schemes

**Design decision.** Keep one address and one vote per owner. Put credentials in a flat table. Give the owner control over which verifier implementations it trusts. Give each relying Safe control over which approvals count for that Safe. A Safe can tighten its requirements without rotating everybody's keys. A member can adopt a new scheme without changing the owner list or threshold, provided that Safe accepts the new path.

This is an executable **reference specification** for a new owner. The [Solidity candidate](SOLIDITY.md) implements a bounded version with an external transaction guard and linked registration stamps. The [machine](Flat/Agile/Machine.lean) is the entry point. The [examples](Flat/Agile/Examples.lean) exercise it with symbolic signature evidence. No deployed code, production verifier or client has changed. Existing [fixed implementation proxies](https://eips.ethereum.org/EIPS/eip-1167) still point at the old code. Moving a Safe that already uses one requires a separate authorized migration. Address continuity begins with the new owner.

## How a member changes algorithms

Suppose a member uses a personal Safe and a treasury Safe. Their only manager uses scheme A. They want to move to B, install a new laptop under C and use a payment tree under D.

1. The manager admits the exact verifier for B. Admission gives no credential a new permission.
2. A signs the in-place change. B signs the same change in the possession domain. The manager keeps its rights. There is no spare row requirement. A can now be retired because the post-change manager uses B.
3. B admits C and D and grants the laptop a reusable credential under C. The laptop can issue scoped transaction trees under D if it holds both transaction and tree-issuance rights.
4. The personal Safe checks the verifier used today. The treasury also checks the algorithms used to authorize the laptop and the tree. A treasury ban on grants by A still rejects this path. **A valid migration cannot erase its own history.** A policy that permits prior grants but forbids current signatures under A allows a planned transition.
5. On laptop loss, retire its group, including any sibling trees the manager never saw. On loss of the complete inventory, an authorized reset can replace all groups locally in one step.

Run this sequence separately on every chain. The executable fixture uses IDs 1, 2, 4 and 6 for A through D. Its tests include denied admissions, missing possession, a changed runtime, a substituted history, the wrong account, a revoked group and split retirement records.

## Authority and calls

A registration contains its verifier ID, a commitment to canonical public material, rights, scope and registration stamp. A one-time root also gives the first nonce and height. Scope is all accounts or one (chain, Safe) pair. The five ordinary rights are manage, rotate self, issue tree, sign transactions and sign messages. [RECOVER](SOCIAL.md) is a sixth, exclusive right for global reusable keys. It can release a reset but cannot serve as a surviving manager. A group has a retirement epoch and a commitment to its writes. Membership only couples revocation. No slot has intrinsic authority.

Management has global scope because a manager can issue another manager or grant transaction rights. A device with only self-rotation keeps exactly the same rights when it changes its reusable key. A non-manager issuing a tree needs an empty sibling row, authority to transact on the selected account and permission to issue. A tree can only approve transactions for that account. The two leaves per nonce remain a property of this payment interface. Arbitrary future stateful signing protocols may require a different interface.

The [state machine](Flat/Agile/Model.lean) has three mutation families. Group retirement is an edit variant. Every successful mutation also supplies the coordinates of **one surviving manager**. The contract checks that row in the resulting state. The coordinates are a lookup hint with no authority, so any caller can supply them. This avoids scanning all groups or maintaining a global manager count.

| Operation | Necessary authority and preconditions | Effect |
|---|---|---|
| Configure verifier | Active manager signs its exact registration, reset era, target scheme and operation. Enable requires a matching observed descriptor. | Enable a fresh ID, or permanently retire a fresh or enabled ID. No credential list scan. |
| Edit row | Active issuer signs its registration, reset era, exact target group state and edit. A new reusable key proves possession in a separate domain. Newly installed schemes must be active. | Write one row and advance its group's commitment. Emptying a row leaves sibling credentials active. |
| Retire group | Manager in another group signs the target group and expected epoch. | Advance the epoch. All rows under the old epoch stop counting even if their writes were unknown to the manager. |
| Reset | A current manager or RECOVER credential releases the plan. A distinct successor accepts the same chain-specific consent. Pin the releasing group, old era and complete plan at a higher reset generation. Both verifier IDs must already be active. | Install only the successor manager. Clear other admissions and keep permanent bans. Include the previous authority in the successor's history. |

The 64-bit era starts at 1. Each reset advances it by 1 through 2³². At 2⁶⁴ − 1 no reset is possible, including recovery. Reaching that limit takes [at least 2³² successful resets](Flat/Reconcile/Bounded.lean). Signers should show the old and proposed eras on each chain and flag jumps larger than one.

A reset generation changes only on reset. It does not sequence ordinary edits. The candidate binds **all** signatures to the owner and chain, including management. This gives up one reusable cross-chain admin signature. A signer may review a batch of local statements together. Atomicity ends at the chain boundary. The earlier portable-edit and delayed-recovery experiments remain comparisons. No timer is required here.

## Verifier identity and the permanent boundary

Each verifier profile identifies a key class, adapter address, runtime code hash, pinned dependency commitment, encoding version and parameter commitment. Its ID commits to the whole descriptor. Observe the runtime and dependencies at use time. Refuse an unavailable, changed or wrong-class profile. Managers may retire unavailable code using a different live verifier. Verify a new key's proof with the **new** profile and the authorization with the **old** one.

The owner stores a fixed-size commitment in place of variable-length public material. A future adapter can open different key and signature encodings. The implementation must bind canonical parameters, key material, signature encoding and the entire typed statement. It must reject malformed, ambiguous or oversized inputs and unexpected return values. An adapter call must be read-only and bounded. Mutable proxies, external state and unpinned dependencies can change semantics under the same runtime hash. A code hash alone cannot establish verifier correctness.

Retirement blocks every future use of an **exact ID** as manager, recovery authority, issuer, successor or signer on that forward history. It does not invalidate already issued credentials under different IDs. Nor does it recognize semantically equivalent code under a different descriptor. A Safe excluding an algorithm family should select reviewed IDs explicitly, including the relevant historical roles, and default to denying unknown IDs. An arbitrary user-selected algorithm name is insufficient.

The verification adapter, key format and parameters can change. The owner's own commitment hashes, typed statement format, account integration, EVM semantics and two-leaf payment geometry remain trust assumptions. The result establishes signature-scheme agility within these interfaces. It does not establish agility of every cryptographic primitive.

## Policy enforcement

**Placement.** The [separate consumer model](BOUNDARY.md) gives the same modeled verdict as the integrated machine for ordinary sequential Safe transactions. Put each Safe’s policy in the consuming account. The owner returns authenticated facts and keeps the checks intrinsic to a credential. The account-to-policy mapping below belongs to the integration. A wallet preview is advisory.

The integration supplies the trusted owner address, chain, Safe, transaction nonce or message purpose, and digest. An envelope supplies the era, group, registration stamp, row, signature and optional evidence. The owner checks that the signed request matches the independent demand, the registration is live, the credential has permission and the presented verifier is active. The relying account selects the policy. There is no caller-supplied switch to bypass it.

| Account mode | What it checks | Cost beyond normal validation |
|---|---|---|
| Current signature | Role and exact verifier used now. Requires an empty history argument. | One policy decision |
| Full history | Current check plus every role and scheme in the actual authorization path, up to the account's limit | Work and evidence proportional to path length, bounded by that limit |
| Missing policy | Refuse | No fallback to a permissive account |

For unfiltered usage the account must explicitly select an allow-all current policy. The candidate assumes a trusted account-to-policy mapping. For an actual Safe, policy selection must come from the Safe or an immutable binding it controls. The default route and every alternative acceptance path have to enforce that same choice. A Safe-wide requirement on *all* owners needs enforcement by the Safe integration. An individual owner's decision cannot constrain an unrelated co-owner.

**Authorization evidence.** The [linked-stamp variant](HISTORY.md#can-we-skip-receipt-authentication) binds the issuer into the existing row digest. The [current owner](HISTORY.md) also commits each installation height to a separate per-row root so the account can enforce historical deadlines while retaining predictable stamps. It still needs access to the data. The integrated reference below retains a commitment for comparison.

In the integrated reference, each row stores one extra 256-bit commitment. Start at the bootstrap fact. On every grant, prepend the issuer role and verifier and, for a reusable key, the possession role and verifier to the issuer's previous commitment. Reset prepends release and acceptance. A self-rotation reads its old commitment before overwriting it. Siblings remain unchanged. Configuration grants no credential and contributes no issuance fact. The proof covers the path that appointed a credential, excluding unrelated keys, admission decisions and the signer's entire transaction history.

The [evidence refinement](Flat/Agile/Evidence.lean) gives identical commitments after each transition to recomputing from complete lists. An account can change policies without rewriting credentials. A strict approval must open the commitment and pass every test. In the proof, a different submitted path must not collide with the actual one. The commitment authenticates facts without guaranteeing their availability. Emit enough public events to reconstruct them from a known genesis. Missing or excessively long evidence fails closed. Under [ERC-1271](https://eips.ethereum.org/EIPS/eip-1271) validation cannot update a cache or record a WOTS use.

The earlier [one-bit observer](Flat/Policy/Compact.lean) remains useful for a fixed policy. The new commitment trades variable read cost for support of changing policies and multiple accounts. Strict history can eventually exceed a Safe's cap. The account would have to raise its bound or make a separately authorized trust decision. There is no implicit history truncation, automatic checkpoint or policy downgrade. For long-lived Safes, benchmark this before committing to the representation.

## Recovery, retirement and disagreement

A manager is structurally present after each accepted change. This does not guarantee that anyone still holds its private key or that its algorithm will be trustworthy tomorrow. A usable independent authority must be arranged before losing the only manager. An offline reset also requires a still-valid release, a live successor verifier and the successor's acceptance. A reset signed in advance is invalidated by changes to the pinned releasing group. Conversely, it can wipe changes in other groups made after the release. Preserve that distinction in the device review.

After two local resets to the same plan the credential books agree and the same successor profile is enabled. The complete verifier catalogues agree **if and only if** the prior sets of permanent retirements agree. A retirement can be applied on a chain where the target verifier was never installed. This lets cooperative managers align a known finite union of bans, assuming the surviving manager uses a different scheme. Neither equality of books nor equality of bans implies equality of historical policy verdicts. The incoming authorities may have different histories.

An immediate reset needs a successor profile available on both sides. A profile banned on either chain cannot be that common successor. Each chain must deliver its own approvals. A lagging chain retains its previous authority until then. There is no recovery guarantee after compromise of every authority, an algorithm failure with no alternative route, or a permanent partition.

**One-time keys.** Keep the [single continuous log assumption](SIGNING.md). Use fresh independent instances across chains, accounts and replacements. A copied signer can still disclose two signatures. Retirement cannot take them back. The contract does not certify the physical signer or assume honest RPC and queue data can reconstruct lost history. The [ERC-8499 stateful-key conditions](https://eips.ethereum.org/EIPS/eip-8499#stateful-keys) and the existing public-seed question remain separate implementation work.

## Proof map

| Property | Lean evidence |
|---|---|
| No unapproved issuer, possession on reusable installation, limited delegation, surviving manager and terminal bans | [Safety](Flat/Agile/Safety.lean) — `issuer_active`, `possession_required`, `limited`, `retained`, `permanent` |
| Migration in the same row with unchanged rights and untouched siblings, old group and reset approvals stay invalid | [Lifetime](Flat/Agile/Lifetime.lean) — `rotate_manager`, `group_retired`, `reset_retired` |
| Same reset plan on different networks, preservation of bans, ability to align and preservation of old authority evidence | [Networks](Flat/Agile/Networks.lean) — `reset_agreement`, `same_enabled_after_reset`, `align`, `reset_history` |
| Historical evidence stored correctly and checked without granting new permissions | [Evidence](Flat/Agile/Evidence.lean) — `roots_step`, `narrows`, `faithful`, `enough` |
| Composition over all finite runs, explicit demand binding and scoped transaction-only leaves | [Machine](Flat/Agile/Machine.lean) — `consistent`, `vote_sound`, `strict_vote`, `leaf_vote` |
| Concrete positive and negative decisions with symbolic inputs | [Examples](Flat/Agile/Examples.lean) |
| Expired statements change nothing, separate release and acceptance deadlines, the safety results above with deadlines | [Deadline](Flat/Agile/Deadline.lean) — `expired`, `unchanged`, `release_until`, `accept_until`, `retained`, `issuer_active`, `vote_sound`; [examples](Flat/Agile/DeadlineExamples.lean) |
| History dated by block time binds its path and times | [Dated](Flat/External/Dated.lean) — `binding`, `retimed`, `checked`, `chain_sorted` |
| Computed genesis equals the genesis creation used to store | [Genesis](Flat/Store/Genesis.lean) — `computed`, `genesis`, `no_genesis` |
| Built-in profiles present by the verifier's hash, delegated code refused | [Builtin](Flat/Agile/Builtin.lean) — `builtin_present`, `delegated_adapter`, `delegated_dependency`, `agile_builtin` |
| Safe version gate on the legacy signature entry | [Version](Flat/Safe/Version.lean) — `refuses_old`, `accepts_new`, `pre14_refused` |

## What remains before a replacement can ship

1. **Verify the candidate formats.** Review the [wire format and storage layout](SOLIDITY.md), including exact limits and typed encodings. The mathematical model uses natural numbers and signature oracles. Prove a bounded refinement, including lazy reset of admissions with persistent retirement markers, using the [existing group layout](Flat/Store/Layout.lean).
2. **Prove the Safe boundary.** Bind the real requesting account, chain, purpose, digest and nonce. Define who may change an account policy and what happens to pending signatures. Verify the policy cannot be bypassed through another validation route. The model accepts these integration inputs as trusted.
3. **Extend local comparisons.** The candidate exercises real verifiers and both Safe versions locally. Verify full state and validation equivalence, measure realistic wallet workloads and demonstrate a complete migration with independent signers on two test networks. Verify the implementation and deployed bytecode before assigning the existing owner's assurance level to it.

Run `python3 check.py` from this directory. The clean checker rebuilds the experiment, enumerates all named results and checks their axiom dependencies.
