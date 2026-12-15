# A signing identity that survives a change of keys

## Search goal

Find the smallest set of rules that lets a person keep one signing address through repeated changes of keys, devices and signature algorithms. Preserve the person's role in every account. Prove what a device can do, what revocation ends and how control can be restored when networks disagree. State exactly where a surviving authority, a reliable signing log or a delivered update is indispensable.

## Current candidate

[The proposed owner contract](OWNER.md) combines the flat table, group retirement and immediate reset with explicit verifier admission and permanent retirement. It requires a surviving manager on an enabled verifier after each operation. Each relying Safe chooses current-signature or full-history checks. The [separate policy experiment](BOUNDARY.md) puts this decision at the account boundary. The [Solidity candidate](SOLIDITY.md) reuses the registration digest to authenticate [installation links](HISTORY.md) without a receipt oracle. The integrated reference retains one commitment per registration for comparison. The model binds management signatures to a chain and leaves delayed recovery out of the core.

The sections below compare the smaller building blocks and alternatives. Their individual assumptions matter. In particular, reset convergence of the credential book alone says nothing about permanent verifier bans or a Safe's historical policy.

## Smallest credential model tested

Use a flat table of credentials at one owner address. A row holds a key, verifier identifier, rights and account scope. A group shares revocation fate. Group membership confers no authority. A manager is a reusable credential with the management permission. The management permission is powerful because its holder can issue another manager or signer, even when it cannot sign transactions directly.

The basic credential table has two operations.

1. **Edit one credential.** A signed edit names the expected group state. It can install a key, rotate one, or empty a row. A new reusable key also signs. A device with self-rotation permission can replace its key while preserving its exact rights. A device with tree issuance and transaction rights can add a payment root only within its scope and group.
2. **Retire one group.** A manager in a different group signs its identifier and epoch. The whole epoch ends, including rows missing from the manager's local view. This is how to retire a lost laptop. A single-row revocation leaves independent roots active.

There is no global operation counter. Use reusable keys for transactions and messages by default. Allow WOTS as an optimization for nonce-bearing transactions only when secrets have a reliable, continuous usage log. Give each new account and network independent one-time key material. A transaction nonce selects possible leaves. It cannot establish that a restored copy has never signed with them.

The stable owner address is an input to verification. The Safe retains its owner list and threshold. The model covers one owner's verdict only. No fixed row count follows from the proofs. A fixed capacity must leave room for migration and recovery, especially a spare group during a handover.

See [Can Safe prevent WOTS key reuse?](SAFE.md) for the copied laptop example, the reservation protocol and its trust assumptions. For known payments, the test registry can reserve multiple digests in the tree enrolment transaction. Spontaneous payments still need a separate prior commitment under this approach.

### What survives repeated migration

[Lifetime](Flat/Local/Lifetime.lean) proves that a self-rotatable reusable row can move through **any finite list** of key and verifier pairs. At each step the old key must authorize the change and the next key must accept. Every other registration is preserved, including sibling payment roots. The original stamp fails at the end of any nonempty sequence, even if the key returns. [Validity](Flat/Local/Validity.lean) preserves valid credential formats and constrains accepted one-time approvals to the right account, network, transaction purpose and nonce range.

### Two ways to reunite chains

[Handover](Flat/Local/Handover.lean) proves that any two finite histories from the same bootstrap have an unused common group in the unbounded model. Each local manager installs the same successor there. The successor then retires each previously used group on both networks up to one more than the larger of its two epochs. Skip groups pristine on both. Both books become identical, with only the successor left. This uses one appointment per network and, for each affected group, one retirement on the leading network and one plus the epoch gap on the lagging network.

The proof requires an accurate inventory, both local authorizations, successor signatures, and an uninterrupted successful sequence. It gives no way to extract an inventory from untrusted data. [Interrupted handover](Flat/Local/HandoverTests.lean) shows an old laptop can still sign during cleanup and an old manager can remove the incoming manager. The two-operation route is suitable for cooperative maintenance.

**Add an atomic reset for disaster recovery when the inventory may be incomplete or a handover must take effect in one local step.** The omitted-group theorem proves that ordinary operations leave all rows of any unaddressed group untouched. A reset instead advances a separate reset generation, replacing every grant with the chosen manager. It still needs authority and inclusion on each chain. It cannot win a race by construction. A time delay and an external cryptographic policy are separate options.

## Why these parts remain

| Simpler candidate | Decisive evidence | Design consequence |
|---|---|---|
| Independent rows only | [Issuer removed, payment tree still works](Flat/Example.lean) | Keep a common revocation group for credentials sharing a device. |
| One edit number per owner | [One network skips an enrolment, then refuses the replacement](Flat/Networks.lean) | Order changes within a group. |
| A group sequence number alone | [Equal write count with different keys](Flat/Local/Networks.lean) | Bind the expected state as well as the epoch. |
| Group retirement for every split | [Manager rotation invalidates the other branch's authority](Flat/Local/Networks.lean) | Each branch must authorize the common replacement locally. |
| Recovery with no remaining authority | [Loss is preserved by non-manager edits](Flat/Reconcile/Loss.lean) | Arrange an independent route while the manager is trusted. |
| Decide historical compliance solely from current keys | [Identical owner state with different verdicts](Flat/Policy/Examples.lean) | Authenticate history for a relying account that cares how a credential got there. |

These comparisons rule out particular simplifications under the stated requirements. They do not prove global minimality across all possible protocols.

## Recovery choice

The owner supports [optional social recovery](SOCIAL.md) through an exclusive RECOVER credential. The separate experiment with delayed guardian removal stays outside the candidate.

For a lost or copied WOTS signer, keep the owner and replace the affected device slot on every chain. Enrol fresh trees. A clean network scan cannot certify the old log. [Signing and recovery](SIGNING.md) explains the proof, the browser test and the outstanding ERC-8499 check.

| Route | Extra owner state | Assumption | Cost of a copied backup |
|---|---|---|---|
| Cooperative reset | None beyond the reset domain | Current authority on each chain is available. | A copied manager can authorize a different successor on that chain. |
| Pre-signed release to one successor | None beyond cooperative reset | Retain the release for each chain and the independent successor key. The releasing group history must still match. | A holder of the successor key and matching release can reset immediately. |
| Delayed, pre-authorized recovery | One pending ticket and inclusion time | Manager pre-authorized the exact successor and delay. The registration is still live. | A copy can start the timer. A live manager must observe and invalidate it on every affected chain before finalization. |

For the atomic reset extension, start with the pre-signed release when an immediate handover to the chosen backup is acceptable. Add the delay only if a real monitoring and cancellation path is available. Avoid issuing an immediate release for a successor meant to be delayed. The two signature domains are distinct.

The [timer model](Flat/Recovery/Model.lean) starts a separate clock on each network upon inclusion. A valid grant from a still-active manager and a claim by the fixed successor are both required. [The timer proofs](Flat/Recovery/Props.lean) cover early finalization, attempted restarts, retained management and conditional progress. [The veto proof](Flat/Recovery/Veto.lean) covers a successful edit overwriting the manager registration. The old ticket then cannot start or finish on any subsequent forward history of that chain. The group may contain other rows. A change to a sibling does not change the pinned registration.

[The examples](Flat/Recovery/Examples.lean) include a two-chain split. A timely veto succeeds on A, recovery completes on B, and the same veto arrives too late on B. Agreement can be restored if both resulting managers cooperate. A copied successor indistinguishable from the original might refuse. No timer establishes global agreement or guarantees that a veto is included. Delays in the test are arbitrary clock units.

## Cryptographic policy

The [observer](Flat/Policy/Model.lean) follows the actual authorization path of each registration from a trusted starting point. It records the verifier used to grant it, the predecessor's path, and the relevant possession, reset or recovery roles. A relying account checks those facts and the algorithm used for the current transaction or message. This filter can only narrow the ordinary signature verdict. It does not evaluate unrelated keys or set account spending policy.

[The proofs](Flat/Policy/Props.lean) relate the observer to the underlying execution and show evidence is present for every live row. [The compressed form](Flat/Policy/Compact.lean) needs one additional bit per credential for one fixed account and fixed policy. It combines the issuer's bit with checks of the new facts. These equations assume authenticated transitions. The bit itself is not a proof that a third party can trust. New policies need authenticated replay or a newly trusted starting point. A strict historical ban on a retired algorithm can therefore continue to reject a credential after an otherwise valid migration.

## Laptop rehearsal

[Migration](Flat/Policy/Migration.lean) keeps owner 99 and exercises three Safe identifiers on two networks. The manager rotates to a different verifier, a new laptop uses a new device verifier and different WOTS verifier, and the old group is retired. The old laptop remains usable on the lagging network until retirement arrives. After both deliveries the new transaction and message approvals count for all six pairs and the old ones fail. A separate policy test rejects a transaction for its issuing key alone or its payment verifier alone. These are concrete Lean decision tests with symbolic approvals. They do not exercise installed clients, live verifiers, actual Safe thresholds or deployment.

## Compact storage and proof cost

[Layout](Flat/Store/Layout.lean) uses one header per group with epoch, write count and a 256-bit commitment. Each row has its registration header. An edit changes a header and one row. Retirement changes only the header, and stale rows are ignored. [Refinement](Flat/Store/Refinement.lean) and [Soundness](Flat/Store/Sound.lean) relate the exact and compact models in both directions for arbitrary finite runs. The signature oracle in both models operates on compact statements. Preserving the meaning of a specific exact history additionally requires that distinct histories compared in a check have distinct headers. This applies to the issuer registration, the target history on an edit, the registration on an approval and [the manager group on reset](Flat/Store/Reset.lean). [The collision example](Flat/Store/Examples.lean) shows the wrong decision when the commitment carries no information.

The clean checker covers 389 named results, including concrete scenarios. Of these, 11 cover [social recovery](SOCIAL.md), 14 cover [linked stamps](SOLIDITY.md), 26 cover [external history](HISTORY.md), 19 cover [external policy enforcement](BOUNDARY.md), 56 cover the [combined owner](OWNER.md), 54 cover the independent groups and their use, 21 compact storage, 23 atomic reconciliation, 28 delayed recovery, 23 the policy observer, 34 Safe execution and WOTS reservations, 18 [single-leaf containment and disclosure](CONTAINMENT.md) and 19 [signing history and recovery](SIGNING.md). The other 43 cover shared foundations, comparisons and restore tests. Counts describe the size of this experiment. They do not measure verification time or the cost of a production proof.

## Research boundaries

- A backup containing the same WOTS secrets and an older log can choose an already used leaf. [Restore](Flat/Restore.lean) reproduces the choice with the existing Lean device rules. One-time signing needs a single reliable history for the lifetime of those secrets. Fresh credentials are required after losing confidence in that history. Retiring a group cannot undo two signatures already released.
- All replay guarantees concern forward canonical history. A network that never receives a change retains its previous authority. The proofs do not give finality, reachability after a permanent network partition, or truth of an RPC response.
- The combined owner checks descriptor identity. It assumes correct observation of code and dependencies, signature verification, domain separation and stable semantics for each ID. It does not certify arbitrary new verifiers or promise migration after the old algorithm fails.
- The compact model uses mathematical counters, an abstract hash and direct table lookups. Concrete hash and signature encodings, counter bounds, persistent device storage, authentication of the account policy source, gas bounds, and contract and client refinement still need their own evidence. The deployed owner does not implement these experiments.
