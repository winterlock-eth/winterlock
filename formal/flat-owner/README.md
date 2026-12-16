# Flat owner candidate

**The contracts changed on 15 December 2026 and these proofs have not been redone.** Management statements now sign a deadline, dated history uses the block timestamp (`Winterlock.history.v3`), three profiles are served from code, rows are packed tighter, a member's genesis state is computed from the key in its 77-byte code and FlatMember checks the implementation against a constant hash ([D17](../../docs/decisions.md)). The bytecode results in this folder were checked against the previous FlatSafeOwner, FlatMember and FlatTransactionGuard images (main `b1ff21be`), and `check.py` will refuse the new ones until they are ported.

[The v1 permission model is frozen](FREEZE.md). Try the [local flat wallet](../../app/README.md#flat-owner-on-local-anvil) or review the [remaining work](FREEZE.md#replacement-checklist).

Start with the [Solidity candidate, wire format and measurements](SOLIDITY.md), the [owner model](OWNER.md) and [where the account enforces policy](BOUNDARY.md).
[Social recovery](SOCIAL.md) uses an optional RECOVER permission. Delayed guardian removal remains a separate experiment.
The [history experiments](HISTORY.md) compare stored commitments, authenticated events and the linked registration stamp used by the candidate.
The [Lean machine](Flat/Agile/Machine.lean) provides the integrated reference verdict.
The [design comparison](DESIGN.md) records the earlier experiments and recovery options.
The experiments build on Lean
4.35.0. Run the clean build and check every named result with `python3 check.py`.
For incremental work run these commands from this directory.

```sh
lake build
lake env lean test/axioms.lean
```

The [bytecode check](implementation/README.md) covers proxy forwarding, the compiled implementation’s control flow, static calls and selector dispatch. The [group retirement proof](implementation/retire/README.md) derives the actual EVM writes and connects them to the [storage relation](storage/README.md). It derives both manager checks, allocator bounds and the verifier response. For a represented reusable issuer and matching target epoch it proves the exact verifier target and payload, including the retirement digest. It checks the profile code hashes and derives the manager invariant for reachable model states. The [operation paths](implementation/operations/README.md) establish storage preservation for the 21 read-only methods and the order of selected checks and writes for the four mutators. For the exact leanSphincs-f adapter and verifier at ordinary addresses, the retirement proof reaches reference acceptance. The model step still needs storage, registration, environment and history premises, plus profile-specific verifier bindings. The [edit proof](implementation/edit/README.md) derives permission checks and connects non-deletion edits to the six stored fields, including rotation and delegation restrictions. It binds the grant and optional possession calls to their keys and canonical digests. For leanSphincs-f, reference acceptance follows under the [key and code premises](implementation/edit/README.md#what-the-verifier-checked). For installations, Lean checks the registration stamp and group update. [Local slot separation](implementation/edit/README.md#registration-and-live-lookup) gives the live row and unchanged sibling lookups. The [survivor proof](implementation/edit/README.md#survivor-and-deletion) checks the named manager after every edit and proves deletion clears the target. Ruling out self-deletion uses a second-preimage premise for the blank key encoding. The [edit refinement](implementation/edit/README.md#from-a-call-to-a-model-step) constructs the Agile step, proves the new storage relation for the read set and relates live stamps to the reference journal under explicit premises.

[Configuration](implementation/configure/README.md) proves the signed catalog change, including the requirement that a surviving manager cannot rely on the profile just retired. [Reset](implementation/reset/README.md) checks both authorizations against the old catalog and establishes the fresh book and manager under storage and environment premises. [Both Safe signature methods](implementation/signature/README.md) now reach counted approvals under explicit storage, profile and verifier premises. Lean checks the digest, nonce response and permissions and proves when two WOTS calls select the same index. The [D6 proof](implementation/d6/README.md) follows the deployed adapter and verifier to the reference WOTS root for that exact leaf. The [signed history proof](implementation/history/README.md) traces this tree to its reusable issuer and the original manager. The [combined theorem](implementation/refinement/README.md) covers all 25 selectors through the member proxy and carries the live-key height bound from initialization across each successful call under explicit conditions. The [storage history proof](implementation/generations/README.md) carries the generation and profile registration facts for the selected reads. The [creation theorem](implementation/creation/README.md) establishes initial storage and proxy byte identity for successful zero-value creations under the selected image and local layout assumptions. [Forward execution](implementation/liveness/README.md) covers all four mutations, both signature methods and `planHash()` with explicit gas, input and callee conditions. The [combined verifier proof](implementation/reference/README.md) specializes the implementation and proxy results to leanSphincs-f and WOTS D6. [Constructor execution](implementation/construction/README.md) gives sufficient conditions for installation with 57,287 gas at frame entry (at most 41,887 for the constructor and 15,400 for the code deposit) on the covered forks.
[Model](Flat/Model.lean), [Props](Flat/Props.lean), [Authority](Flat/Authority.lean)
and [Payments](Flat/Payments.lean) describe independent rows. [Example](Flat/Example.lean)
shows why revoking one row leaves a WOTS root it issued active.

## The contract of 15 December in the abstract model

Six modules describe the behaviour added at `05870c16` ([D17](../../docs/decisions.md)). They add to the model: no earlier definition or result changed. The bytecode results are still those of the previous runtime.

- **Signed deadlines.** [Deadline](Flat/Agile/Deadline.lean) runs the Agile step only when the block time is at or before every deadline the call carries (`current_iff`). Otherwise the call reverts and the state is unchanged (`expired`, `unchanged`). A reset's release and acceptance carry separate deadlines. The signature oracle checks each management statement with its own deadline, so the deadline-free safety results carry over: `retained`, `permanent`, `issuer_active`, `possession_required`, `limited`, `group_retired` and `reset_retired`. Safe approvals have no deadline and are decided exactly as before (`approvals`, `vote_sound`, `strict_vote`). If a key signed a statement only with deadline D, any call that lands with it has block time at most D, whatever deadline the submitter claims (`configure_until`, `edit_until`, `release_until`, `accept_until`). The clock is the executing block's timestamp. Nothing assumes it increases, except `stays_expired`, which takes the explicit hypothesis `Clocked`: block times on one chain never decrease, and may repeat. [Examples](Flat/Agile/DeadlineExamples.lean) land a group retirement at and before its deadline, refuse it one second later and refuse a proof whose signed deadline differs from the claimed one.
- **History dated by block time.** [Dated](Flat/External/Dated.lean) records the block time with each emitted link. The dated root binds its path, including the times: replaying the same links at other times gives another root unless the date hash fails on the two openings, by a collision or a zero root (`binding`, `retimed`). The root the owner maintains at a live approval's row opens to an actual dated path of the journal (`checked`). An installation's time is at most every deadline its call signed (`within_deadline`). Under `Clocked` the journal and every dated path run back in time (`newest_first`, `chain_sorted`). Without it the order still comes from the hash chain alone.
- **Computed genesis.** [Genesis](Flat/Store/Genesis.lean) reads era 1's plan hash, group 0's head, row 0, its dated root and the genesis profile's admission from the key in the member's code until a write stores them. After any sequence of calls from creation every read equals the read of a storage where creation stored the genesis as the previous code did (`computed`, `genesis`). The premises are a creation time in 1 … 2⁶⁴ − 1, which is when the stored `uint64` time is nonzero, and that each reset raises the era, as the contract checks. Dated roots agree on live rows. After a reset that never rewrote row 0 the computed root is zero, where stored storage would have kept the old one, so read the root only for a live row, as the contract documents. Storage with a zero creation time has no genesis (`no_genesis`). The key is the word after the 45-byte proxy in 77-byte code. Code of any other length has none (`member_material`, `other_code`).
- **Built-in profiles and delegated code.** [Builtin](Flat/Agile/Builtin.lean) serves leanSPHINCS-f, the original leanSPHINCS and D6 from constants. One is present exactly when its pinned verifier's code hash matches, whatever the table holds and whatever is at the adapter (`builtin_present`, `builtin_ignores_adapter`). The table never stores one (`table_never_builtin`). Configured profiles keep the earlier rule (`configured_present`). For a configured profile, adapter or verifier code that begins with 0xef, the EIP-7702 delegation prefix, is refused, and so is an adapter address without code (`delegated_adapter`, `delegated_dependency`, `missing_adapter`). `agile_present` instantiates the Agile machine's presence observation with this rule, so every Agile result applies to built-in profiles too (`agile_builtin`). `builtin_not_delegated` needs a binding premise for the single pinned hash and pinned code that does not begin with 0xef, as EIP-3541 guarantees for contract code.
- **Safe version gate.** [Version](Flat/Safe/Version.lean) models the three words the gate reads from the caller's `VERSION()`. A short string starting with 0., 1.0., 1.1., 1.2. or 1.3. is refused (`refuses_old`), every other short string passes (`accepts_new`), and a failed call or another encoding is refused (`malformed`). Safe 1.4.0, 1.4.1 and 1.5.0 pass; 0.1.0 and 1.0.0 to 1.3.0 do not (`versions`). The legacy entry therefore gives no approval to a caller reporting an old version, whatever the data (`pre14_refused`). The caller chooses its own answer: the gate excludes Safes that report an old version, nothing more.

## Safe and WOTS

[Signing and recovery](SIGNING.md) explains why an honest relayer and accurate Safe nonce cannot establish that a restored tree is safe to use. It covers the browser validation boundary, continuous signing histories, fresh instances and identical retries.

[Compromise of one WOTS leaf](CONTAINMENT.md) uses the integrated flat approval rule to check row replacement, retirement, reset, spent nonces and co-signers. It also explains the limits of the D6 disclosure result.

[Safe execution and WOTS reservations](SAFE.md) explains the signing and execution models, including copied clients, retries and the required trust boundary.

## Two-operation handover

[Handover](Flat/Local/Handover.lean) establishes convergence with an ordinary
appointment and group retirements. [Tests](Flat/Local/HandoverTests.lean)
include uneven epochs and an interrupted transition. [Lifetime](Flat/Local/Lifetime.lean)
covers repeated key and algorithm rotation. [Validity](Flat/Local/Validity.lean)
covers the one-time signing restrictions. [Store](Flat/Store/Model.lean)
and [its proofs](Flat/Store/Sound.lean) relate a compact layout to the exact model.

## Optional atomic reconciliation

[Model](Flat/Reconcile/Model.lean) adds one exceptional operation to the
independent groups below. Imagine a single owner address with manager B on
chain 1 and C on chain 2. B and C each approve the same successor plan D
locally. D separately accepts each chain's statement. No chain needs a proof
of the other chain's state, and neither waits for the other to execute.

**This experiment resets every credential group.** After a successful reset
the only credential is the new manager. Device grants, WOTS roots and other
managers and recovery credentials disappear, including grants made after consent outside the
releasing group. Re-enrol devices to resume signing. Ordinary edits still
operate on independent groups. A reset is intentionally stronger than rotation.

Both signatures bind the owner, chain, prior reset plan, issuing group and row,
exact current history of that group, and successor plan. The successor specifies
a higher reset height, group, row, verifier and public key. Ordinary signatures
bind the complete plan, including the key. Only resets advance the height.
The plan must differ in key from the local releasing credential. The check cannot
establish that a secret is new, uncompromised or distinct from every prior key.

### Results

[Props](Flat/Reconcile/Props.lean) establishes the following statements.

| Question | Lean result |
|---|---|
| Can two different branches converge? | `install` gives sufficient local conditions. `converge` gives identical plans and books after both install the same plan. Registration histories remain chain-specific. |
| Can one approval be used on another chain? | `authorized` requires a local manager or recovery credential and the successor. `local_consent` rejects a statement on any other chain. A manager controlling both chains can sign separately for each. |
| What survives? | `sole_registration` leaves only the designated manager. `manager_survives` preserves a manager through subsequent operations. |
| Can old requests return? | `stale_edit`, `stale_reset` and `stale_signature` reject earlier domains after any forward history of edits and resets. This assumes signatures bind their domains. |
| Can D continue? | `continue_together` gives identical outcomes for the same subsequent edits with the same verification facts. Account approvals remain chain-specific. |

[Examples](Flat/Reconcile/Examples.lean) uses explicit lists of symbolic approvals.
It starts with two different rotations from A, installs D, then registers the
same device on both networks. It also checks partial delivery, a missing successor
signature, a second reset from unequal heights, and conflicting successors.

### Finite reset eras

[Bounded](Flat/Reconcile/Bounded.lean) adds the contract's era limits to the
natural-number model. Each reset advances by 1 through 2³². From era 1,
reaching 2⁶⁴ − 1 takes at least 2³² successful resets, even with arbitrary
ordinary edits in between (`height_bound`, `exhaustion`). At that final era,
no further reset can succeed (`terminal`).

Two chains can choose a shared next era in one reset each exactly when the
larger era can increase and their gap is less than 2³² (`common_iff`). Choose
one above the larger era. For example, eras 2 and 7 can both reach 8.
`Bounded.converge` requires the full plan to match and both chains to
authorize their own transitions. Agreement on an era alone is insufficient.

### Recovery boundary

- **Lost manager.** [Loss](Flat/Reconcile/Loss.lean) proves that, with no usable
  management authorizations or release signatures from any manager or recovery credential, no
  sequence of remaining ordinary edits can enable reconciliation under that
  evidence. A previously signed release, a second reachable manager or an
  independent recovery mechanism changes the premise.
- **Copy or compromise.** The same signature evidence gives the same decision.
  In the competing-successor example, either locally authorized reset can win.
  After one executes, the other's old consent is stale. An unauthorized party
  controlling the local manager key and its chosen successor can therefore
  prevent the intended reconciliation there.
- **Partial delivery.** A chain that has not accepted the reset keeps its old
  authority. Nothing enforces agreement on D across chains or detects a split
  automatically. The convergence theorem is conditional on both choosing D.
- **Scope.** These are model proofs over abstract signature verification.
  Canonical history rollback, implementation of the reset domain, hash encoding,
  real key storage, user consent screens and availability are outside the model.
  The [registration proof](Flat/Reconcile/Registration.lean) also shows why an overwritten issuer or payment row cannot return with its old stamp.

## Direction B with independent groups

[Model](Flat/Local/Model.lean) replaces the global edit counter with a map from
group IDs to an epoch and the ordered writes since the group's last retirement.
A credential is located by group and local row ID. No index carries inherent
authority. The initial manager has the same representation as other credentials.

- A normal edit names the **exact prior state** of the target group, including
  its epoch. A different history with the same number of writes fails the check.
- The issuer names its own group, row and registration. The registration is
  the group history up to and including the write installing that credential.
  Later edits to siblings leave it valid. Payment and message checks also bind
  the account and chain. The verifier interface must bind the registration.
- A retirement signs the target group and its current epoch. It intentionally
  clears *all* writes in that epoch, including ones missing from the manager's
  view. It requires a manager in a different group. The resulting group is empty
  at the next epoch. Other groups keep their histories.

### What changed in the two-chain example

[Networks](Flat/Local/Networks.lean) replays the earlier failure below.
Chain A has the laptop and one WOTS root. Chain B also has the second root.
Both accept the same retirement, reject the old registration and accept the same
replacement. The delayed second root cannot reappear. A third, unrelated group
can be edited independently.

[Replay](Flat/Local/Replay.lean) proves three more general results.

1. `commute` gives the same whole book in either order for two operations that
   both succeed initially, write distinct groups and leave one another's issuer
   groups alone.
2. `replay_retirement` permits the same retirement wherever the issuer registration
   and target epoch agree, even with divergent contents.
3. `replace_after_retirement` proves that after both retirements the same replacement
   works on both chains if its issuer registration agrees. Only the targeted group
   is guaranteed to converge. A chain awaiting delivery still uses the old state.

[Safety](Flat/Local/Safety.lean) proves manager preservation and rejection of
replayed packets across subsequent edits and retirements. [Limits](Flat/Local/Limits.lean)
proves that non-managers cannot expand permissions beyond an original credential
in the same group. A retired issuer's old registration cannot authorize a change
to another group either.

### Limits of the counter-free model

A restored manager can still sign two different writes against the same prior
state. The two chains can accept different first writes. An ordinary follow-up
for one branch fails on the other. The retirement rule allows the common manager
to clear both. If the manager has already rotated on one chain, the old manager's
packet fails there. Operations within one group still require ordering.

The compact model makes explicit which comparisons need a collision assumption.
Concrete digest encoding, gas bounds, automatic delivery, key recovery and
Solidity implementation remain outside the proof. A device tracking management decisions across groups would need
to identify the group and expected prior state for each decision.
A copied WOTS secret and rolled-back use log still have the problem shown below.

The independent-group variant has 54 named results including concrete scenarios. Run the commands above to build this variant and the earlier baselines.

## Direction B with a global edit counter (comparison only)

[Groups](Flat/Groups.lean) adds a group number and a version (epoch) to that model.
All edits still use a single ordered counter. A restricted issuer must keep the new
credential in its own group. To retire a whole group, a manager in another group
signs the owner, manager identity and generation, target group and expected epoch.
The experiment deliberately lets this operation bypass the edit counter so that
it can reach a lagging chain. It removes the group's live rows and advances its
epoch. This is a logical description of state, with no EVM storage or cost claim.

- `invariant` preserves an authorized manager, valid credential formats and generation
  bounds. The user could still lose the physical manager key.
- `old_approval`, `stale_edit` and `stale_cut` rule out the retired version on
  every subsequent state of that history. `other_group` preserves unrelated approvals.
  A manager can explicitly authorize a key again under a fresh version.
- `deliver_elsewhere` establishes applicability of the same retirement when the
  manager registration, manager group and target epoch agree. Delivery, finality and
  identical histories are outside that result. Rolling back canonical chain state
  to before retirement also rolls back the guarantee.

### Where replay stopped with a global counter

[Networks](Flat/Networks.lean) has a kernel-checked example with no backup involved.
Both chains see edit 1 (laptop) and edit 2 (first WOTS root). Only chain B sees edit
3 (second WOTS root) before the group retirement.

| Event | Chain A | Chain B |
|---|---|---|
| Retirement delivered to A | Group disabled, counter 2 | Group live, counter 3 |
| Same retirement delivered to B | Group disabled, counter 2 | Group disabled, counter 3 |
| Delayed edit 3 on A | Retired epoch, refused | Already applied before retirement |
| Replacement at edit 4 | Wrong number, refused | Accepted |

This is a failure of replaying the same signed sequence. It does not show that
every possible recovery procedure fails. The independent-group model above changes this ordering rule.

## Copies and rollback

[Restore](Flat/Restore.lean) imports the existing device specifications directly.
For a single WOTS tree at nonce 10, a continuous log selects leaves 0 and 1 for
digests 123 and 456. Starting twice from the same empty snapshot selects leaf 0
both times. For the manager, one log refuses a different digest at edit 1 while
two independent pre-edit snapshots can each authorize one. Equal edit numbers and
group epochs on the two networks therefore do not establish equal keys.

These are decision traces with the same secrets assumed available. The network
examples assume signatures verify. The digest labels stand for distinct requests,
without proving an encoding or connecting these decision traces to actual keys.
No browser, relayer, stale-log detection, on-chain scan, real signing or attack
on a deployed client is modelled. The group theorems use abstract verifier answers
and assume the implementation binds signatures to the named domain. A copied
secret can produce fresh signatures wherever the same key remains authorized.
