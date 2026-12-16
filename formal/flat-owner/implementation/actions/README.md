# Successful edits and resets

[Update.succeeds](UpdateSuccess.lean) and [Recover.succeeds](RecoverSuccess.lean) construct a successful execution from PC zero of the pinned implementation and prove that every execution has that outcome. **7,500,000 gas at implementation entry** suffices for either method. This conservative bound includes up to two 3,000,000-gas verifier calls. Transaction and proxy overhead are separate.

Both proofs start with a fresh writable frame, zero value, a covered fork and the correct selector. They require a complete ABI head, bounded numeric fields, calldata shorter than 2^64 bytes and two [in-bounds proof slices](RecoverEntry.lean) of at most 32,768 bytes each. A verifier used by a branch must give the [specified positive reply](../progress/LiveAnswer.lean) to the exact input within its stipend. The two calls use the original storage. The proof carries the issuer's key, pointer and stamp through both calls.

## Port to runtime 05870c16 (edit part)

The `Update*` modules are rewritten for the runtime at 05870c16 on the forward framework of
[progress](../progress/): `Reaches` walks with an explicit memory bound `L`, `After L M m` for each callee, and
edit's backward lemmas (`Edit.copy`, `Edit.advance`, `Edit.installRun`, `Edit.historyRun`, `factRun`,
`verifyAtRun`, `Edit.edit_digest_bytes`) applied to the constructed runs for values and memory. They cover the
signed deadlines, packed rows, the status word, the computed genesis row 0, `_rootWritten` and built-in profiles
checked in place.

Path through the bytecode (body entry 87):

| Module | Result | Blocks |
| --- | --- | --- |
| [UpdateEntry](UpdateEntry.lean) | `decode`, `front`, `entry` | dispatch, ABI decoder 86 (signer, target, `next`, `Signed`, possession, survivor) |
| [UpdateOpening](UpdateOpening.lean) | `opening` | 108a: grant deadline (88), `_current` (168), `rowAt(signer)`, `rowAt(target)` |
| [UpdateOpeningAllowed](UpdateOpeningAllowed.lean) | `allowed_fwd` | `_allowed` (169) |
| [UpdateEntryGrant](UpdateEntryGrant.lean) | `grant` | 10c9: deadline, `editDigest(…, 0, deadline)` (80), slice (121), `_verify` (122) |
| [UpdateEntryDigest](UpdateEntryDigest.lean) | `digest`, `join17_fwd` | 80 and join 17: head (89), body encoder (129), `_statement` (128) |
| [UpdateDelete](UpdateDelete.lean) | `deleteGuard`, `copy`, `deleteEvent_fwd` | 10fa..11c3 (blank key, both hashes), key copy 132, event 12ad |
| [UpdateRemove](UpdateRemove.lean) | `clear`, `remove` | 11c3..join 23: copy, `_advance` (133), five row words, dated slot, `_rootWritten`, event |
| [UpdateValid](UpdateValid.lean) | `valid_fwd`, `oneTime_fwd` | `_valid(next)` (171), `_oneTime` (120) |
| [UpdatePossession](UpdatePossession.lean) | `possession` | 1324..join 22: copy, `editDigest(…, 1, deadline)`, `_verify` of `next`, `fact(2, profile)` |
| [UpdatePlace](UpdatePlace.lean) | `place` | join 22: copy, `historyRoot(signer)` (95), `fact(1, issuer.profile)`, `_install` (136) |
| [UpdateEnroll](UpdateEnroll.lean) | `enroll` | 1300..join 23: `_valid`, height (145), possession or empty slice, join 22 |
| [UpdateEnd](UpdateEnd.lean) | `finish` | join 23: `_manager(survivor)` (119), return |
| [UpdateAction](UpdateAction.lean) | `action` | 10f1: branch on `next.profile`, either arm, join 23 |
| [UpdateSuccess](UpdateSuccess.lean) | `body`, `succeeds` | 108a to the return; the call from PC 0 |

Walks used by the steps above: [UpdateHead](UpdateHead.lean) (head 89), [UpdateAdvance](UpdateAdvance.lean)
(`_advance` 133), [UpdateWriteContext](UpdateWriteContext.lean), [UpdateWriteKey](UpdateWriteKey.lean),
[UpdateWriteEvents](UpdateWriteEvents.lean), [UpdateWriteInstall](UpdateWriteInstall.lean) (`_install` 136),
[UpdateWriteDate](UpdateWriteDate.lean) (dated hash 175), [UpdateHistory](UpdateHistory.lean) (`historyRoot` 95),
[UpdateEncoding](UpdateEncoding.lean) (key and body encoders 197, 129).

Changed statements and why:

| Result | Change | Why |
| --- | --- | --- |
| `Prepared` | No longer parametrized by an `ApprovalRule`. The issuer is a current row (`Gate`) whose key is the built-in leanSPHINCS-f (`builtinCode = 1`) at height 0 with a 4,660-byte grant proof; its pinned verifier has its pinned code hash (`pinned`) and nonempty code (`pinnedCode`) and `Accepts` the exact bytes `material ‖ editHash s b 0 deadline ‖ proof`. New: `now` (block time ≤ the grant's deadline), `genesis` (`GenesisHashes`, the computed row 0), `self` (the owner has code). The old head fields (`head`, `first`, `second`, `limit`, `target`, `hint`) are `shape : EditShape s`. | Signed deadlines; rows read through `rowAt` with the computed genesis row; live's `_verify` walk covers the built-in leanSPHINCS-f. `self` and `pinnedCode` carry the entry's facts over the verifier's static call, which keeps storage and nonempty code only (`Edit.Alike`). |
| `Removal` | `blank` is `Edit.editKeyBytes s = List.replicate 192 0`; `inc` (room for the group's write count) is new. | Edit's `Removed` and `_advance` state these. |
| `Enrollment` | `ValidEnrollment s b 68` for any profile `_valid` accepts (built-in or configured), with `pinnedNext`: if `next.profile` is built in, its dependency has code; `proof`: a reusable key is the built-in leanSPHINCS-f with a possession proof (`PossessionLsf`), a one-time tree (any accepted profile) has an empty slice; `history`, `grantFact`, `stamp`, `date` are the nonzero hashes `_install` requires (`installStamp`, `dateHash` of the block's timestamp); `inc`, `apart` as `install_fwd`. | New registration hashes (history v3, dated by `block.timestamp`). `pinnedNext` carries `ValidEnrollment` over the grant's verifier call (`validEnrollment_alike`; a configured profile's adapter is `Plain`, so its code is nonempty and kept). Possession through a configured adapter is not covered (open item). |
| `Prepared.survivor` | Was a frame argument (`Manager.of_frame`). Now `SurvivorAfter s b`: for every state `o` alike to the entry and every post-state of either branch's writes, `Edit.Survivor s d`. | The precondition of `_manager(survivor)` on the written storage: a survivor in the target's group (its head epoch slot is rewritten) or target row 0 (`_rootWritten`) is not carried by a frame lemma. |
| `succeeds` | Conclusion is edit's new form: `Survivor s post`, `Edit.Answer s b`, then `(∃ o, Removed s b o post) ∧ lookup s post 36 = blank ∧ cdw s 324 ≠ cdw s 36` or `∃ o, Applied s b o post`. Gas bound unchanged: 7,500,000 at implementation entry. | `edit_grant`, `edit_delete`, `edit_delete_blank`, `edit_path` changed this way (see [edit](../edit/README.md#port-to-runtime-05870c16-state-of-this-folder)). |
| `body`, `action`, `opening`, `grant`, `enroll`, `place`, `possession`, `remove`, `finish` | Forward `Reaches` statements with explicit memory bounds (body: 131,072 bytes) and continuations, in place of the old `Room`/`Preserves` forms. `possession` takes any issuer row in memory (it only carries the row across the calls); `place` needs no bound on the acceptance word (the fact hash or 0). | Live's framework. |
| `valid`, `allowed`, `advance`, `install`, `date`, `oneTime` | Now `valid_fwd`, `allowed_fwd`, `advance_fwd`, `install_fwd`, `date_fwd`, `oneTime_fwd`. `valid_fwd` covers every profile `_valid` accepts. | Forward walks on live's framework. |
| `statementOf_fwd`, `domain_fwd`, `plan_fwd`, `material_fwd` ([progress](../progress/)), `materialRun` ([liveness](../liveness/LivePlan.lean)) | Stack-room premise raised by 8 words (24, 32, 36, 40, 40 to 32, 40, 44, 48, 48). Weaker premises, same conclusions. `statement_fwd` keeps its statement (room 18) and is now a corollary of the new `statementWide_fwd` (room 26). | The grant's `editDigest` reaches `_statement` with 20 words below its return address; the old bounds were conservative choices. |
| `GrantDomain` | No longer built (kept on disk with `UpdateCopyRest`, `UpdateOpeningBlank` and `UpdateOpeningLookup` until views/, which imports them, is ported). | The digest domain is live's `_statement` (`statement_fwd`, entry 128); `digest` uses it. |
| Other old `Update*` results | Removed with their modules (33 modules: the old encoders, `UpdateWrite*` stores, `UpdateFact*`, `UpdateValidDispatch`/`OneTime`/`Reusable`, `UpdateZero`, ...). | Their steps are now inside the walks above or in edit's backward lemmas. |

Open items: an issuer whose key is not the built-in leanSPHINCS-f (D6 one-time keys and configured profiles,
which need a `_verify` walk for those profiles in progress); a reusable proposed key with a configured profile
(possession through its adapter).

## Editing a row

[Prepared](UpdateAction.lean) requires a current issuer (`Gate`) whose key is the built-in leanSPHINCS-f at height 0,
the [permission check](../edit/EditPermission.lean), a grant deadline at or after the block's time and a pinned verifier
that accepts the grant proof on the exact input. [Opening](UpdateOpening.lean) reads both rows through `rowAt`, with row 0
computed from the genesis key. A target from an old era or group epoch is empty, even if its underlying storage contains
a credential.

| Branch | Additional inputs | Derived result |
| --- | --- | --- |
| [Delete](UpdateRemove.lean) | Occupied target, all-zero key tuple, empty possession slice, room for the group's write count | The two encoded hashes match. The group advances, the row's words and dated slot are cleared (row 0 also marks `_rootWritten`), the target lookup is blank and the survivor differs from the target. |
| [Install a reusable key](UpdatePossession.lean) | The proposed key is the built-in leanSPHINCS-f with a 4,660-byte possession proof the pinned verifier accepts on the possession digest | The registration binds the grant and possession facts. |
| [Install a one-time tree](UpdateEnroll.lean) | A profile `_valid` accepts (built-in or configured), empty possession slice | The credential is installed without a second verifier call. |

[Placement](UpdatePlace.lean) reads the signer's history root before writing the target, including when a key replaces
itself. The [new dated commitment](UpdateWriteDate.lean) binds that predecessor, the registration stamp and the block's
timestamp. The success proof requires both the stamp and commitment to be nonzero. [`_install`](UpdateWriteInstall.lean)
writes the row and emits the events.

[The final check](UpdateEnd.lean) executes `_manager(survivor)` on the post-write storage. `Prepared.survivor`
(`SurvivorAfter`) states that the survivor names a manager in every state the branch's writes can produce, so a
replacement that manages itself, an existing manager and a sibling in the same group are all covered.

For deletion, the forward proof starts with the blank bytes and obtains equal hashes. The reverse implication from equal
hashes to equal bytes still needs the [blank-key assumption](../edit/README.md#survivor-and-deletion).

## Resetting the book

[Prepared](RecoverSuccessInputs.lean) accepts a current recovery-only credential or a manager. The new era must fit in 64 bits and advance by 1 through 2³² inclusive. The proposed root must use a reusable, enabled profile, have nonzero material and differ from the issuer in profile or material. [Release](RecoverEntryRelease.lean) and [acceptance](RecoverEntryAccept.lean) sign different roles over the plan. [The final path](RecoverFinish.lean) writes the era, plan hash and admission, installs the new manager, records its dated history root and checks the manager. This is cooperative recovery.

## Storage and memory conditions

The operation must leave room for the group write count to increment, keep the required storage slots separate, and produce nonzero registration hashes where checked. [`stamp_pre` and `date_pre`](RecoverSuccessInputs.lean) reduce the two nonzero checks to the initial words and the execution block number when the group update cannot alias the plan hash. The proofs use the actual unaligned free pointer after each ABI encoding. A shared [memory bound](../progress/LiveMemory.lean) covers a word write adding at most 21 words in the first 80 KiB.

These are sufficient conditions. The [inverse edit](../edit/README.md) and [inverse reset](../reset/README.md) proofs describe successful executions independently of the gas bounds above.

## Port status for 05870c16 (reset part)

The `Recover*` modules are not ported to 05870c16 yet. They import the forward-execution helpers of [progress](../progress/), [construction](../construction/), [catalog](../catalog/) and the `Update*` modules, which are not ported, and they still use reset names that changed:

* `ResetRoot` and `ResetInstall` are gone. The successor's root key in memory is [`root`/`RootAt`](../reset/ResetCopy.lean); `_begin` through `_install` is [`beginRun`](../reset/ResetBegin.lean), which uses edit's `installRun`.
* [`Authorized`](../reset/ResetPath.lean) carries both signed deadlines (`releaseOpen`, `acceptOpen`), `Power` over `rowView` and `Guarded` (era step over the effective era). `Released`/`Consented` are `VerifiedAt`-based; the acceptance check is stated on a state with the entry's storage and nonempty code.
* `resetHash s b role deadline` includes the role's deadline; the plan copy is [`planCopy`](../reset/ResetCopy.lean) and the history root read is edit's [`historyRun`](../edit/EditHistoryRoot.lean).

A forward proof must also supply both deadlines at or after the block's time, as the inverse proofs now require.
