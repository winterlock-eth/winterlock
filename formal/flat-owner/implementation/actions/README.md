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

Walks used by the steps above: [UpdateHead](UpdateHead.lean) (head 89; `headPubAll_fwd` is progress/LiveHeadAll's `headPubEvery_fwd` with the free pointer inside memory, and `headAll_fwd` was removed in favour of `headEvery_fwd`), [UpdateAdvance](UpdateAdvance.lean)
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
| `Prepared.survivor` | Was a frame argument (`Manager.of_frame`). Now `SurvivorAfter s b`: for every state `o` alike to the entry and every post-state of either branch's writes, `Edit.Survivor s d`. [SurvivorAfter.other](../migration/MigrationSurvivor.lean) discharges it for a survivor that is a manager at entry and whose reads lie apart from the edit's writes (`SurvivorReads`: its row words, and its group head unless it shares the target's group); `SurvivorAfter.held` is the same from migration's `Holds`; `Rotation.prepare` covers a self-rotation. Open: a survivor that is the target row of an edit signed by another row. | The precondition of `_manager(survivor)` on the written storage: a survivor in the target's group (its head epoch slot is rewritten) or target row 0 (`_rootWritten`) is not carried by a frame lemma. |
| `Prepared.grant`, `Enrollment.proof`, `grant`, `possession`, `enroll` (2026-12-16) | The code-1 premises (`gate`, `builtin`, `height`, `length`, `pinned`, `pinnedCode` and the `Accepts` fact) are one premise `VerifyWalk …` for the issuer's grant and for the proposed key's possession proof (`Possession`: `walk` and `fact`). `GrantLsf` and `PossessionLsf` keep the old fields as corollaries (`GrantLsf.walk`, `PossessionLsf.possession`), without `pinnedCode`: the pinned verifier's code follows from its pinned hash (`Live.pinned_code`). `enroll` no longer takes `pinned`. The walk may use `verifyRoom` = 192 + `abiSpace` bytes above the free pointer (what a configured profile's adapter call with a 32,768-byte proof needs), so the free-pointer margins grew by 27,200 bytes (`grant` 47,200; `possession` 47,616; `enroll` 67,616; `action` 71,840) and the body's memory bound from 131,072 to 163,840 bytes (`front` now asks 84,000 gas beyond the body, `entry` 84,300; `succeeds` still asks 7,500,000). | One statement for every signature method: the built-in original leanSPHINCS (`VerifyWalk.original`) is covered now, D6 and configured profiles add instances later. Needed for a scheme migration (`Migration.migrate`). |
| `succeeds` | Conclusion is edit's new form: `Survivor s post`, `Edit.Answer s b`, then `(∃ o, Removed s b o post) ∧ lookup s post 36 = blank ∧ cdw s 324 ≠ cdw s 36` or `∃ o, Applied s b o post`. Gas bound unchanged: 7,500,000 at implementation entry. | `edit_grant`, `edit_delete`, `edit_delete_blank`, `edit_path` changed this way (see [edit](../edit/README.md#port-to-runtime-05870c16-state-of-this-folder)). |
| `body`, `action`, `opening`, `grant`, `enroll`, `place`, `possession`, `remove`, `finish` | Forward `Reaches` statements with explicit memory bounds (body: 163,840 bytes since 2026-12-16, 131,072 before) and continuations, in place of the old `Room`/`Preserves` forms. `possession` takes any issuer row in memory (it only carries the row across the calls); `place` needs no bound on the acceptance word (the fact hash or 0). | Live's framework. |
| `valid`, `allowed`, `advance`, `install`, `date`, `oneTime` | Now `valid_fwd`, `allowed_fwd`, `advance_fwd`, `install_fwd`, `date_fwd`, `oneTime_fwd`. `valid_fwd` covers every profile `_valid` accepts. | Forward walks on live's framework. |
| `statementOf_fwd`, `domain_fwd`, `plan_fwd`, `material_fwd` ([progress](../progress/)), `materialRun` ([liveness](../liveness/LivePlan.lean)) | Stack-room premise raised by 8 words (24, 32, 36, 40, 40 to 32, 40, 44, 48, 48). Weaker premises, same conclusions. `statement_fwd` keeps its statement (room 18) and is now a corollary of the new `statementWide_fwd` (room 26). | The grant's `editDigest` reaches `_statement` with 20 words below its return address; the old bounds were conservative choices. |
| `GrantDomain` | Removed with `UpdateCopyRest`, `UpdateOpeningBlank` and `UpdateOpeningLookup` (views/ no longer imports them). | The digest domain is live's `_statement` (`statement_fwd`, entry 128); `digest` uses it. |
| Other old `Update*` results | Removed with their modules (37 modules: the old encoders, `UpdateWrite*` stores, `UpdateFact*`, `UpdateValidDispatch`/`OneTime`/`Reusable`, `UpdateZero`, ...). | Their steps are now inside the walks above or in edit's backward lemmas. |

The edit statements take any [VerifyWalk](../progress/LiveVerifyWalk.lean). [VerifyWalk.d6 and VerifyWalk.table](../progress/LiveVerifyTable.lean)
supply it for the built-in D6 and a configured profile; a reset takes the same walks for its release and acceptance
(see [Resetting the book](#resetting-the-book)).

## Editing a row

[Prepared](UpdateAction.lean) requires the walk of `_verify` on the grant for the issuer's signature method
(`grant`, a [VerifyWalk](../progress/LiveVerifyWalk.lean): [GrantLsf.walk](UpdateAction.lean) for the built-in
leanSPHINCS-f with a 4,660-byte proof, [VerifyWalk.original](../progress/LiveVerifyWalk.lean) for the built-in original
leanSPHINCS with a 5,684-byte proof), the [permission check](../edit/EditPermission.lean) and a grant deadline at or
after the block's time. [Opening](UpdateOpening.lean) reads both rows through `rowAt`, with row 0
computed from the genesis key. A target from an old era or group epoch is empty, even if its underlying storage contains
a credential.

| Branch | Additional inputs | Derived result |
| --- | --- | --- |
| [Delete](UpdateRemove.lean) | Occupied target, all-zero key tuple, empty possession slice, room for the group's write count | The two encoded hashes match. The group advances, the row's words and dated slot are cleared (row 0 also marks `_rootWritten`), the target lookup is blank and the survivor differs from the target. |
| [Install a reusable key](UpdatePossession.lean) | The walk of `_verify` for the proposed key on the possession digest (`Possession`; `PossessionLsf.possession` for a 4,660-byte leanSPHINCS-f proof, `VerifyWalk.original` for a 5,684-byte original leanSPHINCS proof) | The registration binds the grant and possession facts. |
| [Install a one-time tree](UpdateEnroll.lean) | A profile `_valid` accepts (built-in or configured), empty possession slice | The credential is installed without a second verifier call. |

[Placement](UpdatePlace.lean) reads the signer's history root before writing the target, including when a key replaces
itself. The [new dated commitment](UpdateWriteDate.lean) binds that predecessor, the registration stamp and the block's
timestamp. The success proof requires both the stamp and commitment to be nonzero. [`_install`](UpdateWriteInstall.lean)
writes the row and emits the events.

[The final check](UpdateEnd.lean) executes `_manager(survivor)` on the post-write storage. `Prepared.survivor`
(`SurvivorAfter`) states that the survivor names a manager in every state the branch's writes can produce, so a
replacement that manages itself, an existing manager and a sibling in the same group are all covered. `Rotation.prepare`
discharges it for a self-rotation and [SurvivorAfter.other](../migration/MigrationSurvivor.lean) for another manager
whose reads lie apart from the writes; for a survivor that is the target row of an edit signed by another row, the
caller shows it.

For deletion, the forward proof starts with the blank bytes and obtains equal hashes. The reverse implication from equal
hashes to equal bytes still needs the [blank-key assumption](../edit/README.md#survivor-and-deletion).

## Resetting the book

[Prepared](RecoverSuccessInputs.lean) accepts a current recovery-only credential or a manager (reset's `Power`) and a proposed root whose enabled profile is built in. It requires the walk of `_verify` for the issuer's release and for the successor's acceptance (`release`, `acceptance`, each a [VerifyWalk](../progress/LiveVerifyWalk.lean)), so any signature method with a walk instance can sign; [PreparedLsf](RecoverSuccessInputs.lean) is the default path with both keys in the built-in leanSPHINCS-f at height 0 (`ReleaseLsf.walk`, `AcceptLsf.walk`, `succeeds_lsf`). The new era must fit in 64 bits and advance by 1 through 2³² inclusive over the effective era. The proposed root must have nonzero material and differ from the issuer in profile or material (reset's `Guarded`). [Release](RecoverEntryRelease.lean) and [acceptance](RecoverEntryAccept.lean) sign different roles over the plan, each with its own deadline at or after the block's time. [The final path](RecoverFinishInstall.lean) writes the era, plan hash and admission, installs the new manager, records its dated history root and [checks the manager](RecoverFinish.lean). This is cooperative recovery.

## Storage and memory conditions

The operation must leave room for the group write count to increment, keep the required storage slots separate, and produce nonzero registration hashes where checked. For a reset these are [`Prepared`](RecoverSuccessInputs.lean)'s `stamp` and `date` on the entry state: `_install` reads the plan hash before its own writes, and [`begunStamp`](RecoverSuccessInputs.lean) shows that the stamp it computes after `_begin` is `Reset.newStamp`. The proofs use the actual unaligned free pointer after each ABI encoding and carry an explicit memory bound for each callee ([`After`](../progress/LiveSpent.lean)).

These are sufficient conditions. The [inverse edit](../edit/README.md) and [inverse reset](../reset/README.md) proofs describe successful executions independently of the gas bounds above.

## Port to runtime 05870c16 (reset part)

The `Recover*` modules are rewritten for the runtime at 05870c16 on the forward framework of
[progress](../progress/): `Reaches` walks with an explicit memory bound `L`, `After L M m` for each callee, and
reset's and edit's backward lemmas (`Reset.decode`, `Reset.digest`, `Reset.planCopy`, `Reset.beginRun`,
`Edit.historyRun`, `Edit.grant`, `verifyAtRun`) applied to the constructed runs for values and memory. They cover
both signed deadlines, the era step over the effective era, packed rows, the computed genesis row 0 and the
built-in leanSPHINCS-f checked in place; `_install` is update's `install_fwd`.

Path through the bytecode (entry 233, body 109):

| Module | Result | Blocks |
| --- | --- | --- |
| [RecoverEntry](RecoverEntry.lean) | `ResetShape`, `decode` | ABI decoder 108 (signer, era, `Plan`, two `Signed` structs) |
| [RecoverEntryIssuer](RecoverEntryIssuer.lean) | `issuer` | 0682: both deadlines (88), `_current`, `rowAt(signer)`, the issuer's power (`_manager` unless rights are RECOVER) |
| [RecoverEntryGuard](RecoverEntryGuard.lean) | `oneTime`, `guard` | 06c8: era step, material, `_oneTime(next.profile)` (120), distinct key |
| [RecoverEntryDigest](RecoverEntryDigest.lean) | `encode`, `digest` | `resetDigest(role, deadline)` (97): head (89, update's `headPubAll_fwd`), encoder (127), `_statement` |
| [RecoverEntryRelease](RecoverEntryRelease.lean) | `release` | 07c8: deadline, digest role 0, slice (121), `_verify` of the issuer (122) |
| [RecoverCopy](RecoverCopy.lean) | `copy`, `root`, `rowArg` | `Plan` copy (123), the successor's root key, `next.row` (94) |
| [RecoverEntryAccept](RecoverEntryAccept.lean) | `accept` | 086d: deadline, digest role 1, slice, `_verify` of the successor |
| [RecoverFinishBegin](RecoverFinishBegin.lean) | `finishBegin` | `_begin` (187): era, plan hash, admission, two events, the root key in memory, `_install` (as a hypothesis) |
| [RecoverFinishInstall](RecoverFinishInstall.lean) | `finishInstall`, `facts` | 0881..return: copy, `historyRoot(signer)` (95), `fact(3, issuer.profile)`, `fact(4, next.profile)` (135), `_begin` with `_install` (136), `_manager(next.row)` |
| [RecoverFinish](RecoverFinish.lean) | `finish` | 08c4: `next.row` (94), `_manager` (119), return |
| [PinnedCode](PinnedCode.lean) | `keccak_empty`, `pinned_ne_empty`, `pinned_code` | Keccak-256 of empty code (kernel); a pinned built-in hash is not it, so `EXTCODEHASH` = pinned hash gives nonempty code |
| [RecoverSuccessInputs](RecoverSuccessInputs.lean) | `Common`, `Prepared`, `Prepared.verifier`, `ReleaseLsf.walk`, `AcceptLsf.walk`, `PreparedLsf.prepared`, `installedManager` | inputs; the built-in leanSPHINCS-f walks; transfer over the verifier calls; the storage after `_begin` and `_install` |
| [RecoverSuccess](RecoverSuccess.lean) | `body`, `entry`, `succeeds`, `succeeds_lsf` | body 109; entry 233 (decode, body, `STOP`); the call from PC 0; the same for `PreparedLsf` |

Changed statements and why:

| Result | Change | Why |
| --- | --- | --- |
| `Prepared` | No longer parametrized by an `ApprovalRule`. The head fields become `shape : ResetShape s`. Issuer and successor use the built-in leanSPHINCS-f: a current issuer row (`issuerGate`, `builtinCode = 1`, height 0) and an enabled successor profile (`nextGate`, `nextBuiltin`), two 4,660-byte proofs, the pinned verifier with its pinned code hash (`pinned`; its nonempty code is the theorem `Prepared.verifier`, from [`pinned_code`](PinnedCode.lean)), `Accepts` on the exact bytes `material ‖ resetHash s b role deadline ‖ proof` for both roles. The old `enabled`, `power`, `advance`, `era`, `distance`, `material`, `reusable`, `distinct` become reset's `Power` and `Guarded`. New: `releaseOpen`, `acceptOpen` (block time ≤ each signed deadline), `genesis` and `history` (the computed genesis row 0 and its nonzero dated root), `self` (the owner has code), `releaseFact`, `acceptFact`, `stamp`, `date` (nonzero hashes the contract checks), `separated` and `blank` (for `Reset.effect`). `install : Ready s b` is replaced by these. | Signed deadlines, the era step over the effective era, rows read through `rowAt` with the computed genesis row, registration hashes dated by the block's timestamp. `self` and `Prepared.verifier` carry the entry's facts over the verifier's static calls, which keep storage and nonempty code only (`Reset.Observed`). The pinned hash is neither 0 nor Keccak-256 of empty code (`keccak_empty`, computed by the kernel), so the code at the pinned address is nonempty and no separate premise is needed. |
| `succeeds` | Conclusion: `Reset.Authorized s b`, `factHash 3 issuer.profile ≠ 0`, `factHash 4 next.profile ≠ 0`, `Reset.Applied s b post`, `Reset.Effect s b post`, `Manager s post next.row`, and the result is unique. Gas bound unchanged: 7,500,000 at implementation entry. | `Reset.reset` states the two facts with `Edit.factHash` (was `releaseFact`/`acceptFact`); `Reset.Effect` (era, plan hash, admission, successor head and row) is new and follows from `Reset.effect`. |
| `body`, `entry`, `issuer`, `guard`, `release`, `accept`, `root`, `copy`, `digest`, `encode`, `finish`, `finishBegin`, `finishInstall` | Forward `Reaches` statements with explicit memory bounds (body: 131,072 bytes) and continuations, in place of the old `Room`/`Preserves` forms. `finishBegin` is `_begin` with `_install`; `finishInstall` is `_install` of the successor's root key. | Live's framework. |
| `Prepared`, `release`, `accept`, `body`, `Prepared.verifier`, `installedManager` (2026-12-16, later) | The code-1 premises of the issuer (`issuerGate`, `issuerBuiltin`, `issuerHeight`, `releaseLength`, `pinned`, the `Accepts` fact `release`) are one premise `release : VerifyWalk …` on the issuer's stored id, material and height, `resetHash s b 0 deadline`, index 0 and the release slice; the successor's (`nextBuiltin = 1`, `acceptLength`, `pinned`, `acceptance`) are `acceptance : VerifyWalk …` on `next.profile`, `next.material`, height 0, `resetHash s b 1 deadline` and the acceptance slice. The method-independent fields are `Common`, which `Prepared` and `PreparedLsf` extend. The successor's profile only has to be built in (`nextBuiltin : builtinCode ≠ 0`) with its pinned verifier's code hash (`nextPinned`), for the final `_manager` check; `Prepared.verifier` now states nonempty code for that verifier. `PreparedLsf` (fields `ReleaseLsf`, `AcceptLsf`: the old code-1 premises) gives `Prepared` (`PreparedLsf.prepared`), and `succeeds_lsf` is the old `succeeds` statement. `release` and `accept` take the walk instead of `gate`, `code1`, `height`, `len`, `hash`, `ok`; the walk may use `verifyRoom` = 192 + `abiSpace` bytes above the free pointer, so their free-pointer margin grew from 40,000 to 47,000 bytes and the body's memory bound from 131,072 to 143,360 bytes (stage bounds 61,440, 62,464, 109,568, 143,360). Gas unchanged: `body` 7,300,000, `entry` 7,360,000, `succeeds` 7,500,000. | One statement for every signature method, as update's `Prepared.grant`: the built-in original leanSPHINCS (`VerifyWalk.original`) is covered now; D6 issuers and configured profiles follow from their walk instances. |
| `Live.role` (progress, the removed LiveDigestPack) | Dropped from the actions results. | Its walk names labels (`t_36d5_c151`) that the 05870c16 certificate does not have, and no actions module uses it now. |
| Removed: `Live.Update.stamp_pre`, `Live.Update.date_pre` (were in RecoverSuccessInputs), `assign`, `rootInstall`, `finishPost`, `planCall`, `fill`, `head`, `differentKey`, `Ready.preserved`, `Ready.afterBegin`, `approval`, `approvals`, `opening`, `finishHash`, `finishLogs`, `finishAdmit`, `finishBase`, `Live.SliceFits.cap`, `Live.readAt`, `Live.initHeadRun`, `Live.sealGrant`, `Live.freshSame`, `Live.approveIssuer`, `Live.Preserves.trans`, `Live.Approval.preserved` | No counterpart. | Steps of the old walk; the new walks take them in `issuer`, `guard`, `digest`, `facts` and `finishBegin`, or reset's backward lemmas give them. `stamp_pre`/`date_pre` moved a nonzero stamp across the group-head write; edit's `installStamp` now reads the state before `_install`, so nothing needs moving. |

The digest's group head is update's `headPubAll_fwd`, so the issuer may be in any era and group, including era
1's group 0 while its head is untouched.

Open item: a reset to a successor with a configured (non-built-in) profile is not proved to succeed. It needs the
successor's table slots and adapter code carried through `_begin` and `_install` to the final `_manager` check
(`installedManager` covers built-in profiles only). The issuer's and successor's walks can come from any instance,
including [VerifyWalk.table](../progress/LiveVerifyTable.lean).
A D6 successor is excluded by reset's `Guarded` (`reusable`).
