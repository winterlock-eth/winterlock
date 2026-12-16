# What a successful edit permits, stores and emits

The [entry theorems](EditProof.lean) start at PC 0 of the pinned implementation, with a fresh frame, a covered fork, the compiled edit selector and a successful execution. Lean derives all internal allocator bounds from that frame. The proof derives the old row contents from storage and verifies that the key copy survives until the writer reads it.

[Permissions](EditPermission.lean) checks every successful edit, including deletion, against the issuer and target as they appeared in storage at entry. [Grant authorization](EditAuthorization.lean) covers deletion too. A successful edit requires a current issuer and a positive response from the adapter registered for its key. The adapter receives the exact grant digest and proof. Installation adds a second check when the proposed key is reusable.

The following results concern a **nonzero proposed profile**.

| Theorem | Conclusion |
|---|---|
| `edit_rotation` | Replacing the signer's own row requires ROTATE and preserves its mask and account scope. This applies to managers too. |
| `edit_delegation` | A non-manager installing another row needs ISSUE and TX. The target must be in the same group with a zero stamp. The stored key has a one-time profile, height 1–64, TX alone and a nonzero scope matching the issuer's scope if restricted. The possession slice is empty. |
| `edit_path` | Validation and the final copy use the tuple at byte 68. The grant and optional possession checks use the corresponding decoded slices and digest results. |
| `edit_proofs` | The exact profile, key, digest and proof reach each required adapter. Each proof is at most 32,768 bytes. A reusable profile requires a positive response for both grant and possession. A one-time profile requires a positive grant response and an empty possession slice. |
| `edit_credential` | The [storage codec](../../storage/Layout.lean) reads all six submitted words from the final row. The credential is valid, its kind agrees with the profile at entry and a manager is reusable and unscoped. |
| `edit_live` | Under local slot separation, the updated target resolves to the submitted key with its exact nonzero registration stamp, era and epoch. The group digest and write count advance. The epoch stays fixed. |

## Port to runtime 05870c16 (state of this folder)

The proofs below the entry theorems were rewritten for the runtime at 05870c16: `edit(signer, target, next,
Signed grant, possession, survivor)` with `Signed{uint64 deadline; bytes proof}`, statements ending with the
deadline, packed rows (five words, profile ID in word 4 only when the built-in code is zero), the status word,
history dated by `block.timestamp` (`Winterlock.history.v3`), `_rootWritten` for the first write of row 0, and
built-in profiles checked in place. Checked with `--only edit`; the axiom check allows Classical.choice,
Quot.sound and propext only.

Path through the bytecode (body entry 87): `untilGrant` (deadline, `_current`, both `rowAt`s, `_allowed`,
grant digest) → `untilBranch` (grant `_verify`) → removing branch `deletePath` or installing branch
`untilJoin` (`_valid`, height, possession check) and `installPath` (copy, `historyRoot(signer)`,
`fact(1, issuer.profile)`, `_install` = `installRun`) → `finishManager` (`_manager(survivor)`). `reach`
composes them; `edit_reach` starts from PC 0.

Changed statements and why:

| Result | Change | Why |
|---|---|---|
| `edit_permission` | `Allowed s b` now over `rowView` (`lookup s b off := rowView s b (cdw s off)`); same fields. | Rows are read through `rowAt`, which includes the computed genesis row 0. |
| `edit_grant` | Was the answer for `issuerKey`/slice 260. Now `time ≤ grantDeadline s ∧ grantDeadline s < 2^64 ∧ Answer s b`; `Answer` is a `VerifiedAt` over `editHash s b 0 (grantDeadline s)` with the grant's proof slice. | Signed grant with deadline; the statement ends with the deadline (`Expired` check). |
| `edit_path` | Was `∃ checked, … ∧ Answer … ∧ Possession s b ∧ Applied s b d`. Now `∃ o, Applied s b o d`; `Applied` bundles `ValidEnrollment` (at an `Alike` state), height < 256, the possession/empty-slice split, `Fits`, the issuer fact, and `Installed s o d …` (head update, five row words, `_rootWritten`, dated root, both events, code kept). | `_install` reads head and plan after the verifier calls; Blanc's static-call frame keeps storage and nonempty code only, so `o` is stated with `Alike o b` (as reset's `Consented`). |
| `edit_delete` | `∃ o, Removed s b o d`: occupied target, empty possession slice, `Fits`, blank-key hash, `Advanced s o`, `RowWords … (fun _ => 0) 0 0 0`, `DateClear`, `RootMark`, logs. The blank lookup, survivor ≠ target and the MANAGE clause moved to `edit_delete_blank` (no slot separation, as before). | New store order (row, dated slot, `_rootWritten`): the era word is zero whatever slots coincide, and `_rootWritten` turns the computed genesis row off. |
| `edit_delete_logs` | unchanged: `d.logs = b.logs ++ [deletedLog s]`. | — |
| `edit_install_logs` | `∃ o c, Alike o b ∧ d.logs = b.logs ++ installLogs s c … (headOf s o …) issuer.stamp (factHash 1 issuer.id) (acceptance s)`. | Stamp now binds the context of the advanced head and the plan read by `_install`. |
| `edit_install_facts` | Over `lookup s b 4` and `Possession s b`; `acceptance s` is `factHash 2 profile` for height 0, else 0. | Built-in profiles; `oneTimeByte` gone. |
| `edit_survivor` | `Survivor s d := Manager s d (toB256 (cdw s 324))` (retire's `Manager`: rights bit 0 of `rowAt` and `Active`). | `_manager` is shared with retire; same content as reset's `final_manager`. |
| `edit_head` | `HeadEffect s b d`: slot 0 changes only by `_rootWritten` for row 0 (`markedSlot0`), slot 1 kept, head digest/epoch/count over the head `_advance` read at an `Alike` state, `frame` over `Untouched` (now also excludes slot 0 for row 0). Premise `Separated` (no collision among head words, row words, dated slot, slots 0 and 1). | Era and `_rootWritten` share slot 0; dated slot is mapping 6. |

| `edit_live` | `LiveEdit s b d ∧ (lookup s d 36).stamp ≠ 0` under `Separated`; `LiveEdit` = `HeadEffect` plus, for the head `o` `_install` read and the advanced state `c`: logs, `lookup s d 36 = liveRow s b c o` (submitted words, the stamp, `eraWord` at entry, the head's epoch), stamp ≠ 0, the dated slot (mapping 6) = `dateHash (historyOf s o signer) stamp block.timestamp` ≠ 0. Dropped from the old `LiveEdit`: `authority` and `possession` (in `edit_install_facts`). | History dated by timestamp in mapping 6; stamp binds the advanced head and plan. |
| `edit_delete_blank` | New name for the deletion clauses of the old `edit_delete`: `lookup s d 36 = blank ∧ cdw s 324 ≠ cdw s 36 ∧ (signer ≠ target → MANAGE)`; no separation premise. | — |
| `delete_authority` | Same statement and premise (`unique` on the blank encoding). | — |

Building blocks renamed: `Edit.install`/`installLogged`/`registrationLogs`/`eventLogs`/`datedLogs` → `installRun`
(all of `_install`), `storeRun` (`_store`), `advanceFields`, `datedHash`, `eventKey`; new `historyRun` (a copy of
reset's, see notes), `deletePath`, `installPath`, `untilJoin`, `finishManager`.

Not ported yet (old modules kept where the model side needs them, removed where superseded):
`edit_other`, `edit_install_trace`, `edit_proofs`, `edit_rotation_logs`, `edit_credential`,
`edit_rotation`, `edit_delegation`, `member_edit`, the model and bridge results (`edit_rep`, `edit_bridge`,
`Context`, journal, opening, LSF). EditClear, EditDelete, EditDomain, EditFields, EditLocate, EditMetadata,
EditRelay, EditResult and EditLive were removed (replaced by EditDeleteGuard, EditJoin, EditReach, EditEffect).
The history codec and journal definitions are ported for reset and creation: [EditHistory](EditHistory.lean)
(`historyDigest` chains `installHash`; `historyHead_empty`, `historyDigest_install`, `historyHead_single`,
`historyHead_genesis`, so a codec with `c.head = historyHead` meets reset's `GenesisHead` and `HeadCodec`)
and [EditJournal](EditJournal.lean) (`mix`, `refAt`, `Linked`). The model-side `Prior` moved to EditPrior and
`edit_journal` to EditOpening; both wait for the edit model bridge.

`edit_other` (another row's lookup unchanged) is not restated: callers use `HeadEffect.frame` on the row's
words and group head. A lookup of row 0 also reads the owner's code (the computed genesis row), and the
post-verifier state `o` keeps nonempty code only (`Alike`), so the lookup form needs a code premise.

## Survivor and deletion

The caller supplies an unsigned survivor ID at calldata byte 324. [The final check](EditSurvivor.lean) runs after the group update, row writes and events. For **every** successful edit, `edit_survivor` proves that this ID resolves in final storage to a row with MANAGE. A stale row would read back with zero rights. The profile is admitted in the current era and unretired. The adapter and dependency pass the stored code checks at the actual observation point. These checks cannot establish that someone still controls the corresponding private key.

A newly installed manager can be the survivor. An ID that has just lost MANAGE cannot be the survivor, even when it was a manager before the call. The [regression tests](../../../../contracts/test/flat/FlatRetire.t.sol) check rollback on a bad hint and retry the same signatures with a valid hint.

When the proposed profile is zero, `edit_delete` proves the following.

* The [guard](EditDeleteGuard.lean) requires a nonzero live target stamp, an empty possession slice and a hash equal to the hash of 192 zero bytes. The issuer still needs a successful grant.
* The [group update](EditAdvance.lean) uses the submitted tuple. The [five row writes](EditClear.lean) clear all six credential fields, stamp, era and epoch. The clearing step preserves the high 16 bits of word 2 and high 128 bits of word 4. The live lookup is blank, and the survivor ID differs from the target. These conclusions require no assumption about hash collisions.
* A different issuer must have MANAGE. The delegated issuance path requires an empty target, contradicting the nonzero stamp.

**Why self-deletion needs a hash assumption.** Solidity compares hashes of the proposed and blank encodings. To conclude that the bytes themselves are zero, `delete_authority` assumes that this particular submitted encoding cannot be a distinct second preimage of the blank tuple. With zero proposed rights, self-rotation cannot both preserve the issuer’s rights and require ROTATE. Thus a different manager authorized the deletion. This premise is local to that conclusion.

For either branch, `edit_head` gives the updated digest, incremented count, unchanged epoch and storage outside the affected slots under [local separation](#registration-and-live-lookup). Under the additional conditions for a second row, `edit_other` proves that its lookup is unchanged, including for a sibling in the same group.

With the [proxy forwarding premises](../../proxy/README.md) and a clean delegated run, `member_edit` carries the permissions, survivor check and verifier results through the call in the member’s context. It gives [Applied](EditResult.lean) and credential validity for installation, or [Removed](EditDelete.lean) and a distinct survivor for deletion.

## What the verifier checked

The [grant theorem](EditAuthorization.lean) derives the issuer’s era and group epoch from the permission check. A stale issuer would have a zero permission mask. Lean follows the key pointer through the second lookup, the permission check and the digest computation. Possession uses a separate copy of the proposed key.

| Check | Key | Signed operation | Proof offset field |
|---|---|---|---:|
| Grant, including deletion | Issuer row at entry | 1 (Edit) | 260 |
| Possession for a reusable installation | Proposed key | 2 (Possess) | 292 |

Both [digests](EditDigest.lean) commit to the same [ten words](EditDigestEncoding.lean). These are the target row ID, the target group’s [digest, epoch and write count](EditDigestHead.lean) before the edit, and all six proposed fields. The [statement](EditDomain.lean) binds the domain, operation, signer ID, issuer stamp and body hash. The domain covers the protocol tag, chain ID, owner address and plan hash. The survivor is an unsigned hint.

[Accepted](EditAuthorization.lean) requires admission in the current era and no retirement. The [verifier proof](EditAnswer.lean) checks the stored adapter and dependency code conditions at the call site. It derives the exact ABI bytes, including dependency, parameters, material, digest, index zero, key height, proof length, contents and padding. The child call must succeed with exactly one true word.

A positive response alone says nothing about an arbitrary adapter’s algorithm. For [leanSphincs-f](EditLsf.lean), `grant_lsf` and `possession_lsf` reach the [reference verifier](../retire/AdapterLsf.lean). Given the exact adapter and verifier runtimes at ordinary addresses at the actual call site, each corresponding proof is 4,660 bytes and verifies under the indicated key and digest. Grant requires a zero-height issuer. Enrollment establishes zero height for the reusable possession check. Each call has its own code assumptions, so the two keys may use different profiles. This proves acceptance, without assuming that a stored code hash uniquely identifies executable bytes.

## Stored credential

| Field | Calldata byte | Word relative to the mapping slot | Byte offset from the low end |
|---|---:|---:|---:|
| Profile | 68 | 0 | 0 |
| Material | 100 | 1 | 0 |
| Scope | 132 | 2 | 0 |
| Start | 164 | 2 | 20 |
| Height | 196 | 2 | 28 |
| Rights | 228 | 2 | 29 |

## Registration and live lookup

The signatures cover the **old** target group head. The registration stamp commits to the **updated** head. Lean follows both through a successful non-deletion edit starting at PC 0.

1. [Advance](EditAdvance.lean) hashes the write tag, previous digest, epoch, write count, target and six key fields. The [counter update](EditAdvanceWrite.lean) adds one to the 64-bit write count without wrapping and preserves the epoch.
2. [Registration](EditResult.lean) takes the issuer’s stamp and profile from before the edit, including on self-rotation. The context binds the domain and target to the new group digest, epoch and count. The grant fact names the issuer’s profile. A reusable installation adds a nonzero possession fact for the new profile. A tree uses zero in its place.
3. [The writer](EditKey.lean) stores the key in words 0–2, the nonzero stamp in word 3 and the era and epoch in the low two 64-bit fields of word 4. The proof checks the stamp against the exact [hash preimages](EditUpdate.lean).
4. [Live lookup](EditLive.lean) reads all nine resulting fields using the same stale-tag rules as the compiled lookup helper. Every storage word outside the two group slots and five row slots keeps its entry value.

The two-stage results `Applied` and `Removed` describe what was written even when mapping slots alias. The [separation premise](EditLive.lean) for `edit_live` requires the group and row to miss the era and plan slots and to miss one another, modulo 2²⁵⁶. It only concerns the slots used here. For another row, `Unrelated` also requires its five words to miss the edited slots. A different group’s epoch word must miss them too. A sibling shares the counter word, so the proof uses the preserved epoch directly.

An unchanged sibling lookup does not preserve a pending edit signature for that group. The signature commits to the old head, which includes the old count. The proof concerns storage and lookup. It makes no claim that two distinct preimages always hash to different values.

## Following the bytecode

[Dispatch](EditFront.lean) decodes both row IDs, the survivor, the tuple and the two dynamic slices at argument offsets 260 and 292 in calldata. The slices can have gaps or appear in either order. [Rows](EditRows.lean) reuses the [retirement lookup](../retire/RowLookup.lean) twice. A stale era or epoch produces a blank row. Loading the target preserves the issuer's memory. The actual values read from those rows feed the [rotation](EditRotation.lean) and [issuance](EditIssue.lean) checks. A zero stamp is the contract's emptiness test.

[Reach](EditReach.lean) and [Possession](EditPossession.lean) follow the grant and optional possession paths. [Checks](EditChecks.lean) connects each returned digest to the corresponding verifier call at index zero with the slice selected by the ABI decoder. It uses the [existing verifier proof](../retire/RetireVerify.lean) for the response and remaining memory. The role flag passed to the edit digest helper is zero for a grant and one for possession.

[Copy](EditCopy.lean) checks the width of the narrow fields and copies six words. [Transfer](EditTransfer.lean) tracks the pointer across the [grant](EditFact.lean), [group update](EditAdvance.lean), [domain](EditRelay.lean) and [registration](EditRegister.lean). Each stage proves that its scratch space and allocations preserve the earlier key. [Locate](EditLocate.lean) checks the two words hashed for the mapping slot, using the target and mapping base 3.

[Key](EditKey.lean) composes two full-word writes with four [packed writes](EditFields.lean). One [mask lemma](EditPack.lean) handles all four insertions, including a previous word with arbitrary high bits. [Metadata](EditMetadata.lean) derives the stamp and both tags and proves that their writes miss the three credential words even under modular slot arithmetic. The [event helpers](EditEvents.lean) and final manager path preserve storage. [The log proofs](#registration-logs) recover the topics and data of every event emitted by a successful edit.

## Allocation bounds

[Space](../retire/RowMemory.lean) requires well-formed memory, a free pointer of at least 128 and room to advance without wrapping a 256-bit address. The proof starts with the actual free pointer at 128 and budgets for the longest path.

| Stage | Reserved bytes |
|---|---:|
| Issuer and target lookups, including stale paths | 2 × 960 |
| Grant digest, profile and verifier ABI | 1,856 + 192 + 33,092 |
| Validation | 192 |
| Optional possession copy, digest, profile, verifier ABI and registration fact | 192 + 1,856 + 192 + 33,092 + 128 |
| Installation copy through row allocation | 1,664 |
| Final manager lookup and profile check | 960 + 192 |

After the grant, deletion uses 640 bytes for the guard, 192 for the copy, 576 for the group update and 1,152 for the manager check. The event encoder reuses free memory before the manager check. This fits within the installation budget.

The [memory checker](EditAllowed.lean) proves that successful permission checks preserve the memory bytes even when a read extends logical memory size. The [edit digest](EditDigest.lean) shares the domain and statement machinery with retirement. The [verifier](../retire/RetireVerify.lean) and [enrollment](../retire/EnrollmentValid.lean) proofs track the free pointer and preserve earlier memory. This explains why the final grant and registration still read the original issuer data after both calls. The bounds concern address arithmetic. They give no guarantee of sufficient gas.

## From a call to a model step

[`edit_bridge`](EditBridge.lean) starts at PC 0. For a successful edit it finds the issuer and its registration in the old book, proves that the issuer is reusable, constructs the corresponding [Agile action](../../Flat/Agile/Model.lean), takes the step and proves the storage relation for the requested lookups in the new state. [`member_bridge`](EditMember.lean) carries the result through a clean delegated execution. Both use the member’s domain, calldata and storage.

* [The request](EditModel.lean) uses the decoded issuer, target, previous registration and previous target group. The two signatures are the exact decoded byte slices. The replacement is read from the resulting credential or set to `none` for deletion. [`key_bytes`](EditWire.lean) reconstructs the six signed words from this model value, including the zero start of a reusable key and each bit of the permission mask.
* [The permission proof](EditPermissionModel.lean) derives `Local.permission` for rotation, delegation, management and deletion. A reachable WOTS credential only has the payment right, so it cannot authorize any of those operations. [The candidate proof](EditCandidate.lean) also checks the previous group, issuance stamp, new credential validity, required possession and grant.
* [The group digest](EditHistory.lean) starts at zero and hashes writes in chronological order, including removals. Each increment commits to the previous digest, epoch, write count, full target ID and model key bytes. The two signed digests use the pre-edit group, domain and issuer stamp.
* [The next stamp](EditStamp.lean) uses the updated group, old issuer stamp, grant and any possession fact. The proof advances the codec’s stamp function for the edited row. This is specification state only. The contract stores a single word per registration. The [target](EditTarget.lean) and [frame](EditFrame.lean) proofs derive the new representation. The [manager proof](EditSurvivorModel.lean) reads that state before applying the model’s final manager filter. A new manager can satisfy the filter in the same edit.

### Assumptions of the step

The [context](EditBridge.lean) makes these premises explicit.

| Premise | What it supplies |
|---|---|
| Prior state | A reachable Agile state and [representation](../../storage/Layout.lean) for the read set, including issuer, target, proposed scheme when present and survivor. The mapping codec is the EVM slot hash, the chain matches, and the head codec uses the write history above. |
| Layout | The local slot exclusions for the edit and observed fields. The era is nonzero, so a deleted row with cleared tags cannot look current. Existing target registrations have nonzero stamps. |
| Blank encoding | The second-preimage premise above. It lets the model encode deletion as the canonical zero tuple even though the contract compares hashes. |
| Profile environment | Registered descriptor hashes and the model interpretation of the observed code, including the final manager. [Active checks](EditEnvironment.lean) derive admission, absence of retirement, and agreement with the profile kind. |
| Adapter interpretation | For each required role, a positive response to the exact ABI input implies the reference verdict. [`sound_lsf`](EditLsf.lean) proves this implication for leanSphincs-f under exact code, ordinary address and model verifier premises. Each role can use a different profile. |

### Authenticated openings

[`edit_opening`](EditOpening.lean) relates the actual stamp read back from storage to the [reference journal](../../Flat/External/Journal.lean). It assumes an existing journal history, agreement of the issuer’s old stamp with replay, and the plan and group digest at the new registration name. It derives an opening for the installed row. Given no [binding failure](../../Flat/External/Stamp.lean) on the two paths compared, a matching opening has exactly the model’s authorization facts. A stamp on an earlier chain of links in this same forward history cannot equal the new stamp under that condition. This result does not cover forks or restored signing devices.

[`edit_journal`](EditJournal.lean) preserves agreement of nonzero live stamps with replay across installations, replacements and deletions. The journal records one link per installation and none on deletion. The proof concerns the reference journal and the stored commitment. The proofs below cover EVM log topics and data for registration and deletion.

## Registration logs

[`edit_install_trace`](EditProof.lean) starts at PC zero. A successful `edit` with a nonzero proposed profile preserves the incoming logs and appends exactly two events at the current execution address, in the order below. This covers installation and replacement regardless of the previous target contents. The context uses the plan word read after the group update. No slot separation or hash uniqueness is needed for this result.

The first topic of each event is its compiled signature hash.

| Event | Indexed topics after the signature | Data |
| --- | --- | --- |
| `Installed` | New stamp, prior stamp | Context, authority, acceptance and the execution height in four 32-byte words |
| `Written` | Target row, new stamp | The same six ABI words as [the group update](EditUpdate.lean), totaling 192 bytes |

[`datedHash` and `datedLogs`](EditDate.lean) check the compiled hash, nonzero test, mapping write and both event payloads. [`transfer`](EditTransfer.lean) reads the issuer’s root before the update. [`Applied.live`](EditLive.lean) relates the final target root to that prior root, the new stamp and the frame’s block number. `Apart` excludes collisions between this mapping cell and the five words of the target row. The frame condition also excludes that cell from the words promised unchanged. Explicit deletion zeroes the cell.

With local slot separation, [`edit_install_logs`](EditProof.lean) identifies that plan with the entry plan and the new stamp in both events with the nonzero stamp read back from the final live row. The prior stamp and authority always come from the issuer at entry. For self-rotation, `edit_rotation_logs` identifies them with the previous target’s stamp and the grant fact for its old profile.

[`edit_install_facts`](EditProof.lean) proves that authority is nonzero and explains the third data word in `Installed`. Reusable enrollment has a nonzero possession fact for the proposed profile and a positive verifier response. One-time enrollment has a zero acceptance word and an empty possession slice. Self-rotation can only take the reusable path.

[`edit_install_model_logs`](EditStamp.lean) uses local slot separation, the prior storage relation and the history digest codec to express both events in model terms. [`install_key_bytes`](EditWire.lean) identifies the six words with the model’s replacement key without any blank-key hash assumption. [`edit_replay_logs`](EditOpening.lean) relates these same logs to the link returned by `External.emitted`. Given the issuer row, agreement with replay at the issuer’s old name, and the plan and group digest at the new name, replay before and after the link supplies the prior and new stamp topics.

[The relay](EditRelay.lean) connects the group update to [`registrationLogs`](EditRegister.lean). [The writer](EditLocate.lean) derives the stored stamp and [the event helpers](EditEvents.lean) recover both logs. [Reset](../reset/README.md#events-and-journal-replay) shares the writer and binds both release and acceptance.

## Deletion logs

[`edit_delete_logs`](EditProof.lean) starts at PC zero of the pinned implementation. A successful `edit` with a zero replacement ID preserves the incoming logs and appends exactly one `Written` at the current execution address. The indexed arguments are the target row and the zero stamp. There is no `Installed` event.

[The clearing proof](EditClear.lean) recovers the 192 bytes from the same six calldata words used by the digest encoder. That exact result requires no hash assumption. The guard checks only the hash of the blank tuple. [`edit_delete_blank_logs`](EditWire.lean) uses `BlankUnique` to identify the payload with the model’s 192 zero bytes.

[The helper check](EditLogFrame.lean) uses Blanc’s `LogSilentSet` for the lookup, permission, digest, verifier, enrollment, fact, group update and survivor calls, including the verifier’s static descendants.

## Member logs

[Journal replay across calls](../creation/README.md#replay-across-member-calls) includes creation, all edit forms, reset, configuration and group retirement.

[`member_edit`](EditProof.lean) starts from a clean execution of the pinned implementation in the delegated frame and the usual [proxy forwarding premises](../../proxy/README.md). It constructs a successful proxy execution from PC zero. The emitter is the member address. All pre-existing logs remain in order. A deletion appends exactly one `Written` with stamp zero. An installation or replacement appends exactly the `Installed`, `Written` pair described above. [`Logged`](EditResult.lean) binds the two events to the same group update and final row, using the prior issuer stamp even on self-rotation. These log identities need no slot separation or collision assumption.

The [proxy](../../proxy/Forward.lean) also proves that an explicit child revert leaves the incoming log list intact. A successful member call may still be rolled back by an enclosing frame. For journal replay, select committed executions on the intended finalized chain, obtain a complete set of the relevant logs and retain block, transaction and log order. The proof does not establish finality or completeness of an RPC response. Interpreting a stamp as a unique opening additionally needs the collision assumptions of the journal model.

## Remaining proof obligations

Discharge the profile and verifier assumptions for the remaining approved deployments. Success of every valid call and off-chain one-time key custody are outside the edit theorem.
