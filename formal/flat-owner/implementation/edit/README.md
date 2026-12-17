# What a successful edit permits, stores and emits

The [entry theorems](EditProof.lean) start at PC 0 of the pinned implementation, with a fresh frame, a covered fork, the compiled edit selector and a successful execution. Lean derives all internal allocator bounds from that frame. The proof derives the old row contents from storage and verifies that the key copy survives until the writer reads it.

[Permissions](EditPermission.lean) checks every successful edit, including deletion, against the issuer and target as they appeared in storage at entry. [Grant authorization](EditChecks.lean) (`Answer`) covers deletion too. A successful edit requires a current issuer and a positive response from the verifier of its profile (built-in or configured). The verifier receives the exact grant digest and proof. Installation adds a second check when the proposed key is reusable.

The following results concern a **nonzero proposed profile**.

| Theorem | Conclusion |
|---|---|
| `edit_rotation` | Replacing the signer's own row requires ROTATE and preserves its mask and account scope. This applies to managers too. |
| `edit_delegation` | A non-manager installing another row needs ISSUE and TX. The target must be in the same group with a zero stamp. The stored key has a one-time profile, height 1–64, TX alone and a nonzero scope matching the issuer's scope if restricted. The possession slice is empty. |
| `edit_path` | Validation and the final copy use the tuple at byte 68. The grant and optional possession checks use the corresponding decoded slices and digest results. |
| `edit_proofs` | The issuer is current (era and group epoch, `CurrentIssuer`). The block time is not after the grant's signed deadline, and the issuer's key accepts the grant (`Answer`): its profile's verifier, built in or configured, receives the exact key, digest and proof and answers true. A reusable proposed key also needs a positive possession check (`Possession`). A one-time proposed key needs an empty possession slice. |
| `edit_credential` | Under the target row's own slot exclusions (`Apart`), the final stored row holds all six submitted words. The credential is valid, its kind agrees with the profile at entry and a manager is reusable and unscoped. |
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
| `edit_grant` | Was `CurrentIssuer s b ∧` the answer for `issuerKey`/slice 260. Now `CurrentIssuer s b ∧ time ≤ grantDeadline s ∧ grantDeadline s < 2^64 ∧ Answer s b`; `CurrentIssuer` (EditPermission): the issuer's raw row has the owner's era and its group's stored epoch, and `lookup s b 4` is that row (`Allowed.current`); `Answer` is a `VerifiedAt` over `editHash s b 0 (grantDeadline s)` with the grant's proof slice. | Signed grant with deadline; the statement ends with the deadline (`Expired` check). |
| `edit_path` | Was `∃ checked, … ∧ Answer … ∧ Possession s b ∧ Applied s b d`. Now `∃ o, Applied s b o d`; `Applied` bundles `ValidEnrollment` (at an `Alike` state), height < 256, the possession/empty-slice split, `Fits`, the issuer fact, and `Installed s o d …` (head update, five row words, `_rootWritten`, dated root, both events, code kept). | `_install` reads head and plan after the verifier calls; Blanc's static-call frame keeps storage and nonempty code only, so `o` is stated with `Alike o b` (as reset's `Consented`). |
| `edit_delete` | `∃ o, Removed s b o d`: occupied target, empty possession slice, `Fits`, blank-key hash, `Advanced s o`, `RowWords … (fun _ => 0) 0 0 0`, `DateClear`, `RootMark`, logs. The blank lookup, survivor ≠ target and the MANAGE clause moved to `edit_delete_blank` (no slot separation, as before). | New store order (row, dated slot, `_rootWritten`): the era word is zero whatever slots coincide, and `_rootWritten` turns the computed genesis row off. |
| `edit_delete_logs` | unchanged: `d.logs = b.logs ++ [deletedLog s]`. | — |
| `edit_install_logs` | Moved to EditRoles (it uses `edit_live`). Premise `Separated s b` as before. `∃ o, Alike o b ∧ d.logs = b.logs ++ installLogs s o … (headOf s o …) issuer.stamp (factHash 1 issuer.id) (acceptance s) ∧ (lookup s d 36).stamp = installStamp s o … ∧ (lookup s d 36).stamp ≠ 0`. Was over the entry words `w` (`installLogs s w (w 1)`, `registration s w (w 1)`). | `_install` reads head and plan after the verifier calls, at `o` (the entry's storage and nonempty code). The plan and the genesis row read the owner's code, so the entry form `b` needs the owner's code nonempty (`Alike.headOf_eq`, `planWord_keep`). |
| `edit_install_facts` | Over `lookup s b 4` and `Possession s b`; `acceptance s` is `factHash 2 profile` for height 0, else 0. | Built-in profiles; `oneTimeByte` gone. |
| `edit_survivor` | `Survivor s d := Manager s d (toB256 (cdw s 324))` (retire's `Manager`: rights bit 0 of `rowAt` and `Active`). | `_manager` is shared with retire; same content as reset's `final_manager`. |
| `edit_head` | `HeadEffect s b d`: slot 0 changes only by `_rootWritten` for row 0 (`markedSlot0`), slot 1 kept, head digest/epoch/count over the head `_advance` read at an `Alike` state, `frame` over `Untouched` (now also excludes slot 0 for row 0). Premise `Separated` (no collision among head words, row words, dated slot, slots 0 and 1). | Era and `_rootWritten` share slot 0; dated slot is mapping 6. |

| `edit_live` | `LiveEdit s b d ∧ (lookup s d 36).stamp ≠ 0` under `Separated`; `LiveEdit` = `HeadEffect` plus, for the head `o` `_install` read and the advanced state `c`: logs, `lookup s d 36 = liveRow s b c o` (submitted words, the stamp, `eraWord` at entry, the head's epoch), stamp ≠ 0, the dated slot (mapping 6) = `dateHash (historyOf s o signer) stamp block.timestamp` ≠ 0. Dropped from the old `LiveEdit`: `authority` and `possession` (in `edit_install_facts`). | History dated by timestamp in mapping 6; stamp binds the advanced head and plan. |
| `edit_delete_blank` | New name for the deletion clauses of the old `edit_delete`: `lookup s d 36 = blank ∧ cdw s 324 ≠ cdw s 36 ∧ (signer ≠ target → MANAGE)`; no separation premise. | — |
| `delete_authority` | Same statement and premise (`unique` on the blank encoding). | — |

Building blocks renamed: `Edit.install`/`installLogged`/`registrationLogs`/`eventLogs`/`datedLogs` → `installRun`
(all of `_install`), `storeRun` (`_store`), `advanceFields`, `datedHash`, `eventKey`; new `historyRun` (a copy of
reset's, see notes), `deletePath`, `installPath`, `untilJoin`, `finishManager`.

More changed statements (model bridge, 2026-12-16):

| Result | Change | Why |
|---|---|---|
| `Installed` (EditRegister) | Adds `∀ x, c.getCode x = b.getCode x` for the advanced state `c`. | The plan word `_install` binds is read at `c`; through the genesis row it reads the owner's code. |
| `reach`, `untilGrant`, `untilBranch` | Add code kept and the grant slice span (`s.data.length < 2^256 → grantPtr + grantLen < 2^256`). | `VerifyAt.accepts` needs the span to name the grant's bytes. |
| `arguments`, `dispatchFull` | Add the possession slice span (new `readBytes_span`, entry 167); `dispatchFull` has 22 components (one more). | The same for the possession proof. |
| `LiveEdit.live` | Adds slots 0 and 1 and the code kept at the advanced state `c` (nonempty code of `b`, and all of `o`'s code). | Plan word and context of the stamp; `edit_install_logs` states the events over `o`. |
| `edit_code` | Renamed `edit_bounds`: the five calldata bounds, both spans, nonempty code kept. | One place for the bounds the model results use. |
| `Frame` (EditFrame) | Now `row` (five row words), `rest` (the group's two head words), `status` (status word) and `profileFlag` (profile word 5) as `Untouched` facts, over the new layout. Was a codec-level frame with admission (slot 5) and tombstone (slot 6) slots. | Packed rows, the status word, one-time flag in the profile. |
| `Context` (EditBridge) | Now `Context s b d o c m e reads` with `e : Deadline.Env` and `o` the state where the submitted profile was checked. New fields `genesis`, `unique`, `grantEnv`/`newEnv`, `environment`, `grant`/`possession` (interpretation of the verifiers, `GrantSound`/`PossessionSound`); the old `era` and `checks` fields are gone. | Built-in profiles, signed deadlines, possession checked after the grant. |
| `edit_bridge` | `∃ o, Alike o b ∧ ∀ c m e reads, Context … → ∃ k g, row ∧ reusable issuer ∧ keyBytes ∧ Deadline.step e (domain s) time m (action …) survivor = some (updated …) ∧ Rep (nextCodec …) ∧ survivor manager`. `edit_step` is the same for a given `Checked s b o`. | The model step carries the block time; the possession check's state is existential. |
| `edit_emitted`, `edit_replay_logs`, `edit_opening`, `edit_journal` | Over `Deadline.plain (action …)`; the stamp journal step is `(Deadline.lands …).2`. `edit_replay_logs` takes `hash`, `genesis`, `src`, `dst` instead of `Prior`; `edit_opening`/`edit_journal` take `data` and `checked`. | Deadline model; `Prior` changed with the row layout. |
| `Prior` (EditPrior) | Fields: plan word, issuer row live/credential/stamp, target head (`headOf`). `Prior.head_eq` covers installations only. | Packed rows and the computed genesis head. |
| `grant_lsf`, `possession_lsf` | Over the model digest; built-in profile 1 needs no code premise (verifies, or a Keccak collision at the pinned address); a configured profile needs `LsfPins`. `sound_lsf` split into `grant_sound_lsf` and `possession_sound_lsf`. | Every member starts on built-in leanSphincs-f. |
| `member_bridge` | `∃ post, run ∧ output ∧ no error ∧ ∃ o, Alike o init ∧ ∀ c m e reads, Context (delegated frame) … → …`. | As `edit_bridge`. |
| `edit_install_trace` | `∃ o, Logged s b o d b.logs`. `Logged s b o d incoming`: `Alike o b`, and states `c v w` with `Advanced s o (sto c)` (the head update from `o`'s head) and `c`'s code `o`'s, the nonzero stamp, the row words with that stamp, `RootMark`, the dated root written into `d` (`DateWrite`), and `d.logs = incoming ++ installLogs s c …`. Same content as the old `Logged` (`Advanced` from entry storage, `DatedFields` into `d`, the two events), with `_rootWritten` added. | `_install` reads head and plan after the verifier calls. |
| `edit_proofs` | `CurrentIssuer s b ∧ time ≤ deadline ∧ Answer s b ∧ if oneTimeByte = 0 then Possession s b else empty possession slice`. | Signed grant; the one-time flag comes from the profile (built-in or stored). |
| `edit_rotation_logs`, `edit_rotation`, `edit_delegation` | Premise `Separated s b` instead of `Apart s`; the final row is `lookup s d 36`; `edit_rotation_logs`'s context is `installContext s o …` over the state `o` `_install` started at (`Alike o b`), as in `edit_install_logs`. | They read the live row (`rowAt`), which checks the row's era and epoch against slot 0 and the group head: those words must not collide with the row words, the dated slot or `_rootWritten`. `Apart` covers the row words only. |
| `member_edit` | Premise `Apart s` as before. Checks (`Answer`, `Removed`, `Applied`, `Survivor`) stated for the delegated frame; `Allowed s b` as before. Deletion: `cdw s 324 ≠ cdw s 36` and `post.logs = b.logs ++ [deletedLog s]`. Installation: `Logged s b o post b.logs` (the writes reach the member's final storage, the events follow its logs) and `(installed s post).valid = true`. | `Removed`/`Applied` carry their own log equations. |
| `installed` (EditModel) | The credential of the stored target row (`storedRow s d`: `loadData` at `rows[target]`), as before. `installed_live` (under `Separated`) equals it with `rowAt(target)`'s. | — |
| `edit_credential`, `key_bytes` | Premise `Apart s` (as the old `edit_credential`/`install_key_bytes`). `Apart` now also excludes slot 0 from the five row words: `_rootWritten` writes slot 0 after `_store`. `stored_row` gives the stored row under `Apart`, with its stamp and era read at the advanced state `c` (`Advanced s o (sto c)` from the state `o` `_install` started at, `c` keeping `o`'s code, as in `Logged`); `installed_submitted` the credential. `installed_eq` keeps its `Separated` premise (used in history/). | New store order. |
| `install_key_bytes`, `edit_delete_blank_logs` | Restored with their old statements (`Apart`; `BlankUnique` on deletion). | — |

Removed as superseded: EditAnswer, EditAuthorization, EditEnvironment, EditSurvivorModel, EditTarget,
EditTransfer, EditWire (their content is in EditView, EditModel, EditCredential, EditSigner,
EditPermissionModel, EditStamp, EditFrame, EditCandidate, EditBridge). EditClear, EditDelete, EditDomain,
EditFields, EditLocate, EditMetadata, EditRelay, EditResult and EditLive were removed earlier (replaced by
EditDeleteGuard, EditJoin, EditReach, EditEffect). The history codec and journal definitions:
[EditHistory](EditHistory.lean) (`historyDigest` chains `installHash`; `historyHead_empty`,
`historyDigest_install`, `historyHead_single`, `historyHead_genesis`) and [EditJournal](EditJournal.lean)
(`mix`, `refAt`, `Linked`).

`edit_other` (another row's lookup unchanged) is not restated: callers use `HeadEffect.frame` on the row's
words and group head. A lookup of row 0 also reads the owner's code (the computed genesis row), and the
post-verifier state `o` keeps nonempty code only (`Alike`), so the lookup form needs a code premise.

## Survivor and deletion

The caller supplies an unsigned survivor ID at calldata byte 324. [The final check](EditSurvivor.lean) runs after the group update, row writes and events. For **every** successful edit, `edit_survivor` proves that this ID resolves in final storage to a row with MANAGE. A stale row would read back with zero rights. The profile is admitted in the current era and unretired. The adapter and dependency pass the stored code checks at the actual observation point. These checks cannot establish that someone still controls the corresponding private key.

A newly installed manager can be the survivor. An ID that has just lost MANAGE cannot be the survivor, even when it was a manager before the call. The [regression tests](../../../../contracts/test/flat/FlatRetire.t.sol) check rollback on a bad hint and retry the same signatures with a valid hint.

When the proposed profile is zero, `edit_delete` proves the following.

* The [guard](EditDeleteGuard.lean) requires a nonzero live target stamp, an empty possession slice and a hash equal to the hash of 192 zero bytes. The issuer still needs a successful grant.
* The [group update](EditAdvance.lean) uses the submitted tuple. The [row writes](EditDeleteGuard.lean) leave the target row reading as zero: all six credential fields, stamp, era and epoch (`RowWords`). Slots outside the row's five words are unchanged. The row's dated root is cleared (`DateClear`), and a write of row 0 sets `_rootWritten` (`RootMark`). `edit_delete_blank` gives the blank live lookup and a survivor ID that differs from the target. These conclusions require no assumption about hash collisions.
* A different issuer must have MANAGE. The delegated issuance path requires an empty target, contradicting the nonzero stamp.

**Why self-deletion needs a hash assumption.** Solidity compares hashes of the proposed and blank encodings. To conclude that the bytes themselves are zero, `delete_authority` assumes that this particular submitted encoding cannot be a distinct second preimage of the blank tuple. With zero proposed rights, self-rotation cannot both preserve the issuer’s rights and require ROTATE. Thus a different manager authorized the deletion. This premise is local to that conclusion.

For either branch, `edit_head` gives the updated digest, incremented count, unchanged epoch and storage outside the affected slots under [local separation](#registration-and-live-lookup). `edit_other` is not restated (see above): a second row's lookup is unchanged when its words, its group's head words and the words its profile check reads are `Untouched`, by `HeadEffect.frame`.

**The survivor premise of the forward theorem (gap partly closed).** The action-level forward theorem (`Update.Prepared`, [actions](../actions/UpdateAction.lean)) takes `SurvivorAfter s b`: for every state alike to the entry and every post-state of either branch's writes, the survivor hint names a manager. Two lemmas in migration/ discharge it:

* `Rotation.prepare` ([MigrationRotate](../migration/MigrationRotate.lean)) covers self-rotation, where the survivor is the rotated row.
* `SurvivorAfter.other` ([MigrationSurvivor](../migration/MigrationSurvivor.lean)) covers a survivor other than the target row. It needs the survivor to be a manager at entry (`Edit.Survivor s b`), `Separated s b`, and `SurvivorReads`: the words `_manager` reads must be `Untouched` by the edit. Those words are the survivor's five row words, its key's status word and six profile words, and its group's epoch word unless the group is the target's. It holds for both branches (installation and deletion). It also holds for a target row 0 (the edit keeps the era, and `_rootWritten` is read only for row 0) and for a survivor in the target's group (the edit keeps that group's epoch, `headWords_epoch`). `SurvivorAfter.held` states the same from migration's `Holds` and `PresentFor`.

This covers delegation, management of another row and deletion when the survivor is another existing manager. The caller still supplies the survivor's entry-state manager facts and the slot exclusions, which are hash separation premises like those of `Frame`. Still open: a survivor that is the target row itself when the signer is a different row, for example a manager installing a manager key in another row and naming that row as the survivor. No lemma discharges `SurvivorAfter` for that case. The lemmas cannot live here: edit/ is imported by actions/ and migration/, which define `SurvivorAfter` and the manager-preservation lemmas.

With the [proxy forwarding premises](../../proxy/README.md) and a clean delegated run, `member_edit` carries the permissions, survivor check and verifier results through the call in the member’s context. It gives [Applied](EditReach.lean) for installation, or [Removed](EditReach.lean) for deletion, in the delegated frame ([`member_edit`](EditRoles.lean)).

## What the verifier checked

The [grant theorem](EditProof.lean) (`edit_grant`) derives the issuer’s era and group epoch from the permission check (`CurrentIssuer`, `Allowed.current` in [EditPermission](EditPermission.lean)). A stale issuer would have a zero permission mask. Lean follows the key pointer through the second lookup, the permission check and the digest computation. Possession uses a separate copy of the proposed key.

| Check | Key | Signed operation | Proof offset field |
|---|---|---|---:|
| Grant, including deletion | Issuer row at entry | 1 (Edit) | 260 (a `Signed` tuple: deadline, then proof) |
| Possession for a reusable installation | Proposed key | 2 (Possess) | 292 (the proof bytes) |

Both [digests](EditDigest.lean) commit to the same [eleven words](EditDigestEncoding.lean). These are the target row ID, the target group’s [digest, epoch and write count](EditDigestHead.lean) before the edit, all six proposed fields and the grant's deadline (low 64 bits). The possession digest uses the grant's deadline too. The statement (`statementWord`, shared with retire) binds the domain, operation, signer ID, issuer stamp and body hash. The domain covers the protocol tag, chain ID, owner address and plan hash. The survivor is an unsigned hint.

[`Answer`](EditChecks.lean) requires admission in the current era and no retirement. The [verifier proof](../retire/VerifierPayload.lean) covers both routes at the call site. A built-in profile is checked in place: the pinned verifier's code hash must match, and the verifier receives the key, the digest and the proof. A configured profile's adapter and dependency must pass the stored code checks, and the adapter receives the exact ABI bytes: dependency, parameters, material, digest, index zero, key height, proof length, contents and padding. The child call must succeed with exactly one true word.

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

1. [Advance](EditAdvance.lean) hashes the write tag, previous digest, epoch, write count, target and six key fields. The [counter update](EditAdvance.lean) adds one to the 64-bit write count without wrapping and preserves the epoch.
2. [Registration](EditRegister.lean) takes the issuer’s stamp and profile from before the edit, including on self-rotation. The context binds the domain and target to the new group digest, epoch and count. The grant fact names the issuer’s profile. A reusable installation adds a nonzero possession fact for the new profile. A tree uses zero in its place.
3. [The writer](EditKey.lean) stores the key in words 0–2, the nonzero stamp in word 3 and the era and epoch in the low two 64-bit fields of word 4. The proof checks the stamp against the exact [hash preimages](EditUpdate.lean).
4. [Live lookup](EditEffect.lean) reads all nine resulting fields using the same stale-tag rules as the compiled lookup helper. Every storage word outside the two group slots and five row slots keeps its entry value.

The two-stage results `Applied` and `Removed` describe what was written even when mapping slots alias. The [separation premise](EditEffect.lean) `Separated` for `edit_live` requires the head words, row words and dated slot to miss slots 0 and 1 and one another where written, modulo 2²⁵⁶. It only concerns the slots used here. For another row, [`Frame`](EditFrame.lean) requires its five words, its group's head words, the status word and the profile flag to be `Untouched`.

An unchanged sibling lookup does not preserve a pending edit signature for that group. The signature commits to the old head, which includes the old count. The proof concerns storage and lookup. It makes no claim that two distinct preimages always hash to different values.

## Following the bytecode

[Dispatch](EditFront.lean) decodes both row IDs, the survivor, the tuple, the grant's `Signed` tuple at argument offset 260 (deadline, then proof) and the possession slice at offset 292. The dynamic parts can have gaps or appear in either order. [Rows](EditRows.lean) reuses the [retirement lookup](../retire/RowLookup.lean) twice. A stale era or epoch produces a blank row. Loading the target preserves the issuer's memory. The actual values read from those rows feed the [rotation](EditRotation.lean) and [issuance](EditIssue.lean) checks. A zero stamp is the contract's emptiness test.

[Reach](EditReach.lean) and [Possession](EditPossession.lean) follow the grant and optional possession paths. [Checks](EditChecks.lean) connects each returned digest to the corresponding verifier call at index zero with the slice selected by the ABI decoder. It uses the [existing verifier proof](../retire/RetireVerify.lean) for the response and remaining memory. The role flag passed to the edit digest helper is zero for a grant and one for possession.

[Copy](EditCopy.lean) checks the width of the narrow fields and copies six words. [`installPath`](EditJoin.lean) tracks the pointer across the [grant](EditFact.lean), [group update](EditAdvance.lean) and [registration](EditRegister.lean). Each stage proves that its scratch space and allocations preserve the earlier key. [`storeRun`](EditKey.lean) checks the two words hashed for the mapping slot, using the target and mapping base 3.

[Key](EditKey.lean) (`storeRun`) writes the five packed row words. One [mask lemma](EditPack.lean) handles the insertions, including a previous word with arbitrary high bits. The [event helpers](EditEvents.lean) and final manager path preserve storage. [The log proofs](#registration-logs) recover the topics and data of every event emitted by a successful edit.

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

[`edit_bridge`](EditBridge.lean) starts at PC 0. For a successful edit it finds the issuer and its registration in the old book, proves that the issuer is reusable, constructs the corresponding [deadline action](../../Flat/Agile/Deadline.lean), takes the step at the block's time and proves the storage relation for the requested lookups in the new state. [`member_bridge`](EditMember.lean) carries the result through a clean delegated execution. Both use the member’s domain, calldata and storage.

* [The request](EditModel.lean) uses the decoded issuer, target, previous registration and previous target group. The two signatures are the exact decoded byte slices. The replacement is read from the resulting credential or set to `none` for deletion. [`key_bytes`](EditCredential.lean) reconstructs the six signed words from this model value, including the zero start of a reusable key and each bit of the permission mask.
* [The permission proof](EditPermissionModel.lean) derives `Local.permission` for rotation, delegation, management and deletion. A reachable WOTS credential only has the payment right, so it cannot authorize any of those operations. [The candidate proof](EditCandidate.lean) also checks the previous group, issuance stamp, new credential validity, required possession and grant.
* [The group digest](EditHistory.lean) starts at zero and hashes writes in chronological order, including removals. Each increment commits to the previous digest, epoch, write count, full target ID and model key bytes. The two signed digests use the pre-edit group, domain and issuer stamp, and end with the grant's deadline ([`digest_law`](EditSigner.lean)).
* [The next stamp](EditStamp.lean) uses the updated group, old issuer stamp, grant and any possession fact. The proof advances the codec’s stamp function for the edited row. This is specification state only. The contract stores a single word per registration. The [target](EditStamp.lean) (`edit_target`) and [frame](EditFrame.lean) (`preserve_edit`) proofs derive the new representation. The [manager proof](EditCandidate.lean) (`survivor_manager`) reads that state before applying the model’s final manager filter. A new manager can satisfy the filter in the same edit.

### Assumptions of the step

The [context](EditBridge.lean) makes these premises explicit.

| Premise | What it supplies |
|---|---|
| Prior state | A reachable Agile state and [representation](../../storage/Layout.lean) for the read set, including issuer, target, proposed scheme when present and survivor. The mapping codec is the EVM slot hash, the chain matches, and the head codec uses the write history above. |
| Layout | `Separated` (head words, row words, dated slot, slots 0 and 1 apart where written) and a `Frame` for every read row and scheme. Existing target registrations have nonzero stamps. The genesis row is the codec's (`GenesisOf`). |
| Blank encoding | The second-preimage premise above. It lets the model encode deletion as the canonical zero tuple even though the contract compares hashes. |
| Profile environment | The model interpretation of the observed profiles: the issuer's (`grantEnv`), the submitted one at the checked state `o` (`newEnv`) and every inspection of the final manager (`environment`). [`new_active`](EditSigner.lean) derives admission, absence of retirement and agreement with the profile kind. |
| Verifier interpretation | For each required role, an accepted proof for the model digest implies the model's signing verdict (`GrantSound`, `PossessionSound`). [`grant_sound_lsf` and `possession_sound_lsf`](EditLsf.lean) prove this for leanSphincs-f: built-in profile 1 with the verified runtime at its pinned address, or a configured profile with `LsfPins`. Each role can use a different profile. |

### Authenticated openings

[`edit_opening`](EditOpening.lean) relates the actual stamp read back from storage to the [reference journal](../../Flat/External/Journal.lean). It assumes an existing journal history, agreement of the issuer’s old stamp with replay, and the plan and group digest at the new registration name. It derives an opening for the installed row. Given no [binding failure](../../Flat/External/Stamp.lean) on the two paths compared, a matching opening has exactly the model’s authorization facts. A stamp on an earlier chain of links in this same forward history cannot equal the new stamp under that condition. This result does not cover forks or restored signing devices.

[`edit_journal`](EditOpening.lean) preserves agreement of nonzero live stamps with replay across installations, replacements and deletions. The journal records one link per installation and none on deletion. The proof concerns the reference journal and the stored commitment. The proofs below cover EVM log topics and data for registration and deletion.

## Registration logs

[`edit_install_trace`](EditRoles.lean) starts at PC zero. A successful `edit` with a nonzero proposed profile preserves the incoming logs and appends exactly two events at the current execution address, in the order below. This covers installation and replacement regardless of the previous target contents. [`Logged`](EditRoles.lean) ties both events to the writes: the group update from the head of the state `_install` started at (the entry's storage and nonempty code), the row words with the nonzero stamp, `_rootWritten` and the dated root in the final storage. The context uses the plan word read after the group update. No slot separation or hash uniqueness is needed for this result.

The first topic of each event is its compiled signature hash.

| Event | Indexed topics after the signature | Data |
| --- | --- | --- |
| `Installed` | New stamp, prior stamp | Context, authority, acceptance and the block timestamp in four 32-byte words |
| `Written` | Target row, new stamp | The same six ABI words as [the group update](EditUpdate.lean), totaling 192 bytes |

[`datedHash`](EditDate.lean) checks the compiled hash and nonzero test; [`installRun`](EditRegister.lean) the mapping write and both event payloads. [`historyRun`](EditHistoryRoot.lean) reads the issuer’s dated root before the update. [`edit_live`](EditEffect.lean) relates the final dated slot to that prior root, the new stamp and the block timestamp. `Separated` excludes collisions between this mapping cell and the five words of the target row. The frame condition also excludes that cell from the words promised unchanged. Explicit deletion zeroes the cell.

With local slot separation, [`edit_install_logs`](EditRoles.lean) identifies that plan with the plan of the state `_install` started at (the entry's storage) and the new stamp in both events with the nonzero stamp read back from the final live row. The prior stamp and authority always come from the issuer at entry. For self-rotation, `edit_rotation_logs` identifies them with the previous target’s stamp and the grant fact for its old profile.

[`edit_install_facts`](EditProof.lean) proves that authority is nonzero and explains the third data word in `Installed`. Reusable enrollment has a nonzero possession fact for the proposed profile and a positive verifier response. One-time enrollment has a zero acceptance word and an empty possession slice. Self-rotation can only take the reusable path.

[`edit_install_model_logs`](EditStamp.lean) uses local slot separation, the prior storage relation and the history digest codec to express both events in model terms. [`edit_credential`](EditCredential.lean) identifies the six words with the model’s replacement key without any blank-key hash assumption. [`edit_replay_logs`](EditOpening.lean) relates these same logs to the link returned by `External.emitted`. Given the issuer row, agreement with replay at the issuer’s old name, and the plan and group digest at the new name, replay before and after the link supplies the prior and new stamp topics.

[`installRun`](EditRegister.lean) connects the group update, the stored stamp and both logs ([the event helpers](EditEvents.lean)). [Reset](../reset/README.md#events) shares the writer and binds both release and acceptance.

## Deletion logs

[`edit_delete_logs`](EditProof.lean) starts at PC zero of the pinned implementation. A successful `edit` with a zero replacement ID preserves the incoming logs and appends exactly one `Written` at the current execution address. The indexed arguments are the target row and the zero stamp. There is no `Installed` event.

[The removing branch](EditDeleteGuard.lean) (`deletePath`) recovers the 192 bytes from the same six calldata words used by the digest encoder. That exact result requires no hash assumption. The guard checks only the hash of the blank tuple. [`edit_delete_blank_logs`](EditCredential.lean) and [`key_bytes`](EditCredential.lean) use `BlankUnique` to identify the payload with the model’s 192 zero bytes.

[The helper check](EditLogFrame.lean) uses Blanc’s `LogSilentSet` for the lookup, permission, digest, verifier, enrollment, fact, group update and survivor calls, including the verifier’s static descendants.

## Member logs

[Journal replay across calls](../creation/README.md#replay-across-member-calls) includes creation, all edit forms, reset, configuration and group retirement.

[`member_edit`](EditRoles.lean) starts from a clean execution of the pinned implementation in the delegated frame and the usual [proxy forwarding premises](../../proxy/README.md). It constructs a successful proxy execution from PC zero. The emitter is the member address. All pre-existing logs remain in order. A deletion appends exactly one `Written` with stamp zero. An installation or replacement appends exactly the `Installed`, `Written` pair described above. [`Logged`](EditRoles.lean) binds the two events to the nonzero stamp written to the row and the writes in the member's final storage, using the prior issuer stamp even on self-rotation. A deletion's survivor is not the deleted row. Under `Apart` the installed row holds a valid credential. The checks and the branch's effect (`Removed`, `Applied`) are stated for the delegated frame. The log identities need no slot separation or collision assumption.

The [proxy](../../proxy/Forward.lean) also proves that an explicit child revert leaves the incoming log list intact. A successful member call may still be rolled back by an enclosing frame. For journal replay, select committed executions on the intended finalized chain, obtain a complete set of the relevant logs and retain block, transaction and log order. The proof does not establish finality or completeness of an RPC response. Interpreting a stamp as a unique opening additionally needs the collision assumptions of the journal model.

## Remaining proof obligations

Discharge the profile and verifier assumptions for the remaining approved deployments. Success of every valid call and off-chain one-time key custody are outside the edit theorem.
