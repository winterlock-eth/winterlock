# Resetting the owner

A successful `reset` needs a release by a current manager or recovery credential and acceptance by a different reusable key. Each signature names its own deadline, and both deadlines must be at or after the block's time. It replaces the entire book, including unrelated groups. A recovery credential cannot install a successor on its own without that successor's signature.

The proofs are for FlatSafeOwner at contract commit 05870c16 (19,629 bytes).

## From the runtime to the two signatures

[ResetProof](ResetProof.lean) starts at PC zero of the pinned runtime. It assumes a fresh entry, a covered fork, the reset selector and successful execution. [ResetFront](ResetFront.lean) decodes the signer, the four-word plan and the two `Signed{deadline, proof}` structs. [ResetPath](ResetPath.lean) proves the authority checks (`Authorized`): both `_current` deadline checks, a release right (`Power`: the stored mask is exactly recovery, or `_manager(signer)`), and [`Guarded`](ResetGuard.lean): a 64-bit era increase between 1 and 2³² inclusive over the effective era (`era()` is 1 while `_era` is 0), a nonzero successor commitment, a reusable successor profile and distinct key material or profile. Its `bounded_step` theorem proves the [bounded model's step condition](../../Flat/Reconcile/Bounded.lean) for the submitted era directly from execution. The model requires at least 2³² successful resets to exhaust the space from era one. A common next era exists exactly when the larger era has room to advance and the gap is less than 2³². Each chain still needs its own valid approvals.

[ResetDigest](ResetDigest.lean) reconstructs the signatures' input (`resetHash s b role deadline`) from the member domain, current plan hash, signer row and registration stamp, the issuing group's current head, epoch and write count, the four new plan words and the role's own deadline. The operation numbers are 4 for release and 5 for acceptance. [ResetVerify](ResetVerify.lean) and [ResetAccept](ResetAccept.lean) record what each `_verify` established (`Released`, `Consented`). The acceptance check runs after the release verifier call, so it is stated on a state with the entry's storage and every nonempty code. [ResetLsf](ResetLsf.lean) specializes both answers to leanSphincs-f signatures of the model digests, for a built-in or configured leanSphincs-f profile, or a code collision at the pinned address.

## Storage and authority

[ResetFacts](ResetFacts.lean) follows the second plan copy, the issuer's history root (edit's [`historyRun`](../edit/EditHistoryRoot.lean)) and the two authorization facts. [ResetBegin](ResetBegin.lean) follows `_begin`: the plan hash, `_era`, `_planHash`, the successor profile's status word (admission era in the low 64 bits, retirement flag kept), the `Reset` and `Configured` events, and then edit's `installRun` for the first group update and manager registration. The stamp binds the previous issuer stamp, the new context and both authorization facts. The history root records the issuer's prior root, the successor stamp and the block's timestamp. [ResetFinal](ResetFinal.lean) decodes the successor row and runs the final manager check against the written state.

[ResetEffect](ResetEffect.lean) proves the new era with the creation time kept, `_rootWritten` set when the successor is row 0, the plan hash, the admission tag, the new era's head (digest `firstHash`, epoch zero, one write), the packed successor row, a nonzero stamp, the dated history root and the storage outside the touched slots. [ResetRepresentation](ResetRepresentation.lean) proves the read set represents a fresh book with exactly one manager. Other rows may still contain bytes; their older era makes them inactive, and after a reset no row is the computed genesis row. Only the successor profile is admitted in the new era, and permanent retirements survive.

[ResetBridge](ResetBridge.lean) and [ResetMember](ResetMember.lean) connect the two approvals to the [deadline model's](../../Flat/Agile/Deadline.lean) reset step at the block's time and the represented successor, including execution through the member. [ResetSigner](ResetSigner.lean) proves the release right in model terms and uses reachability to rule out a WOTS payment key as the releasing credential. [ResetGrant](ResetGrant.lean) turns both verifier answers into the oracle's checks: the issuer's profile at the entry state, the successor's at the state of the acceptance check. Both checks use the pre-reset catalog.

## Events

[`reset`](ResetProof.lean) tracks the incoming logs through both signatures, the reset and registration, and the final manager check. With local slot separation and an empty successor head, [`effect`](ResetEffect.lean) identifies the raw values with the submitted plan and first group update. [`member_logs`](ResetMember.lean) transports the result through proxy forwarding. Each event comes from the member address, and the frame appends exactly this list (`resetLogs`).

| Event in order | Topics after the signature | Data |
| --- | --- | --- |
| `Reset` | Successor era, new plan hash | Empty |
| `Configured` | Successor profile ID | ABI true |
| `Installed` | Successor stamp, issuer stamp at entry | 128 bytes encoding the new context, release fact, acceptance fact and block timestamp |
| `Written` | Successor row, successor stamp | Six 32-byte words encoding profile ID, commitment, three zeros and rights 3 |

## Journal replay

[ResetOpening](ResetOpening.lean) relates both stamp topics to the [reference journal](../../Flat/External/Update.lean) with edit's journal definitions (`Edit.mix`, `Edit.refAt`, `Edit.Linked`). A reset emits one link (`reset_emitted`): from the issuer's old registration to the origin of the new plan, with the release and acceptance facts. [`replay_eq`](ResetOpening.lean) shows that replaying this link gives the stored stamp (`newStamp`), given the plan hash and the history head at the new origin and the replayed issuer stamp. [`reset_replay_logs`](ResetOpening.lean) expresses the four events (`resetEvents`, equal to `resetLogs` by `resetLogs_eq`) with the replayed predecessor and successor stamps. [`reset_journal`](ResetOpening.lean) extends the history by the link and keeps `Linked` for the new book, whose only live row is the successor's. [`reset_step`](ResetOpening.lean) is `reset_bridge` for a given acceptance witness `x : Acceptance s b` (any witness, for example `acceptance` of `Authorized`); `reset_journal` takes the context at that witness's state, as edit's `edit_journal` takes it at the checked state.

## Premises

* The old storage represents the requested rows and schemes of a reachable model state under a codec with mapping slots (`c.slot = mapSlot`), the member's genesis key, stamp and plan (`GenesisOf`). The read set covers the signer and the successor's scheme.
* Head codec: `GenesisHead` (the codec's head of the genesis group is `_head`'s computed genesis head) and `HeadCodec` (the successor group's single write has head `firstHash`, an empty group head zero). They replace the old `c.head = Edit.historyHead` and are weaker: edit's history codec satisfies both ([`genesisHead_of_history`, `heads_of_history`](ResetRepresentation.lean), from `Edit.historyHead_genesis`, `Edit.historyHead_single` and `Edit.historyHead_empty`), so a caller with `c.head = Edit.historyHead` (as `Edit.Context.head`) discharges them.
* The touched slots are separate as specified in `Separated`, and the successor group's head in the new era is blank. For the selected observations, `Frame` requires separation from unrelated reads, old row and admission tags no greater than the prior era, blank group heads in the new era and consistent scheme identification. These are local storage and history premises.
* Profile environments (`ReleaseEnvironment`, `AcceptEnvironment`) agree with the model oracle for the two checked profiles, and the verifier interpretations (`ReleaseSound`, `AcceptSound`) say that an accepted reply signs the model's statement for that role with that role's deadline. The member theorem also requires the forwarding conditions and a clean delegated execution. Calldata is shorter than 2²⁵⁶ bytes.

This is a one-call result. It does not show that the new key remains available, that a reset propagates between chains or that a restored device cannot reuse a one-time key.

## Changes for 05870c16

Statements whose meaning changed, and why:

* `Authorized`: two signed deadlines (`releaseOpen`, `acceptOpen` and their 64-bit bounds), `Power` over `rowView`, `Guarded` (era step over the effective era, material, reusable profile word, distinctness), both proof-slice bounds. The contract checks two `Expired` conditions and reads `era()`.
* `Released`/`Consented`: `VerifiedAt`-based (shared `_verify`), with the role's deadline in `resetHash`; `Consented` is over a state with the entry's storage and nonempty code.
* `Applied`/`Effect`: slot 0 packs era, creation time and `_rootWritten`; the status word packs admission and the retirement flag; rows are packed; the dated root uses the block's timestamp; the successor head is the new era's stored head.
* `final_manager`: `cdw s 68 < 2^128 ∧ Manager s d (row)` (the old `CheckedManager` wrapper is not ported).
* `modelDigest s c m g role deadline`: the digest body ends with the deadline; `Signer.digest` is for every role and deadline.
* `action s m`: `Deadline.Action.reset` with both `Signed` deadlines; `step` and `reset_bridge` give `Deadline.step e (domain s) now m (action s m) (heir s) = some (next s m)` for a time within both deadlines and the successor a manager under `e.signing (action s m)`.
* `reset_bridge`: exposes the acceptance check's state `u`; the verifier and profile premises follow retire's form (`Accepts` read as the deadline oracle's `signed`) instead of `Interprets`/`SoundFor`.
* `reset_lsf`: stated in model terms like `configure_lsf` (the issuer's key material and `modelDigest` for each role and deadline, or a code collision at the pinned address) instead of the old `LsfCheck` on the issuer's stored key; the acceptance part is at the state of the acceptance check.
* Restored: soundness is required only for reusable actor keys, as before the port. `Context.sound` and [`grant`](ResetGrant.lean)'s `sound` are `∀ k g, row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false → ReleaseSound … ∧ AcceptSound …` (the old premise); `grant` gets `kind = false` from `Signer.reusable` before it uses `sound`.
* `Frame`: the row tag word is word 3, admission and retirement share one status word, and only the table profile's flag word must be untouched.
* Journal (ResetOpening): `reset_replay_logs` takes the narrow premises it uses (`Separated`, the blank successor head, `c.slot = mapSlot`, `GenesisOf`, the issuer's `RepAt`) instead of the old `Context`; its log list is `resetEvents s prior stamp fact` (four events, the Installed data ends with the block timestamp). `reset_journal` takes an acceptance witness `x` and the context at `x.row` (the old `Context` had no observation state); its history step is `(Deadline.lands step).2` of the deadline step. `replay_eq`'s issuer facts read `rowView` (was `Edit.issuerKey`/`Edit.lookup`). Same conclusions as before.
* History root: `historyRoot(signer)` is edit's [`historyRun`](../edit/EditHistoryRoot.lean) (`Edit.historyOf`); reset's identical copy ResetHistory is removed and `Reset.historyRun` is no longer a separate reset result (it is checked as `Edit.historyRun`).
* Renamed or merged: `prepare` + `verify` + `release` into `release`; `beginPlan` + `install` into `beginRun`; `checked` into `released`/`accepted` (with `release_payload`/`accept_payload`). New: `rowArg`, `finish`, `planCopy`, `root`, `digest_law`, `can_release`, `first_head`, `genesisHead_of_history`, `heads_of_history`, `reset_step`. Removed: ResetRoot and ResetInstall (superseded by ResetCopy and edit's `installRun`), ResetBeginHash, ResetDigestDomain, ResetDigestHead, ResetRelease, ResetEffectDefs.
