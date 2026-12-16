# Successful edits and resets

[Update.succeeds](UpdateSuccess.lean) and [Recover.succeeds](RecoverSuccess.lean) construct a successful execution from PC zero of the pinned implementation and prove that every execution has that outcome. **7,500,000 gas at implementation entry** suffices for either method. This conservative bound includes up to two 3,000,000-gas verifier calls. Transaction and proxy overhead are separate.

Both proofs start with a fresh writable frame, zero value, a covered fork and the correct selector. They require a complete ABI head, bounded numeric fields, calldata shorter than 2^64 bytes and two [in-bounds proof slices](RecoverEntry.lean) of at most 32,768 bytes each. A verifier used by a branch must give the [specified positive reply](../progress/LiveAnswer.lean) to the exact input within its stipend. The two calls use the original storage. The proof carries the issuer's key, pointer and stamp through both calls.

## Port to runtime 05870c16

Not ported yet. Every `Update*` module imports, directly or through other modules, folders that are being ported by
other helpers (progress `Live*`, construction `BuildAdvanceErase`, catalog `Catalog*`, actions `RecoverEntry*`,
votes `VoteSplitWords`, generations `RegistryState`), so none can be checked before those land. The edit side they
build on is ported in [edit](../edit/README.md#port-to-runtime-05870c16-state-of-this-folder): the old per-block
edit lemmas they used (`Edit.install`, `EditClear`, `EditRelay`, `EditLive`) are replaced by `installRun`,
`deletePath`, `installPath` and `HeadEffect`, so the `Update*` walks of `edit` need rewriting against those, with
the new store order (row words, dated slot in mapping 6, `_rootWritten`) and the signed deadline.

## Editing a row

[Prepared](UpdateAction.lean) requires a current issuer with an enabled profile, the [permission check](../edit/EditPermission.lean) and a grant approval. [Opening](UpdateOpening.lean) reads both rows. A target from an old era or group epoch is empty, even if its underlying storage contains a credential.

| Branch | Additional inputs | Derived result |
| --- | --- | --- |
| [Delete](UpdateRemove.lean) | Occupied target, all-zero key tuple, empty possession slice and a surviving manager | The two encoded hashes match. The group advances, the target lookup is blank, and the manager hint differs from the target. |
| [Install a reusable key](UpdatePossession.lean) | Valid reusable credential and a second approval on the possession digest | The registration binds the grant and possession facts. |
| [Install a one-time tree](UpdateValidDispatch.lean) | Active one-time profile, permitted scope, height and rights, empty possession slice | The credential is installed without a second verifier call. |

[Placement](UpdatePlace.lean) reads the issuer’s history root before writing the target, including when a key replaces itself. The [new commitment](UpdateWriteDate.lean) binds that predecessor, the registration stamp and the execution block number. The success proof requires both the stamp and commitment to be nonzero. [The write and events](UpdateWriteEvents.lean) use the same block number.

Placement accepts the replacement itself as manager when its rights and profile permit that. An existing manager can also survive, including a sibling in the same group. [The proof](UpdateWriteManager.lean) uses preservation of the epoch when the group's digest and write count change. [The final check](UpdateEnd.lean) actually executes on the post-write storage.

For deletion, the forward proof starts with the blank bytes and obtains equal hashes. The reverse implication from equal hashes to equal bytes still needs the [blank-key assumption](../edit/README.md#survivor-and-deletion).

## Resetting the book

[Prepared](RecoverSuccessInputs.lean) accepts a current recovery-only credential or a manager. The new era must fit in 64 bits and advance by 1 through 2³² inclusive over the effective era. The proposed root must use a reusable, enabled profile, have nonzero material and differ from the issuer in profile or material. [Release](RecoverEntryRelease.lean) and [acceptance](RecoverEntryAccept.lean) sign different roles over the plan, each with its own deadline at or after the block's time. [The final path](RecoverFinishInstall.lean) writes the era, plan hash and admission, installs the new manager, records its dated history root and [checks the manager](RecoverFinish.lean). This is cooperative recovery.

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
| [RecoverSuccessInputs](RecoverSuccessInputs.lean) | `Prepared`, `installedManager` | inputs; transfer over the verifier calls; the storage after `_begin` and `_install` |
| [RecoverSuccess](RecoverSuccess.lean) | `body`, `entry`, `succeeds` | body 109; entry 233 (decode, body, `STOP`); the call from PC 0 |

Changed statements and why:

| Result | Change | Why |
| --- | --- | --- |
| `Prepared` | No longer parametrized by an `ApprovalRule`. The head fields become `shape : ResetShape s`. Issuer and successor use the built-in leanSPHINCS-f: a current issuer row (`issuerGate`, `builtinCode = 1`, height 0) and an enabled successor profile (`nextGate`, `nextBuiltin`), two 4,660-byte proofs, the pinned verifier with its pinned code hash (`pinned`) and nonempty code (`verifier`), `Accepts` on the exact bytes `material ‖ resetHash s b role deadline ‖ proof` for both roles. The old `enabled`, `power`, `advance`, `era`, `distance`, `material`, `reusable`, `distinct` become reset's `Power` and `Guarded`. New: `releaseOpen`, `acceptOpen` (block time ≤ each signed deadline), `genesis` and `history` (the computed genesis row 0 and its nonzero dated root), `self` (the owner has code), `releaseFact`, `acceptFact`, `stamp`, `date` (nonzero hashes the contract checks), `separated` and `blank` (for `Reset.effect`). `install : Ready s b` is replaced by these. | Signed deadlines, the era step over the effective era, rows read through `rowAt` with the computed genesis row, registration hashes dated by the block's timestamp. `self` and `verifier` carry the entry's facts over the verifier's static calls, which keep storage and nonempty code only (`Reset.Observed`). |
| `succeeds` | Conclusion: `Reset.Authorized s b`, `factHash 3 issuer.profile ≠ 0`, `factHash 4 next.profile ≠ 0`, `Reset.Applied s b post`, `Reset.Effect s b post`, `Manager s post next.row`, and the result is unique. Gas bound unchanged: 7,500,000 at implementation entry. | `Reset.reset` states the two facts with `Edit.factHash` (was `releaseFact`/`acceptFact`); `Reset.Effect` (era, plan hash, admission, successor head and row) is new and follows from `Reset.effect`. |
| `body`, `entry`, `issuer`, `guard`, `release`, `accept`, `root`, `copy`, `digest`, `encode`, `finish`, `finishBegin`, `finishInstall` | Forward `Reaches` statements with explicit memory bounds (body: 131,072 bytes) and continuations, in place of the old `Room`/`Preserves` forms. `finishBegin` is `_begin` with `_install`; `finishInstall` is `_install` of the successor's root key. | Live's framework. |
| Removed: `Live.Update.stamp_pre`, `Live.Update.date_pre` (were in RecoverSuccessInputs), `assign`, `rootInstall`, `finishPost`, `planCall`, `fill`, `head`, `differentKey`, `Ready.preserved`, `Ready.afterBegin`, `approval`, `approvals`, `opening`, `finishHash`, `finishLogs`, `finishAdmit`, `finishBase`, `Live.SliceFits.cap`, `Live.readAt`, `Live.initHeadRun`, `Live.sealGrant`, `Live.freshSame`, `Live.approveIssuer`, `Live.Preserves.trans`, `Live.Approval.preserved` | No counterpart. | Steps of the old walk; the new walks take them in `issuer`, `guard`, `digest`, `facts` and `finishBegin`, or reset's backward lemmas give them. `stamp_pre`/`date_pre` moved a nonzero stamp across the group-head write; edit's `installStamp` now reads the state before `_install`, so nothing needs moving. |

The digest's group head is update's `headPubAll_fwd`, so the issuer may be in any era and group, including era
1's group 0 while its head is untouched.

Open items: an issuer or successor whose key is not the built-in leanSPHINCS-f (D6 one-time keys as issuer and
configured adapter profiles, which need a `_verify` walk for those profiles in progress).
