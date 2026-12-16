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
