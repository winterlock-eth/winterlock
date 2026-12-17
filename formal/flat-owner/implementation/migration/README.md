# Changing the signing scheme with a single manager

[Migration.migrate](MigrationSequence.lean) constructs three successful executions from PC zero of the pinned implementation. Only one manager row is needed. It must have MANAGE and ROTATE, global scope and a valid rights mask. The proof allows other rows, including rows that still depend on the old profile.

| Step | Authorization and result | Sufficient gas at implementation entry |
| --- | --- | ---: |
| [Enable](MigrationConfig.lean) | The old manager admits a profile not yet admitted in this era. The manager's row and the words its check reads are unchanged; the new key reads the enabled profile (the built-in one for a built-in ID, the submitted one otherwise). | 3,780,000 |
| [Rotate](MigrationHandover.lean) | The same row authorizes its own replacement. The successor proves possession. The successor keeps the same rights and scope. Its nonzero dated history root binds the previous root, the successor stamp and the block time. | 7,500,000 |
| [Retire](MigrationConfig.lean) | The successor authorizes retirement of the original profile (its retirement byte is set). The successor stays a manager. | 3,780,000 |

[Holds](MigrationState.lean) records the current row (`rowView`, fresh in the era and epoch), the MANAGE bit, the admission (`Gate`: admitted in this era, not retired) and the exact profile at each interruption point. With the corresponding code present (`PresentFor`), `Holds.usable` derives the compiled manager precondition. [Rotation.prepare](MigrationRotate.lean) derives the self-edit preconditions from the previous manager and the new admission; the survivor check after the edit (`SurvivorAfter`) comes from `_install`'s effect (`Edit.installedLook`). [SurvivorAfter.other](MigrationSurvivor.lean) discharges the same check for any edit, installing or deleting, whose survivor is another existing manager. Its reads (`SurvivorReads`) must lie apart from the edit's writes. The target may be row 0 or in the survivor's group. These steps use [Catalog.succeeds](../catalog/CatalogSuccess.lean) and [Update.succeeds](../actions/UpdateSuccess.lean). Neither manager is tied to a specific signature algorithm: each signature (the enable approval, the grant, the possession proof, the retire approval) is a [VerifyWalk](../progress/LiveVerifyWalk.lean) premise for the signing key's method. [migrate_original](MigrationSequence.lean) and [member_original](MigrationMember.lean) state the switch the Safe regression runs, from the built-in leanSPHINCS-f to the built-in original leanSPHINCS: the walks are `VerifyWalk.lsf` (enable, grant) and `VerifyWalk.original` (possession, retire).

## Calls through the member

[member_migrate](MigrationMember.lean) starts at PC zero of the deployed member for all three calls. [Calls through the member](../member/README.md) states each mutation, both signature methods and the getters at the member's entry one call at a time. Each result includes a deterministic execution of the proxy and its delegated implementation, an empty successful return, and equality of their resulting world states. The manager and the final retirement mark are checked on the outer results. `MemberInputs` supplies the next signed frame after each proxy success. Each link fixes the chain, member address and complete member storage. The next frame can have a different caller and different gas.

[funded](MigrationContinue.lean) gives a sufficient gas budget at proxy entry. For the implementation budget `F` in the table, allow `beforeCost + access + F + floor(F / 63)`. The first two terms cover the proxy prefix with the actual calldata copy and memory expansion, then warm or cold access to the implementation. That gives 3,840,000 plus those costs for each configuration and 7,619,047 plus those costs for the edit. The budget excludes transaction overhead and any outer caller.

The [return proof](MigrationVoid.lean) uses the two decoder and STOP paths and the [returning helper invariant](MigrationReturned.lean). A verifier's return data does not become the enclosing call's output. The [instruction proof](MigrationExit.lean) uses Blanc's error preservation tactics and checks the STATICCALL resume path separately. [reserve and deliver](MigrationProxy.lean) show that EIP-150 withholding covers the remaining 33 gas even if the implementation spends its full stipend. The caller supplies neither a successful child execution nor a clean exit.

## What must be supplied

The three transactions can be separated in time. `FollowUp` requires the caller to supply the next well-formed signed frame after each successful result. `Continues` requires the same member address and chain, and the next call must see exactly the storage returned by the previous one. External state can change. Each call needs the specified deployed code, valid ABI widths, available gas, a signature walk for each signing key and applicable storage separation. Rotation also needs room for the group counter and nonzero authorization, possession, registration and dated history hashes. The proof constructs each success and shows its outcome is unique.

A fresh profile is provably distinct from the admitted one. Distinct profile IDs alone do not establish independent cryptographic algorithms. The old manager must still work when authorizing rotation. The theorem does not establish key custody, inclusion, recovery from lost keys or progress through concurrent writes.

## Consequences and limits

* [again and blocked](MigrationSequence.lean) show that the same successor can authorize a further admissible configuration and that another configuration of the retired ID cannot succeed from the resulting storage (`configure` checks the retirement byte of every target).
* [permanent](MigrationRetired.lean) uses the generic configuration bridge and [Agile.retired](../../Flat/Agile/Safety.lean). For the call's manager inspections and every interpretation of the pre-state (`Config.Context`), every later state of the deadline model keeps that scheme retired. Even a surviving row on that scheme cannot supply a counted approval.
* [The Safe regression](../../../../contracts/test/flat/FlatSafe.t.sol) runs both directly and through a 45-byte member on Safe 1.4.1 and 1.5.0. It changes from leanSphincs-f to the original profile, checks refusal of re-admission and a stale device vote, and pays with a replacement device. It checks the unchanged owner and threshold.
* [member_again](MigrationContinue.lean) proves that a further admissible configuration succeeds through the same member with the manager returned by the sequence.
* These are EVM frame results. The enclosing transaction must commit each change. The proof assumes matching deployed code and fresh frames with available depth. Safe behavior is tested separately. The successor verifier has a local fixture and no reference binding in this theorem.

## Changes from the previous version (2026-12-16)

The proof was ported to the runtime with signed deadlines, rows read through `rowAt` (computed genesis row 0), admission gates and retirement bytes, and built-in profiles.

* `Holds`, `Admitted`: the row is `rowView`; `Admitted` is `Gate` plus the profile word (`profileWord`). `Admitted.enabled` is now `Admitted.active` (with `PresentFor`, the key is `Active`).
* `Continues` has a fourth field `self` (the member's own code is the same; the genesis row is computed from it).
* `Change` (configure) and `Rotation` (edit) take the shapes the decoders accept (`ConfigShape`, `EditShape`), the deadline, `GenesisHashes` and a `VerifyWalk` for each signature in place of adapter approvals; `Change.apart` is `ManagerReads` with `Catalog.Kept`.
* `enable` needs `fresh` (not admitted in this era), `available` (`PresentFor` the submitted profile) and `dependency`; `retire` needs a clear retirement byte. The retirement mark is the byte at bits 64..71 of the status word `mapSlot id 5`.
* `Replaced` names the successor as the row read after the edit (`rowView s d z`); its dated history slot is `mapSlot z 6`, dated by the block time. `rotate` returns `Edit.Answer` (the grant's verifier answer) in place of `Edit.Authorizations`.
* `FollowUp`, `MemberInputs`: the profile argument is gone (it was not used); the next frames take `PresentFor` for the enabled profile (`enabledProfile`); the old key's presence is no longer needed for the edit.
* `MemberCall` has a fourth field `key` (the member runtime is the proxy bytes followed by the 32-byte key, `FlatProxy.runtime key`); `Ready.deployed` and `Ready.image` name it.
* `permanent` is stated over the deadline model (`Deadline.Run`) and the bridge's inspections.
* New: `migrate_original`, `member_original`; `Config.dispatchExit` (MigrationVoid) gives `configure`'s dispatch with the error and output fields for `config_void`.
