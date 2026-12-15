# Changing the signing scheme with a single manager

[Migration.migrate](MigrationSequence.lean) constructs three successful executions from PC zero of the pinned implementation. Only one manager row is needed. It must have MANAGE and ROTATE, global scope and a valid rights mask. The proof allows other rows, including rows that still depend on the old profile.

| Step | Authorization and result | Sufficient gas at implementation entry |
| --- | --- | ---: |
| [Enable](MigrationConfig.lean) | The old manager admits a fresh reusable profile. The manager's row, stamp and descriptor are unchanged. | 3,700,000 |
| [Rotate](MigrationHandover.lean) | The same row authorizes its own replacement. The successor proves possession. Its material and nonzero registration stamp are read back, with unchanged rights and scope. | 7,500,000 |
| [Retire](MigrationConfig.lean) | The successor authorizes retirement of the original profile against the new registration. The successor stays active. | 3,700,000 |

[Holds](MigrationState.lean) records the current lookup, MANAGE bit, admission and exact descriptor at each interruption point. With the corresponding code present, `Holds.usable` derives the compiled manager precondition. [Rotation.prepare](MigrationRotate.lean) derives the self-edit preconditions from the previous manager and new admission. These steps use [Catalog.succeeds](../catalog/CatalogSuccess.lean) and [Update.succeeds](../actions/UpdateSuccess.lean). Neither manager is tied to a specific signature algorithm.

## What must be supplied

The three transactions can be separated in time. `FollowUp` requires the caller to supply the next well-formed signed frame after each successful result. `Continues` requires the same member address and chain, and the next call must see exactly the storage returned by the previous one. External state can change. Each call needs the specified deployed code, valid ABI widths, available gas, exact positive adapter answers and applicable storage separation. Rotation also needs room for the group counter and nonzero fact and registration hashes. The proof constructs each success and shows its outcome is unique.

A fresh profile is provably distinct from the admitted one. Distinct profile IDs alone do not establish independent cryptographic algorithms. The old manager must still work when authorizing rotation. The theorem does not establish key custody, inclusion, recovery from lost keys or progress through concurrent writes.

## Consequences and limits

* [again and blocked](MigrationSequence.lean) show that the same successor can authorize a further admissible configuration and that another configuration of the retired ID cannot succeed from the resulting storage.
* [permanent](MigrationRetired.lean) uses the generic configuration bridge and [Agile.retired](../../Flat/Agile/Safety.lean). Under the bridge's representation and verifier assumptions, every later model state keeps that scheme retired. Even a surviving row on that scheme cannot supply a counted approval.
* [The Safe regression](../../../../contracts/test/flat/FlatSafe.t.sol) runs both directly and through a 45-byte member on Safe 1.4.1 and 1.5.0. It changes from leanSphincs-f to the original profile, checks refusal of re-admission and a stale device vote, and pays with a replacement device. It checks the unchanged owner and threshold.
* The sequence theorem starts at implementation entry. [Proxy forwarding](../../proxy/README.md) is verified separately. A composed proof of all three proxy calls, including their gas and clean child exits, is still open. The local successor verifier has a test fixture. It has no reference binding in this theorem.
