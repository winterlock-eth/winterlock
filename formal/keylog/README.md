# Key reservations in Lean

A one-time WOTS key must sign at most one digest. An exact retry is allowed.
Once two independent copies of a key can sign, the contract cannot enforce
this rule across copies. These Lean models cover leaf selection, release after
reservation, storage failure and restart. They use core Lean only.

## Where the models apply

- The [Flat D6 browser wallet](../../app/src/lib/flat-tree.ts) runs against
  local Anvil. Under a Web Lock it reads the tree and usage history, checks the
  transaction and reserves a new use. The [database](../../app/src/lib/db.ts)
  checks the previous sealed descriptor and adds the use in the same strict
  IndexedDB transaction. The wallet reads back the history before signing.
  The Lean browser model abstracts those storage controls. The model assumes
  durable commits and one continuous history for each key.
- [Android](../../android/README.md) has no signing path.
  [Board firmware](../../hardware/board-signer/README.md) is not released. It
  signs with a reusable key and never with a one-time key. Their
  [Flat D6 exercises](../flat-owner/SIGNING.md) are host simulations. The phone
  tests use substitute sealing keys and the board tests use simulated flash.
  Neither qualifies a physical device.

The proofs concern transitions in the models. The TypeScript, Rust, Kotlin,
WASM and device implementations require separate tests. Cryptographic key
separation, deterministic retries and correct digest construction are assumed
when interpreting a modeled name and value as a WOTS key and a typed approval.

## Leaf selection

[Rules](Keylog/Rules.lean) names a key by chain, Safe, tree root and index.
Each nonce has two leaves, selected by the field `slot`. The tree's start
nonce and height determine which indices are in range.

- `Built.oneHash` and `Built.twoVersions` bound a log built by the rules to
  one hash per key and two hashes per nonce in a tree. The browser further
  reserves the second leaf for a cancellation. The two-hash bound alone
  permits two payments.
- `recordSign_ok` shows that a successful request either finds an exact
  match or appends a previously unused key. `recordSign_reused`,
  `record_thirdVersion` and `record_again` cover conflicts and retries.
- [Device.KeylogRule](../device/Device/KeylogRule.lean) compares `pickSlot`
  with the Lean one-time machine. Its `extension` theorem assumes a valid
  capacity and a successful replay of the tree's records into a fresh tree.
  It also checks that writes target free indices and that signatures use
  recorded digests.
- [Vectors.vectors_pass](Keylog/Vectors.lean) checks every outcome and final
  log in the four [shared scenarios](../../core/tests/vectors/keylog.json)
  used by the Python reference and Rust core. The 26 steps exercise examples
  of the rules.

## Overlapping requests and interrupted writes

[Run](Keylog/Run.lean) separates checking, appending and releasing an answer.
Requests can overlap, fail or stop before release. A failed write may leave
arbitrary new records on disk that are absent from memory. Restarts reload
storage. Completed writes persist and existing records never change.
`Safe` requires all released values for a name to agree.

- `app_safe` models exclusive access, insertion only for a free name and
  readback. The three `app_safe_without_*` theorems each remove one control
  while retaining the other two. They concern only the one-value property.
- `memoryLog_safe` and `memoryLog_safe_overlapping` model a memory log that
  refuses duplicate names on insertion and reopening. The Python command
  and session models preserve examples of stopping after failed writes and
  rejecting duplicates on reopen. `unsafe_memory_firstWins` shows why a
  session that continues after a failed write and accepts the first of two
  records can release two hashes.
- [Reservation](Keylog/Reservation.lean) proves `reservation_safe` for an
  atomic insert that refuses a name already in storage. `released_subset_one`
  extends uniqueness to any subset of a safe run's outputs. In
  `splitStore_unsafe` two overlapping checks both see the name free before
  either unconditional write.
- `independentStores_unsafe` applies to every modeled policy, including
  `app`. Two stores can each have a safe run from empty and release different
  digests for the same key. Copying a profile or restoring an earlier valid
  history defeats the shared-history assumption.

## Recovery models

[Phone](Keylog/Phone.lean) models a single writer replacing a complete
line-based log by atomic rename. `File.reads` preserves released records
through interruptions. `File.marked_has_log`, `File.deleted` and
`File.damaged_stays` cover the marker and refusal after damage. A missing
log with no marker counts as empty. `File.exact`, `File.truncated` and
`File.removed` cover canonical encoding, truncation and a removed record
with the original end line. `File.flip` rejects a single changed byte or
exhibits a collision in the record check. These results depend on the
`Format` assumptions. They establish no Android encryption, Keystore or
rollback guarantee.

[Flash](Keylog/Flash.lean) models a NOR flash scan and append algorithm.
A completed write leaves the exact record. A failed write can change
anything from the append position onward. If writes stop until a new scan,
`Flash.restart_finds` recovers the previous records and completed appends
in order, possibly followed by debris. `Flash.goes_on_loses` constructs a
blank header that hides a later successful append if writing continues.
Erasure and whole-image rollback are outside this model.

## Reproduce

```sh
cd formal/keylog
python3 gen/vectors.py
git diff --exit-code -- Keylog/Vectors.lean
lake build
lake env lean test/axioms.lean
```

The listed theorems depend on at most `propext` and `Quot.sound`.
