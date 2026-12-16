# Stale rows, unused heads and registered profiles

[Reach.member](TagMember.lean) carries storage representation, signed history, live-key height bounds and the following storage facts through a successful call to the member. It uses the actual storage returned by the proxy. The facts cover the selected reads and future group heads.

| Fact | What it rules out |
| --- | --- |
| The row era is at most the current era. | A previously stored row cannot already carry the later era chosen by reset. |
| In the current era, the row epoch is at most its group epoch. | An old row cannot become current when group retirement increments the epoch. |
| The profile admission era is at most the current era. | A previous admission cannot become active merely because reset advances the era. |
| The two head words of each covered future group are still zero. | Reset cannot inherit a pre-existing group history at those slots. |
| Each nonzero admission identifies the descriptor `_profile(id)` returns (six stored words, or the built-in constants). | A successful admission check cannot select an unregistered descriptor. |

These statements allow a later explicit write to the same row or profile. They concern stored credentials. They do not prevent an older off-chain copy of a key from producing signatures.

## Establishment and preservation

[Reach.initial](TagRuntime.lean) and [Registry.initial](RegistryAll.lean) start from the compiled member's deployment postcondition. The initial manager and its profile use era one. Untouched observed tags are zero. [Watched.post](TagAdvance.lean) covers both edit branches, including the cleared target, and all other successful methods. A stale row may have any epoch in an older era.

[Future.post](TagFuture.lean) checks only the chosen later pairs of era and group. Reset can jump over era numbers. The proof protects the head words for eras strictly beyond the one being initialized. [Reset.context_of_history](TagRuntime.lean) constructs the old row and admission bounds and the required zero words from the carried facts. Group retirement can use the epoch bound from [Tags](TagState.lean) for its historical lookup.

[Registry.post](RegistryAll.lean) preserves the identity of old descriptors and uses the exact six writes when a profile is enabled. A reset admits its heir using the checked pre-state descriptor. [Registry.voter](RegistryVote.lean) derives the stored profile ID for a successful signature call. [Registered.environment](RegistryEdit.lean) supplies the registration equality at an inspected manager. The environment still interprets the descriptor hash and live code. Byte identity for reference verification is a separate premise.

## Scope of the layout conditions

Choose the rows, schemes and future group heads needed for the calls in question. The per-call conditions include separation of the locations read from unrelated writes. These include the descriptor slots and future head words that the proof now tracks. A profile's admission era and retirement flag share one status word; retirement sets only the flag byte, so no separation between them is needed.

The result does not assume that every possible mapping key has a distinct slot. It does not extend an existing history to arbitrary additional reads. The [signed history](../history/README.md), commitment and verifier conditions still apply.

## Port to the D17 runtime (05870c16)

Done (checked module by module in the work directory, no warnings): [TagState](TagState.lean), [TagInit](TagInit.lean), [TagCoverage](TagCoverage.lean), [TagConfig](TagConfig.lean), [TagRetire](TagRetire.lean), [RegistryState](RegistryState.lean), [RegistryConfig](RegistryConfig.lean). Results: `Init.tags_of_reads`, `Init.tags`, `Config.tags`, `All.retire_tags`, `Tags.transport`, `Watched.initial`, `Future.initial`, `Future.keep`, `profile_eq`, `Registered.keep`, `Config.registered`, `All.retire_registered`, `Registered.inspection`, `Registered.environment`, `Init.registered_at`.

Changed statements, and why:

- `Tags` and `Future` compare with `eraOf` (a raw `_era` of zero is era one; rows and admissions written in era one carry 1 while slot 0 still holds 0). The row tag is word 3 of the four-word row; the admission bound reads the status word's admitted field (`statusAdmitted`).
- `Registered` reads `_profile(id)` (`profileWord`): a built-in profile comes from code, which hashes to its ID (`Config.builtin_hash`). `Registered.inspection` and `Registered.environment` no longer need a nonzero raw era: the gate's admission is the current era (at least one) or the genesis profile's implicit admission, which is built in.
- `Init.tags`, `Watched.initial`, `Future.initial` and `Init.registered_at` start from the new creation postcondition (`Init.Member.Written`: one word in slot 0) with `Init.Member.Away` / slot-0 separation instead of the old constructor's `Writes`, `Distinct` and `Frame`; the constructor writes no status word or profile any more.
- `Config.tags` and `Config.registered` take the slot codec law, the query's `Config.Frame` and the enable separation (`Separated`) instead of the old `Config.Context` (whose new form carries the bridge's inspections); the separate premise that the admission and retirement slots differ is gone (one status word).
- `All.retire_tags` and `All.retire_registered` take the retirement's per-lookup layout premises (`Lookup`, retire folder) instead of refinement's `RetireContext`, which provides them.
- Moved: `Tags.transport` to TagState; `Future`, `Away`, `Future.initial`, `Future.keep` to TagCoverage; `Registered.inspection`, `Registered.environment` and `Init.registered_at` to RegistryState (their old modules import edit, reset or refinement).
- Dropped: `admission_collision`, `separated_or_collision` (the admission and retirement entries of one ID are one word now).

Second batch (history helper): [TagEdit](TagEdit.lean), [TagReset](TagReset.lean), [TagAdvance](TagAdvance.lean), [TagFuture](TagFuture.lean), [TagRuntime](TagRuntime.lean), [RegistryEdit](RegistryEdit.lean), [RegistryReset](RegistryReset.lean), [RegistryAll](RegistryAll.lean), [RegistryVote](RegistryVote.lean), [TagMember](TagMember.lean), [TagReport](TagReport.lean). Changed statements, and why:

- `Edit.tags` takes the slot codec law, edit's `Separated` and the query's `Edit.Frame` instead of the old `Edit.Context` and found row; its conclusion is over the same codec (the slot function is unchanged; callers move to edit's next codec with `Tags.transport`). New helper `Edit.stored_tag`: a live, non-genesis row view stores the current era and its group's stored epoch in its tag word.
- `Reset.tags_of_effect`: the row premise names the tag word (word 3; was word 4) and the admission premise the status word under `mapSlot`, as the new `Reset.Frame` does. `Reset.tags` takes `Reset.Context s b u c m e reads` (`u` is the state the acceptance check ran on).
- `Watched.post`, `Watched.advance`, `Future.post`, `Registry.post` and `Reach.advance` take `data : s.data.length < 2^256` (the bridges need it). The `SeparateAdmission` premise is gone: configure's context carries the enable separation (`Config.Context.sep`). `pins` is `Signed.Management s b c m` (see [history](../history/README.md)).
- New helper `All.retire_lookup`: the retirement's per-lookup `Lookup` premises from refinement's `RetireContext.layout`, at the issuer the deadline step used.
- `FutureLayout` compares with `eraOf` (as `Future` does).
- `Reset.context_of_history`: the reset context is flat now, so `Reset.Checks` is defined here as that context without `sep`, `blank` and `frames`, which history supplies. Like refinement's `Reset.HistoryContext`, it takes `head : c.head = Edit.historyHead` in place of `genesisHead` and `heads`, which follow from it (2026-12-16). `Reset.Layout` drops its codec parameter and the tombstone field (no tombstone word any more); the row word is 3, the admission word is under `mapSlot`, and `profileFlag` is `profile`, as in `Reset.Frame`.
- `Reach.initial` and `Registry.initial` start from the new creation postcondition (`Installed msg post pk`, `started`, `Init.Member.Away`, the genesis name for `Reach`) at the codec `Init.Member.codec (frame msg) pk Edit.historyHead` and the plan `firstPlan genesisId (keyOf pk)`; the future heads must not be slot 0.
- `Edit.registered` takes edit's `Separated` and the query's `Edit.Frame` instead of the context and read.
- `Reset.registered` drops the premise that the raw era is nonzero (it is zero in era one): the heir's acceptance passed the gate, which gives admission in the entry era (at least one) or the built-in genesis profile.
- `Registry` drops its `live` field (raw era nonzero) for the same reason; nothing needs it.
- `Registry.binding` takes the gate instead of a nonzero raw era and concludes over `_profile(id)` (`profileWord`; was `evmProfile`). `Registry.interprets` concludes `Sign.Interprets s b c e v` (the interpretation moved to signature with the codec; was `Edit.Interprets`) and takes the slot codec law. `Registry.voter` takes `GenesisOf` (prior and the height bound need it) and concludes over `profileWord`. It needs no votes/ module.
- `Reach.member`: the member's code is `FlatProxy.runtime key` (the proxy followed by its first key), no `SeparateAdmission`, `pins` at `c m`.
