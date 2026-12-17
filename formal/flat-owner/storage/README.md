# Flat member storage

Run `python3 formal/flat-owner/check-storage.py` from the repository root with the pinned Lean and Forge toolchains and cached solc 0.8.28. The script runs entirely locally. It checks each Lean theorem's reported axioms against the model project's allowlist, compares the built-in profile constants in Lean with `contracts/flat-owner.json`, then compiles a fresh Forge project without the Safe guard or test dependencies.

## What was checked

[Layout.lean](Layout.lean) reads member storage as natural-number words. `RepAt` relates a queried row and profile to [Flat.Agile.State](../Flat/Agile/Model.lean). It checks the era, plan hash, group head, decoded credential, registration stamp, profile phase and the one-time flag of an enabled profile. The history model retains information that cannot be reconstructed from storage alone. Commitments relate those histories to words.

| Solidity storage | Lean interpretation |
|---|---|
| Slot 0 | `_era` (bytes 0–7, zero means era 1), `_created` (bytes 8–15, the creation time) and `_rootWritten` (byte 16) |
| Slot 1 | Plan commitment, read only once `_era` is nonzero |
| Slot 2 | Head indexed by era, then group. Epoch and write count occupy the low and next 64 bits of the second word. |
| Slot 3 | Five words per row (`Stored`). The row ID joins a 64-bit group and local ID. Word 0 is the key material, word 1 the stamp. Scope, start, height, rights and the built-in code occupy bytes 0, 20, 28, 29 and 30 of word 2, counting from the low end. Era and epoch share word 3. Word 4 holds the profile ID only for a profile that is not built in. |
| Slot 4 | Six words per profile, including adapter and dependency pins. Built-in profiles are never stored. |
| Slot 5 | One status word per profile ID: admission era (bytes 0–7) and the permanent retirement flag (byte 8) |
| Slot 6 | Dated history root indexed by row ID. Pair it with a live row from the same storage snapshot. |

### Computed genesis

Creation stores only slot 0. Until a write replaces them, the member computes era 1's plan, group 0's head, row 0 and row 0's history root from the key in its own code (the 32 bytes after the 45-byte proxy). The `Codec` carries that key (`genesis`) and row 0's genesis stamp (`genesisStamp`) next to the abstract commitments. The read functions follow the contract:

* `eraOf` is `era()`: the stored era, or 1 when it is zero.
* `planOf` is `planHash()`: the stored word once the era is set, otherwise the commitment to `firstPlan genesisId genesis`.
* `headAt` is `_head`: group 0 of era 1 holds the genesis write while its stored head is all zero and the creation time is nonzero. Its epoch is always the stored one (`headAt_epoch`).
* `live` is `rowAt`. Row 0 of era 1 is the genesis row until `_rootWritten` is set (`genesisRow`). Its tag is era 1, epoch 0 if the creation time is nonzero and the empty row otherwise. Every other row is loaded from its five words. Both pass the same freshness test against the stored head epoch.
* `profileId` reads the profile word or maps the built-in code back to its ID (`builtin_roundtrip`, `profileId_stored`).
* `profileOf` serves a built-in profile from the constants and every other profile from the table.
* `phase` reads the status word. The genesis profile (`genesisId`, leanSPHINCS-f) is admitted in era 1 without a stored tag.
* `historyAt` is `historyRoot`: the stored word, or the date commitment of the genesis stamp and the creation time for the genesis row.

The built-in IDs and descriptors (`lsfId`, `originalId`, `d6Id`, `builtinProfile`) are the constants of `Profiles.sol`. check-storage.py compares them with the manifest's three profiles and requires three altered copies to fail. The Forge script compares the manifest with `Profiles.builtinId` and `Profiles.builtinProfile` and checks each ID against `Profiles.id`.

The five-word row retains its predictable stamp. Installation writes the separate root after assigning the row. Explicit deletion clears both. Group retirement and reset invalidate other rows by epoch and era, so a stale row may still have a nonzero raw history root.

The script reads the field constants from Lean and compares the slots, offsets, widths and nominal types of all 30 fields with both compiler layouts. It also checks that changing the era slot, the offset of `_rootWritten`, rights, the built-in code or the retirement flag, a mapping key type or a counter width fails comparison.

* The packing lemmas (`first_word`, `counters`, `key_fields`, `status_fields`) cover every bounded input and arbitrary high padding. `tree_permission` and `recovery_permission` translate the respective installation conditions into the model's restricted credentials.
* `bootstrap` proves that the raw constructor postcondition `BootstrapReads` implies the representation of the initial model state for every requested lookup. The postcondition is one nonzero creation time in slot 0, empty words everywhere else that is read, and a codec whose genesis stamp is its stamp function at the bootstrap ledger. [Bootstrap.s.sol](Bootstrap.s.sol) exercises it in an isolated Forge simulation using the example key at one creation time and an all-ones key at the largest 64-bit time. It checks the raw member words with `vm.load`: slot 0, an empty plan word, empty heads, rows, profile descriptor, status words and history root. It then checks the getters against independently encoded values: the plan, the write digest, row 0 with its registration stamp, the dated history root, an empty sibling, an empty group and the admission of the genesis profile. It checks that the shared implementation, which has no genesis, reads an empty head and row.
* `configure_catalog` and `reset_catalog` show that the specified updates to the status words implement the respective model catalogue changes. The latter requires old admission tags bounded by the previous era. `reset_invalidates` and `retire_invalidates` explain why advancing an era or group epoch invalidates old rows whose era and epoch word stays unchanged; a reset also ends the genesis row, since it leaves era 1. `invalidation_witness` applies both lemmas to a live row, changing the head or era while preserving only the required word. The example uses synthetic slot addresses.
* `manager_from_storage` recovers the model's manager witness from a represented live, unrestricted reusable credential with the management bit, an enabled profile and evidence of verifier presence.

### Statements that changed with the packed layout

* `inactive_after_reset` has the new premise `1 < eraOf s ∨ id ≠ genesisId`: in era 1 the genesis profile is enabled without a stored tag.
* `retire_invalidates` compares the loaded tag (`rowTag`) instead of the raw epoch and needs slot 0 unchanged, since slot 0 decides whether row 0 is the genesis row.
* `BootstrapReads` and `bootstrap` no longer take the profile and key as parameters: the genesis profile is the built-in leanSPHINCS-f and the key is the codec's `genesis`. `origin` is new.
* `RepAt.writes` and `RepAt.digest` read `headAt`, `RepAt.plan` reads `planOf` and `RepAt.generation` reads `eraOf`.

## Remaining proof obligations

The bytecode proofs must derive the step and preservation of the specified read set for all mutations against this interpretation, including the computed genesis and the built-in profiles. The creation proof must establish `BootstrapReads` for a successful creation. Lookup coverage, consistency of scheme names, local slot separation, generation bounds and the interpretation of the profile environment remain separate obligations. An empty read set would provide no storage information. The constructor simulations are examples and provide no universal theorem about creation bytecode.
