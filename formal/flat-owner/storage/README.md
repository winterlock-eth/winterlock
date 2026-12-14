# Flat member storage

Run `python3 formal/flat-owner/check-storage.py` from the repository root with the pinned Lean and Forge toolchains and cached solc 0.8.28. The script runs entirely locally. It checks each Lean theorem's reported axioms against the model project's allowlist, then compiles a fresh Forge project without the Safe guard or test dependencies.

## What was checked

[Layout.lean](Layout.lean) reads member storage as natural-number words. `RepAt` relates a queried row and profile to [Flat.Agile.State](../Flat/Agile/Model.lean). It checks the era, plan hash, group head, decoded credential, registration stamp, profile phase and the one-time flag of an enabled profile. The history model retains information that cannot be reconstructed from storage alone. Commitments relate those histories to words.

| Solidity storage | Lean interpretation |
|---|---|
| Slots 0–1 | Current era and plan commitment |
| Slot 2 | Head indexed by era, then group. Epoch and write count occupy the low and next 64 bits of the second word. |
| Slot 3 | Five words per row. The row ID joins a 64-bit group and local ID. Scope, start, height and rights occupy bytes 0, 20, 28 and 29 of word 2, counting from the low end. Era and epoch share word 4. |
| Slot 4 | Six words per profile, including adapter and dependency pins |
| Slots 5–6 | Admission era and permanent retirement flag by profile ID |

The script reads the field constants from Lean and compares the slots, offsets, widths and nominal types with both compiler layouts. It also checks that changing a slot, rights offset, mapping key type or counter width fails comparison.

* The packing lemmas cover every bounded input and arbitrary high padding. `tree_permission` and `recovery_permission` translate the respective installation conditions into the model's restricted credentials.
* `bootstrap` proves that the raw constructor postcondition `BootstrapReads` implies the representation of the initial model state for every requested lookup. [Bootstrap.s.sol](Bootstrap.s.sol) exercises that postcondition in an isolated Forge simulation using the example key and an all-ones key. It checks raw member words with `vm.load`, including an independently encoded plan, write digest, registration stamp, empty sibling, empty group and unadmitted profile.
* `configure_catalog` and `reset_catalog` show that the specified updates to admission and retirement slots implement the respective model catalogue changes. The latter requires old admission tags bounded by the previous era. `reset_invalidates` and `retire_invalidates` explain why advancing an era or group epoch invalidates old rows whose packed era and epoch word stays unchanged. `invalidation_witness` applies both lemmas to a live row, changing the head or era while preserving only the required word. The example uses synthetic slot addresses.
* `manager_from_storage` recovers the model's manager witness from a represented live, unrestricted reusable credential with the management bit, an enabled profile and evidence of verifier presence.

## Remaining proof obligations

These are conditional storage results. The [retirement proof](../implementation/retire/README.md) derives the two updated words and conditionally preserves the representation across that operation. The EVM proof must still cover the constructor, other methods, lookup coverage and authorization. `Rep` covers only that set. An empty set would carry no information. For actual EVM storage the word and key projections must use 256-bit values. The proof must also establish finite counters, canonical live keys and correct classification of the verifier type.

`Codec` takes the two-word mapping hash, plan, group and registration commitments as parameters for a fixed owner and chain. The implementation proof must connect these functions to the exact ABI and Keccak computations and account for aliasing on the accessed locations. A profile name must have a consistent one-time flag wherever two scheme names refer to the same ID. Adapter code, verifier behavior, the Safe parser and signature validity are outside these results. The two constructor runs are examples. They provide no universal theorem about creation bytecode.
