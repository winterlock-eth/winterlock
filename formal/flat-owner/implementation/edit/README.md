# Which key does a successful edit store?

For a nonzero proposed profile, the compiled owner validates the key at calldata byte 68 and uses that same offset for the final copy. The destination is the row selected by the second argument at byte 36. **Two allocator bounds remain to be proved from entry.** No assumption about the old row, the contents of the copied key or the result of a storage write is needed.

[EditProof](EditProof.lean) separates three results.

* `edit_path` starts at PC 0 with the pinned code, a fresh entry, a covered fork, the compiled selector, a nonzero profile and a successful execution. It produces the two internal runs described below. The validation run sees the original storage. The writer's continuation ends with the final storage.
* `Evidence.stored` needs the allocator invariant at the final copy. It proves all six fields read by the [storage codec](../../storage/Layout.lean) equal the corresponding calldata words at the end of the call.
* `Evidence.credential` also needs the allocator invariant at validation. It proves that the stored credential is valid, its reusable or one-time classification agrees with the profile at entry, and any manager is reusable and unscoped. These are credential properties. They do not prove that the issuer had permission to grant the key.

| Field | Calldata byte | Word relative to the mapping slot | Byte offset from the low end |
|---|---:|---:|---:|
| Profile | 68 | 0 | 0 |
| Material | 100 | 1 | 0 |
| Scope | 132 | 2 | 0 |
| Start | 164 | 2 | 20 |
| Height | 196 | 2 | 28 |
| Rights | 228 | 2 | 29 |

## Following the bytecode

[Dispatch](EditFront.lean) decodes both 128-bit IDs and the tuple offset. [Reach](EditReach.lean) preserves the stack below calls using checked frames and the [operation summaries](../operations/README.md). It excludes deletion and follows both sides of the possession check to the same copy. It makes no claim here about which proofs are accepted.

[Copy](EditCopy.lean) checks the width of the narrow fields and copies six words. [Transfer](EditTransfer.lean) tracks the pointer across the [grant](EditFact.lean), [group update](EditAdvance.lean), [domain](EditRelay.lean) and [registration](EditRegister.lean). Each stage proves that its scratch space and allocations preserve the earlier key. [Locate](EditLocate.lean) checks the two words hashed for the mapping slot, using the target and mapping base 3.

[Key](EditKey.lean) composes two full-word writes with four [packed writes](EditFields.lean). One [mask lemma](EditPack.lean) handles all four insertions, including a previous word with arbitrary high bits. [Metadata](EditMetadata.lean) checks that the stamp and tag writes miss the three credential words even under modular slot arithmetic. The event and final manager paths preserve storage.

## Remaining proof obligations

[Space](../retire/RowMemory.lean) requires well-formed memory, a free pointer of at least 128 and room to advance without wrapping a 256-bit address. The two premises refer to specific intermediate memories.

| Entry | Required slack | What uses it |
|---|---:|---|
| `0x1d3d` | 192 bytes | Profile read during validation |
| `0x0f76` | 1,664 bytes | Key 192, grant 128, group update 576, domain 160, link 192, registration input 96, stamp 192 and row 128 |

These are address bounds, independent of gas sufficiency. The next step is to propagate the allocator invariant from the dispatcher through the two row lookups, permission checks, digest and verifier paths, including the optional possession check. The current proof of the prefix tracks stack and storage and leaves memory abstract across those calls.

The proof concerns the three credential words. Establishing live lookup through the era and epoch, the exact registration stamp, preservation of other rows, authority and proof binding, and the zero-profile deletion path remain separate obligations.
