# What a successful group retirement changes

A device can have several signing keys in one group. Removing the device row alone can leave a sibling tree usable. A successful `retireGroup` advances the group's epoch. The [storage lookup](../../storage/Layout.lean) then rejects every previously live row in that group, including one-time trees. This conclusion requires the member's era and the row's stored tag to occupy different slots from the two updated words.

The storage proof does **not** establish that only an authorized manager can trigger this change. It also says nothing about whether a copied device can produce two signatures or whether another chain has processed the retirement.

## From the actual runtime to two storage words

[Run the implementation check](../README.md#run-locally). It binds the Solidity method `retireGroup(uint128,uint64,(uint64,bytes),uint128)` to selector `0x5fb551ea`, checks the exact deployed code, compiles the modules here and audits 65 retirement and helper conclusions plus ten adapter and verifier results.

[Retire.lean](Retire.lean) proves `retire_effect` for a successful execution starting at PC 0 of the pinned runtime with a fresh stack and memory on a covered fork. The signer and survivor fit in 128 bits, the target group fits in 64 bits, and the issuer belongs to a different group. For the executing account, let `era` be the low 64 bits of slot 0, or 1 when they are zero (`era()`). Compute `slot` as follows, with each argument encoded as a 32-byte big-endian word.

```text
outer = keccak256(era || 2)
slot  = keccak256(group || outer)
```

| Member storage | Proven final value |
|---|---|
| `slot` | Zero digest |
| `slot + 1`, bits 0–63 | Previous epoch plus one, strictly below 2⁶⁴ |
| `slot + 1`, bits 64–127 | Zero writes |
| `slot + 1`, bits 128–255 | Unchanged padding |
| Every other word in the executing account | Unchanged |

Slot arithmetic wraps at 2²⁵⁶. The word-level result needs no collision assumption. The proof excludes successful rollover at the maximum epoch. It makes no claim that an invocation will succeed or how much gas is sufficient.

* [Front](RetireFront.lean) follows the dispatcher. [Decode](RetireDecode.lean) inverts the fixed-width argument checks and finds the `Signed` struct; its deadline and the dynamic proof slice are read where the body uses them.
* [Calls](RetireCalls.lean) checks a closed set of internal helpers. It proves they cannot successfully halt the frame in place of returning, and `silentCall` proves that a closed subset (`LogSilentSet`) emits no log. Blanc's checked frames preserve the caller's stack underneath each helper. [Body](RetireBody.lean) uses these results to follow `_manager(signer)`, `_current(deadline)`, the different-group check, the signer's row and the digest up to the verifier call (`beforeVerify`, and `untilVerify` in [Retire](Retire.lean)).
* [Hash](RetireHash.lean) proves that both words of each hash input overwrite scratch memory. [Stores](RetireStores.lean) follows `era()`, `_head`, the checked `epoch + 1`, the nested mapping location and the two SSTORE instructions (`storeHead`), and the log and return (`emitTail`). [Write](RetireWrite.lean) joins them with the survivor check (`afterVerify`). [Packing](RetirePacking.lean) states the effect on the two words.
* `member_retire` gives a corresponding successful [proxy](../../proxy/README.md) execution with this same storage result. It requires the exact target and runtime, a clean delegated execution and the forwarding proof's fork, depth, size and gas premises.

## Group retirement log

[`retire_logged`](Retire.lean) proves that a successful call appends exactly one [`GroupRetired`](RetireStores.lean) after the survivor check. The topics are the compiled signature hash and the requested group. The 32-byte data word encodes the new epoch read back from storage, equal to the previous epoch plus one. No registration link is emitted. [`member_retire`](Retire.lean) preserves the incoming log list and appends the same event at the member address. Selecting committed frames, complete logs, ordering and finality remain [external obligations](../edit/README.md#member-logs).

## From words to signing authority

[Rows](RetireRows.lean) specializes the storage codec to the actual mapping hash. The word separations below are local assumptions about the queried locations.

* `retire_live` requires only separation of slot 0 and the row's era and epoch tag (row word 3) from the two head words. The previous live lookup supplies its own epoch bound.
* `retire_group` relates the target head and empty lookup to `Local.result (.retire epoch)`. For a row that was already inactive in the current era, it also requires that its tag (`rowTag`, which also covers row 0's genesis row computed from the member's code) cannot be from a future epoch. Otherwise an arbitrary preloaded tag could become current. A tag from another era needs no epoch bound.
* `other_group` preserves the decoded credential and registration stamp when slot 0, that group's epoch and all five row words are outside the two updated locations. `live_congr` states that a lookup depends only on slot 0, the row's five words and its group's head epoch.

## What the compiled checks establish

[Retire.lean](Retire.lean) proves `retire_checked` from the same execution premises as `retire_effect`. Its conclusion contains both the write result and `Checks`. The latter records a pre-state issuer check, the block time against the signed deadline, an invocation of the verifier and a post-state survivor check. The proxy theorem carries the checks in the delegated context and the storage result back to the member.

* [Manager](RetireManager.lean) and [Gate](RetireGate.lean) follow both uses of the same compiled helper `_manager`. It calls `rowAt` with the supplied row, tests the low bit of the returned rights and calls `active` on the returned profile ID. `manager_check` states the result about storage and code, not memory: `Manager s b row` says that `rowAt`'s row (`rowView`) has the manage bit and an `Active` profile. `Active` is `Gate` and `Observed`. `Gate`: the status word in the mapping at slot 5 has the current era as its admission tag (or the profile is leanSPHINCS-f in era 1, the genesis profile) and a clear retired byte. `Observed`: for a built-in profile, the pinned verifier's code hash; for a stored profile, the six fields in the mapping at slot 4 pass `Profiles.present` (plain, undelegated adapter and dependency code of the pinned hashes).
* [Slice](RetireSlice.lean) derives the deadline, the offset and the length of the proof from the `Signed` struct in calldata. [Body](RetireBody.lean) follows `_current`, which reverts when the block time is after the deadline, the second issuer lookup and the digest helper for the supplied signer, target group and deadline. The result of that helper is passed to the verifier with index zero and the same proof slice.
* [Verify](RetireVerify.lean) follows `_verify`: the status word (admitted in the current era, not retired), then `checkBuiltin` ([Built-in](BuiltinCheck.lean), with [leanSPHINCS-f](BuiltinLsf.lean), [original leanSPHINCS](BuiltinOriginal.lean), [D6](BuiltinD6.lean) and the shared [ask](BuiltinAsk.lean)) or the table branch. [Load](RetireLoad.lean) loads the table profile. [Check](RetireCheck.lean) rules out a proof longer than 32,768 bytes and requires the profile presence check to succeed. [Encode](RetireEncode.lean) follows the argument writes, CALLDATACOPY and padding. [Answer](RetireAnswer.lean) follows the selector write and the STATICCALL requesting 3,000,000 gas. A successful table call requires a successful call, exactly 32 bytes of return data and precisely the word one. A revert, an empty reply or a longer reply starting with one cannot satisfy those checks.
* `Checks.proof` records the verifier call: the state and memory at `_verify`, the issuer's key there and `Verified` for the digest at index zero (see [below](#what-the-verifier-receives)).

## Where the memory bounds come from

[Dispatch](RetireFront.lean) starts with empty memory. The compiled prologue stores 128 in the free-memory word at 0x40. `Room` records that memory is well formed, the pointer is at least 128 and adding the required number of bytes stays below 2²⁵⁶. The caller proves this for every row read, including the nested stamp lookup. The dispatch proof grants 2²⁰ bytes, more than the total below. No allocator premise remains in `retire_bridge`.

| Path | Conservative address allowance in bytes |
|---|---:|
| Issuer `_manager` (`rowAt`, including a computed genesis row, and `active`) | 8,192 + 768 |
| Body: signing key row, domain, stamp lookup, statement and digest | 24,576 |
| `_verify`: table profile, ABI length, selector, arguments, maximum proof and trailing zero store | 192 + (32 + 4 + 256 + 32,768 + 32) |
| Head update, survivor `_manager` and the log | 16,384 |
| **Total from the initial pointer** | **83,204** |

The allowances are generous: they cover the stale path with an extra blank row and count the entire trailing store even if the proof needs no padding. It bounds the arithmetic used in these allocations. It gives no gas or success guarantee.

[Digest memory](DigestMemory.lean) proves that the nested row lookup and hashing preserve the earlier signing key. [Profile memory](ProfileMemory.lean) proves the profile-presence code can extend memory but cannot change its bytes. [ABI memory](AbiMemory.lean) follows the rounded end pointer. The STATICCALL output window starts at zero and takes at most 32 bytes, so it leaves the free-memory word intact for the survivor check.

## Row memory and the signed digest

[Memory](RowMemory.lean), [Load](RowLoad.lean) and [Lookup](RowLookup.lean) prove `rowLookup` for the compiled `rowAt` with the space established by its caller. It preserves the state. Row 0 of era 1 while `_rootWritten` is clear is the genesis row: when `_created` is set, `rowAt` computes it from the member's own code (`_genesisMaterial`: the 32 bytes after the proxy when the member's code is 77 bytes long, read with EXTCODECOPY) and `_genesis` (plan hash, genesis head, context and stamp), and when `_created` is clear it is the empty row. Any other row is read from four words starting at `keccak256(rowId || 3)` and, when the packed built-in code is zero, a fifth word with the profile ID. The result (`rowView`) is blanked unless its era and epoch match the current era and the stored epoch of the row's group. The words at the returned pointer hold the key pointer, stamp, era and epoch, and the six words at the key pointer hold the profile ID, material, scope, start, height and rights (`RowAt`).

[RowLaw](RowLaw.lean) connects this layout to `Storage.live`. For a live row, `row_corresponds` identifies the profile, management bit, stamp and key material. For reusable keys it also proves that the stored height is zero. For an inactive row it gives the blank data. For the computed genesis row it needs the codec to name the key in the member's code and the stamp `_genesis` computes (`GenesisOf`). `read_law` turns a manager inspection into these facts. The bridge derives the manager's row observation for the issuer before the write and the survivor after it.

[Hash inputs](DigestHash.lean) and [Digest memory](DigestMemory.lean) prove `digest_bytes` for the compiled retirement digest helper. Each field below occupies one 32-byte big-endian word. The version word is the fixed hash of the UTF-8 bytes of `Winterlock.flat.v1`.

```text
domain = keccak256(version || chainId || memberAddress || planHash)
body   = keccak256(targetGroup || oldTargetEpoch || deadline)
digest = keccak256(domain || 3 || signerRowId || stamp || body)
```

The compiled code reads the stamp again using the signer's row, so a stale row contributes zero. The epoch in the body comes from the target group before retirement. The two groups can have different epochs. In era 1 before the first reset the plan hash is computed from the genesis key. Under the representation, epoch and genesis premises, [`digest_law`](DigestProof.lean) identifies the result with `modelHash` for the issuer's registration and the signed deadline. Equality follows from the bytes and requires no hash injectivity.

## What the verifier receives

`_verify` first requires the key's profile to be admitted in the current era and not retired. A built-in profile (a nonzero built-in code in the profile ID) is checked in place by `checkBuiltin`: the pinned verifier's code hash must match, then the verifier is called. Any other profile is loaded from the table, must pass `Profiles.present` and its adapter is called. [Verify](RetireVerify.lean) proves `verifyRun` for entry 122 and records both branches in `VerifyAt`. [Payload](VerifierPayload.lean) turns the record into `Accepts`, a statement about the state with no memory in it.

| Profile | What `Accepts` states |
|---|---|
| Built-in code 1 (leanSPHINCS-f) | Index and height zero modulo their widths, a proof of 4,660 bytes, and the pinned verifier answered with exactly one word equal to one on `key ‖ digest ‖ proof` |
| Built-in code 2 (original leanSPHINCS) | Index and height zero, a proof of 5,684 bytes, and the pinned verifier's first answer word is one on its ABI input with the key split in two halves |
| Built-in code 3 (WOTS D6) | Height 1 to 64, the index below 2^height, the root and seed read from the proof, the key equal to their hash, and the pinned verifier answered the root on the chains |
| Table profile | A proof of at most 32,768 bytes, and the adapter in the profile answered exactly one word equal to one on the canonical input below |

The canonical adapter input for a table profile:

| Offset from the start of child calldata | Contents |
|---|---|
| 0–3 | `0x4cb63b89`, the selector for `verify(address,bytes32,bytes32,bytes32,uint64,uint8,bytes)` |
| 4–99 | Dependency address padded on the left, profile parameters and issuer key material |
| 100–195 | Canonical retirement digest, zero index and zero height |
| 196–227 | Offset 224 from the first argument to the dynamic bytes |
| 228–259 | Proof length in bytes |
| 260 onward | Exactly the decoded proof slice, then zero bytes to the next multiple of 32 relative to the start of the slice |

[Receipt](RetireReceipt.lean) packages the call in `Invocation`: the state and memory at `_verify`, the issuer's key in that memory (`RowAt`) and the `Verified` record for the digest at index zero. This is a proof witness. It introduces no on-chain receipt, event or extra call. `invocation_key` identifies the key words with the issuer's credential (verifier ID, material, height zero for a reusable key), `invocation_profile` the profile with the credential's stored profile, and `verifier_payload` states `Accepts` for the issuer's profile, key material, model digest with the signed deadline and the decoded proof. It needs the proof slice to end below 2²⁵⁶ (`span`, from `Checks.span`), which the D6 branch uses to read words of the proof.

[Selector](AbiSelector.lean) and [Wire](AbiWire.lean) show that the selector write preserves all 28 overlapping argument bytes. [Arguments](AbiArgs.lean) and [Payload](AbiPayload.lean) derive the complete input, including zero-length and word-aligned proofs. The input excludes the internal memory length word and any extra bytes after the padded proof.

The EVM call evidence includes a successful child execution and the answer words above. The target address alone does not establish which code implements the cryptography. The EVM model allows delegated code resolution. The profile and verifier laws below still matter.

## Which code was checked

[Presence](PresenceCheck.lean) follows EXTCODESIZE and EXTCODEHASH. Success requires nonempty adapter code of the expected hash. The dependency address and expected hash must both be zero, or the address must be nonzero with nonempty code of its expected hash. [Profile](PresenceProfile.lean) connects these tests to the profile in storage. [Environment](PresenceEnvironment.lean) derives the model presence law from registration and the model’s digest and observation functions.

[Verifier code](VerifierCode.lean) (`verifier_code`, `verifier_direct`) proves the same runtime checks at the actual call site, with the observation lemmas in [PresenceVerifier](PresenceVerifier.lean). A stored code hash does not identify the executed code under delegation. `VerifyAt.observed` gives the observed profile at the call, and `VerifyAt.builtin_direct` shows that the pinned verifier of a built-in profile is not a delegation designator unless its pinned hash collides with a designator's hash.

## Which keys may manage

[Enrollment](Enrollment.lean) proves every reachable model state has only globally scoped, reusable managers, including after reset. The bridge uses a model history from an initial plan. Establishing that the deployed history corresponds to that run remains a separate proof.

[Validation](EnrollmentValid.lean) follows the compiled `_valid` helper given its entry stack and allocation space. It checks the active profile, nonzero material and rights range. A one-time profile requires height 1 through 64, transaction rights alone and nonzero scope. A reusable key requires zero height and start. Management and recovery require zero scope. [Credential](EnrollmentCredential.lean) transfers these policy facts to a decoded row when scope, height and rights match. The [path proof](../operations/README.md) places validation before the eleven-write edit path. The [edit proof](../edit/README.md) derives the allocator bounds, follows the shared calldata offset and proves the six written fields, stamp and tags for non-deletion edits. The verifier and enrollment proofs preserve the issuer data used to construct the registration link. The [edit authorization proof](../edit/README.md#what-the-verifier-checked) reuses the verifier ABI and profile checks for the grant and optional possession calls.

## What the reusable verifier proves

[`retirement_lsf`](AdapterLsf.lean) starts at PC 0 of the owner. It takes a successful retirement, calldata shorter than 2²⁵⁶ bytes, `GenesisOf`, a represented reusable issuer and the matching target epoch. The issuer's profile must be built-in profile 1 (leanSphincs-f, the genesis profile) or a table profile with the exact leanSphincs-f code identities at the call site (`LsfPins`). The proof then derives one of two outcomes.

* The submitted signature has length 4,660, and the leanSphincs-f reference algorithm accepts it for the represented issuer's key and the model's retirement digest with the signed deadline.
* Otherwise there is a real Keccak collision: the code at the pinned verifier address differs from the verified 1,284-byte runtime but has the same hash (`KeccakCollision`).

The built-in route needs no code premise. `lsf_pinned` checks in the kernel that the Keccak hash of the verified runtime equals built-in profile 1's pinned hash, and `VerifyAt.lsf_code` turns the runtime's hash test into "the verified code, or a collision". For the table route, both calls must go to ordinary addresses outside the precompile set on a covered fork, and the byte lengths exclude delegated code at both addresses. The execution theorem assumes neither forwarding behavior nor a model verification result. It gives no unforgeability or device custody guarantee. `adapter_lsf_sound` gives `VerifierSound` from the route and an oracle that is the reference algorithm on the model digest with the deadline.

### From the adapter ABI to the verifier

[Adapter input](AdapterForward.lean) identifies the intended slices in the canonical message. The 480-byte [Solidity adapter](../../../../contracts/src/flat/Profiles.sol) keeps the typed decoder. Its terminal assembly writes two words and copies the signature once from calldata. Every path returns directly, so Solidity never resumes with its free-memory pointer overwritten.

| Verifier input offsets | Length | Source in adapter calldata |
|---|---:|---|
| 0–31 | 32 | Key at byte 68 |
| 32–63 | 32 | Digest at byte 100 |
| 64–4,723 | 4,660 | Proof at byte 260 in a canonical call |

[Decoder](PackedDecode.lean) follows the compiled ABI decoder and its stack permutation. [Input](PackedInput.lean) checks the dynamic offset, bounds and memory contents. [Call](PackedCall.lean) rules out a true result on the early rejection paths or a failed nested call. [Forwarding](PackedProof.lean) applies these results to a kernel-checked lift of the exact adapter. This discharges `ForwardsPacked` in [Adapter execution](AdapterRun.lean).

A successful nested call suffices for the [verifier runtime proof](../../../lsf-evm/LsfEvm/Main.lean) to derive the return word one and reference acceptance. Interpreting the model's deadline oracle as that algorithm for the key and statement gives `VerifierSound` (`adapter_lsf_sound`). The [adapter tests](../../../../contracts/test/flat/FlatAdapter.t.sol) separately exercise noncanonical dynamic offsets, invalid arguments, failed calls, empty, short and oversized replies, and incorrect return words.

## Connecting the checks to the model

[Bridge](RetireBridge.lean) proves `retire_bridge`: a successful execution at PC 0 gives `Retired`, the block time at or before the signed deadline, and inspections of the issuer before and the survivor after the call. For every codec, model state and oracle that satisfy the interpretation laws below, it derives `Authorized` and the successful model step. The core is `retire_model`. The model is the deadline model (`Flat.Deadline`): the action is `.edit era request ⟨deadline, proof⟩ []` with the signed deadline and the decoded proof bytes, `now` is the block time, and `Deadline.step` accepts only when `now ≤ deadline`, which `_current` establishes. The signature check of the model then takes the deadline as part of the signed message (`Env.signed`). [Authority](RetireAuthority.lean) derives both manager predicates and the survivor's different group. In particular, if the survivor were in the target group, the new epoch and the historical tag bound would make that row inactive. This contradicts the management bit derived from the returned row.

[Model](RetireModel.lean) proves `model_step`, `preserve_lookup` and `Retired.step`. The lower-level lemmas take `Authorized` as a premise. The bridge supplies it and preserves `Rep` for the specified lookups. The read set must cover the relevant issuer and survivor lookups and all observations needed by the client theorem.

| Remaining obligation | What still needs proof |
|---|---|
| `TargetEpoch` | Establish that the target's stored pre-state epoch agrees with the model, even when no target row is live. |
| `GenesisOf` | The codec names the genesis key in the member's code, its stamp and its plan as `_genesis` computes them, and the genesis key is nonzero. The bridge needs it at the state before the call and derives it after the call. |
| `ProfileEnvironment` | Establish the registered descriptor hash at the observed ID and interpret the model digest and observations using the stored profile and code. |
| Model history | Connect construction, installation and the other compiled transitions to a reachable model state. This supplies canonical manager rows. |
| `VerifierSound` | Interpret the model's signature check: a proof that the issuer's profile accepts (`Accepts`, built-in or table) for the key material and the model digest with the deadline signs the model's retirement statement with that deadline. For leanSphincs-f this follows from the reference verifier; other profiles need their own argument. |
| Calldata length | `retire_bridge` assumes calldata shorter than 2²⁵⁶ bytes, which every transaction and call frame satisfies (Blanc's `FreshEntry.lengthBound`). With it, entry 121's bound checks give `Checks.span`: the decoded proof slice ends below 2²⁵⁶. Without it CALLDATASIZE wraps and the signed check can pass a wrapping slice. |
| `Rep` and `Lookup` | Supply pre-state representation, lookup coverage, local slot separation, historical bounds, zero digest for a cleared group and stable commitments for untouched rows. |

## Changes from the previous retirement proof

The new runtime (`FlatSafeOwner` at 05870c16) signs a deadline with the proof (`Signed{deadline, proof}`), computes row 0's genesis row from the member's code, packs admission and retirement into one status word, adds built-in verifiers checked in place, and routes `_manager` through `rowAt` and `active`. Results changed as follows.

Restated, same name and role:

* `rowLookup`: `rowAt` with the computed genesis row and four or five stored words (`rowView`), Room and Keeps instead of `Space`.
* `manager_check`, `Manager`: `Manager s b row` is a statement about `rowAt`'s row and the profile's `Active` status (Gate and Observed), not an execution witness about memory.
* `digest_bytes`, `digest_law`: the digest hashes `(group, epoch, deadline)`; `retirementHash` and `modelHash` take the deadline; `digest_law` speaks about the bytecode value `retireDigestWord` and needs `GenesisOf`.
* `row_corresponds`, `read_law`: new premise `GenesisOf` (genesis key, stamp and plan the codec names, nonzero key); `read_law` is stated about `rowView`.
* `retire_live`, `retire_group`, `other_group`: the era/epoch tag is row word 3 (was 4); history premises use `rowTag`, which covers the computed genesis row.
* `model_step`, `preserve_lookup`, `Retired.step`: `Lookup` has one `status` field instead of `admission` and `tombstone`.
* `manager_pair`: `Inspection` fields are `state`, `same`, `bit`, `gate`, `observed` (no memory pointer).
* `retire_logged`, `retire_checked`, `retire_effect`, `member_retire`: `Checks` adds `current` (block time at most the deadline), `deadline` (below 2⁶⁴) and `span`; `proof` holds `Verified` for the key in memory. `Retired` adds `code` (accounts with code keep it). `member_retire` accepts the proxy runtime for any key.
* `invocation`, `invocation_key`, `invocation_profile`, `verifier_payload`, `verifier_of_answer`: `Invocation` records the state, memory and key at `_verify` and `Verified`; `verifier_payload` states the memory-free `Accepts` (built-in or table); `verifier_of_answer` takes `VerifierSound` (replaces `AdapterSound`) and concludes the deadline oracle `e.signed`.
* `retire_bridge`: the deadline model (`Deadline.step` at the block time with `action s m g`), the conclusion adds `time ≤ deadline`, the `Invocation` witness is no longer exposed, new premises `GenesisOf s b c` and calldata below 2²⁵⁶, `VerifierSound` instead of `AdapterSound`, `ProfileEnvironment` with `e.votes`.
* `profile_law`, `presence_check`, `observed_profile`, `presence_memory`, `verifier_answer`, `wire_bytes`, `args_bytes`, `payload_bytes`, `enrollment_*`, `canonical_*`, `ValidEnrollment.*`, `adapter_dependency`, `adapter_packed`, `forwards_of_run`: see the sections above; `enrollment_valid_frame` needs `Room M f (1344+n)`.

* `verifier_code`, `verifier_direct` ([VerifierCode](VerifierCode.lean)): restated on the `Invocation` record. `verifier_code` gives `ObservedMatches` at the pre-state for the credential's profile on both routes and has the new premise `GenesisOf`. `verifier_direct` drops the old delegation premise. For a table profile it gives the child message with the adapter's stored bytes and the canonical input with the deadline digest, because the presence check rules out delegation. For a built-in profile the pinned verifier is not a delegation, unless a designator hashes to the pinned hash (`DesignatorHash`).
* `lsf_of_answer`, `adapter_lsf_verify`: same roles. `adapter_lsf_sound` now concludes `VerifierSound` from an `LsfRoute` (built-in 1 with the verified code, or `LsfPins`) and the deadline oracle read as the reference algorithm. `retirement_lsf` gains the premises calldata below 2²⁵⁶, `GenesisOf` and the route (built-in 1 or a pinned table profile). It concludes a 4,660-byte proof that verifies against the model digest with the signed deadline, or a `KeccakCollision` with the verified runtime. It no longer has an `∃ Invocation`, and the pins are stated at the pre-state.

Dropped: `verifier_binding` (the old `_verify` frame; `verifyRun` replaces it), `invocation_encoding` (folded into `verifier_payload`).

Added: `profileRun`, `builtinProfileRun`, `presentIdRun`, `presentRun`, `plainRun`, `presentScratch`, `activeRun`, `Active.state`, `observed_law`, `askRun`, `lsfCheck`, `originalCheck`, `d6Check`, `builtinCheck`, `check_presence_after`, `builtin_observed`, `verifyAtRun`, `verifyRun`, `VerifyAt.observed`, `VerifyAt.builtin_direct`, `afterVerify`, `Accepts.state`, `VerifyAt.accepts`, `lsf_pinned` (the Keccak hash of the built-in leanSphincs-f image, checked in the kernel). Not printed: `proofSlice_span`, `readSlice_span`, `VerifyAt.lsf_code`, `accepts_lsf`, `KeccakCollision`.

## Exercising the proof boundary

Run `forge test --match-contract FlatRetireTest` in `contracts` after repository setup. The [Forge tests](../../../../contracts/test/flat/FlatRetire.t.sol) use the pinned proxy and implementation with symbolic adapters. They check the head writes, counter limit, rollback, profile status and chain, group and epoch replay. They include a survivor who really was a manager before retirement and loses that status in the same call.

Randomized storage tests populate all five words with nonzero padding, compare every returned field and independently build the digest. They change the era and epoch tags separately and check the blank row and zero stamp. A second test registers the same key twice and confirms that only a signature over the new stamp succeeds.

A separate probe compares the entire verifier input against independently constructed bytes using the member address, chain, plan, registration stamp and previous epoch. Randomized calls place a gap before the dynamic proof and extra bytes after it. A second manager uses a different adapter, dependency and key from the survivor. Its adapter compares the complete input at proof lengths 0, 1, 31, 32, 33, 32,767 and 32,768. Separate tests check the size limit and malformed replies.
