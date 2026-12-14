# What a successful group retirement changes

A device can have several signing keys in one group. Removing the device row alone can leave a sibling tree usable. A successful `retireGroup` advances the group's epoch. The [storage lookup](../../storage/Layout.lean) then rejects every previously live row in that group, including one-time trees. This conclusion requires the member's era and the row's stored tag to occupy different slots from the two updated words.

The storage proof does **not** establish that only an authorized manager can trigger this change. It also says nothing about whether a copied device can produce two signatures or whether another chain has processed the retirement.

## From the actual runtime to two storage words

[Run the implementation check](../README.md#run-locally). It binds the Solidity method `retireGroup(uint128,uint64,bytes,uint128)` to selector `0xeb616328`, checks the exact deployed code, compiles the modules here and audits sixteen conclusions.

[Retire.lean](Retire.lean) proves `retire_effect` for a successful execution starting at PC 0 of the pinned runtime with a fresh stack and memory on a covered fork. The signer and survivor fit in 128 bits, the target group fits in 64 bits, and the issuer belongs to a different group. For the executing account, let `era` be the low 64 bits of slot 0. Compute `slot` as follows, with each argument encoded as a 32-byte big-endian word.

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

* [Front](RetireFront.lean) follows the dispatcher. [Decode](RetireDecode.lean) inverts the fixed-width argument checks. The dynamic proof slice is extracted below.
* [Calls](RetireCalls.lean) checks a closed set of internal helpers. It proves they preserve storage, including across STATICCALL, and cannot successfully halt the frame in place of returning. Blanc's checked frames preserve the caller's stack underneath each helper. [Body](RetireBody.lean) uses these results to reach the storage update and derive the different-group check.
* [Hash](RetireHash.lean) proves that both words of each hash input overwrite scratch memory. [Write](RetireWrite.lean) derives the nested mapping location and rules out the overflow path. [Packing](RetirePacking.lean) and [Stores](RetireStores.lean) follow the three SSTORE instructions, the survivor check and the return.
* `member_retire` gives a corresponding successful [proxy](../../proxy/README.md) execution with this same storage result. It requires the exact target and runtime, a clean delegated execution and the forwarding proof's fork, depth, size and gas premises.

## From words to signing authority

[Rows](RetireRows.lean) specializes the storage codec to the actual mapping hash. The word separations below are local assumptions about the queried locations.

* `retire_live` requires only separation of the era and the row's packed tag from the two head words. The previous live lookup supplies its own epoch bound.
* `retire_group` relates the target head and empty lookup to `Local.result (.retire epoch)`. For a row that was already inactive in the current era, it also requires that its tag cannot be from a future epoch. Otherwise an arbitrary preloaded tag could become current. A tag from another era needs no epoch bound.
* `other_group` preserves the decoded credential and registration stamp when the era, that group's epoch and all five row words are outside the two updated locations.

## What the compiled checks establish

[Retire.lean](Retire.lean) proves `retire_checked` from the same execution premises as `retire_effect`. Its conclusion contains both the write result and `Checks`. The latter records a pre-state issuer check, an invocation of the verifier and a post-state survivor check. The proxy theorem carries the checks in the delegated context and the storage result back to the member.

* [Manager](RetireManager.lean) and [Gate](RetireGate.lean) follow both uses of the same compiled helper. It calls `rowAt` with the supplied row, tests the low bit of the rights word in memory and loads the profile ID. Admission in slot 5 must match the current era and the low byte of the tombstone in slot 6 must be zero. The six profile fields are loaded from the mapping rooted at slot 4 and the profile presence helper must return a nonzero result.
* [Slice](RetireSlice.lean) derives the offset and length of the proof from calldata. [Body](RetireBody.lean) follows the second issuer lookup and the digest helper for the supplied signer and target group. The result of that helper is passed to the verifier with index zero and the same proof slice.
* [Verify](RetireVerify.lean) and [Load](RetireLoad.lean) derive the admission and tombstone reads, key material, height and profile load. [Check](RetireCheck.lean) rules out a proof longer than 32,768 bytes and requires the profile presence check to succeed. [Encode](RetireEncode.lean) follows the argument writes, CALLDATACOPY and padding. [Answer](RetireAnswer.lean) follows the selector write and the STATICCALL requesting 3,000,000 gas. A successful retirement requires a successful call, exactly 32 bytes of return data and precisely the word one. A revert, an empty reply or a longer reply starting with one cannot satisfy those checks.
* [Receipt](RetireReceipt.lean) packages the execution evidence in `Invocation`. It fixes the target and input in terms of actual EVM memory and the output in terms of bytes. This is a proof witness. It introduces no on-chain receipt, event or extra call.

## Connecting the checks to the model

[Bridge](RetireBridge.lean) derives `Authorized` and the successful model step under the interpretation laws below. It uses the decoded proof bytes as the model signature. [Authority](RetireAuthority.lean) derives both manager predicates and the survivor's different group. In particular, if the survivor were in the target group, the new epoch and the historical tag bound would make that row inactive. This contradicts the observed management bit under the row interpretation law.

[Model](RetireModel.lean) proves `model_step`, `preserve_lookup` and `Retired.step`. The lower-level lemmas take `Authorized` as a premise. The bridge supplies it and preserves `Rep` for the specified lookups. The read set must cover the relevant issuer and survivor lookups and all observations needed by the client theorem.

| Remaining obligation | What still needs proof |
|---|---|
| `ReadLaw` | Connect the pointers returned by the compiled row helper to live storage, including zero rights on deletion. Connect profile presence to the model's observations of adapter code and dependencies. |
| `Canonical` | Show initialization and installation preserve the invariant that every manager is unrestricted and reusable. The manager helper itself checks the management bit and active profile. |
| `Encoding` | Derive the canonical domain, plan, signer, stamp, target and old epoch hash from the digest helper. Prove that the actual target and memory slice equal the registered adapter and canonical ABI bytes, including dependency, parameters, material, digest, zero index, zero height and supplied proof. |
| `AdapterSound` | Show that a positive answer from the pinned adapter on a canonical input implies the modeled verification result for that signature. The execution proof establishes which bytes came back. It cannot establish cryptographic validity by inspecting a return word. |
| `Rep` and `Lookup` | Supply pre-state representation, lookup coverage, local slot separation, historical bounds, zero digest for a cleared group and stable commitments for untouched rows. |

## Exercising the proof boundary

Run `forge test --match-contract FlatRetireTest` in `contracts` after repository setup. The [Forge tests](../../../../contracts/test/flat/FlatRetire.t.sol) use the pinned proxy and implementation with symbolic adapters. They check the three writes, counter limit, rollback, profile status and chain, group and epoch replay. They include a survivor who really was a manager before retirement and loses that status in the same call.

A separate probe compares the entire verifier input against independently constructed bytes using the member address, chain, plan, registration stamp and previous epoch. Randomized calls place a gap before the dynamic proof and extra bytes after it. Boundary cases exercise the size limit and malformed replies. These are execution examples for the remaining encoding obligations. They do not prove them for all possible states.
