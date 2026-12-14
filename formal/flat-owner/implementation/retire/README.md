# What a successful group retirement changes

A device can have several signing keys in one group. Removing the device row alone can leave a sibling tree usable. A successful `retireGroup` advances the group's epoch. The [storage lookup](../../storage/Layout.lean) then rejects every previously live row in that group, including one-time trees. This conclusion requires the member's era and the row's stored tag to occupy different slots from the two updated words.

The storage proof does **not** establish that only an authorized manager can trigger this change. It also says nothing about whether a copied device can produce two signatures or whether another chain has processed the retirement.

## From the actual runtime to two storage words

[Run the implementation check](../README.md#run-locally). It binds the Solidity method `retireGroup(uint128,uint64,bytes,uint128)` to selector `0xeb616328`, checks the exact deployed code, compiles the modules here and audits eight conclusions.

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

* [Front](RetireFront.lean) follows the dispatcher. [Decode](RetireDecode.lean) inverts the fixed-width argument checks. The dynamic proof slice remains opaque.
* [Calls](RetireCalls.lean) checks a closed set of internal helpers. It proves they preserve storage, including across STATICCALL, and cannot successfully halt the frame in place of returning. Blanc's checked frames preserve the caller's stack underneath each helper. [Body](RetireBody.lean) uses these results to reach the storage update and derive the different-group check.
* [Hash](RetireHash.lean) proves that both words of each hash input overwrite scratch memory. [Write](RetireWrite.lean) derives the nested mapping location and rules out the overflow path. [Packing](RetirePacking.lean) and [Stores](RetireStores.lean) follow the three SSTORE instructions, the survivor check and the return.
* `member_retire` gives a corresponding successful [proxy](../../proxy/README.md) execution with this same storage result. It requires the exact target and runtime, a clean delegated execution and the forwarding proof's fork, depth, size and gas premises.

## From words to signing authority

[Rows](RetireRows.lean) specializes the storage codec to the actual mapping hash. The word separations below are local assumptions about the queried locations.

* `retire_live` requires only separation of the era and the row's packed tag from the two head words. The previous live lookup supplies its own epoch bound.
* `retire_group` relates the target head and empty lookup to `Local.result (.retire epoch)`. For a row that was already inactive in the current era, it also requires that its tag cannot be from a future epoch. Otherwise an arbitrary preloaded tag could become current. A tag from another era needs no epoch bound.
* `other_group` preserves the decoded credential and registration stamp when the era, that group's epoch and all five row words are outside the two updated locations.

[Model](RetireModel.lean) proves `model_step`, `preserve_lookup` and `Retired.step`. The latter accepts the result of either execution theorem. It constructs the corresponding `Flat.Agile.step`, preserves `Rep` for the specified lookups and retains a live manager. The lookup set must include the issuer and survivor. It still needs to cover all the lookups required by the client theorem.

The remaining premises are visible in `Authorized` and `Lookup`. The issuer must be a registered manager, the model's verifier must accept the request for this domain and prior epoch, and the supplied survivor must be a manager outside the target group. The proof still needs to derive these facts from the compiled row reads, profile checks, signed digest, proof bytes and verifier response. It assumes the pre-state representation, disjoint accessed slots, bounded historical tags, zero digest for a cleared group and stable registration commitments for untouched rows. Neither post-state writes nor a successful model transition are premises.

## Exercising the proof boundary

Run `forge test --match-contract FlatRetireTest` in `contracts` after repository setup. The [Forge tests](../../../../contracts/test/flat/FlatRetire.t.sol) use the pinned proxy and implementation runtimes with a symbolic test profile. They record three writes to two member locations, check padding and untouched tags, exercise the last allowed increment and confirm rollback when the survivor check fails. The randomized preloads exercise word layouts that need not arise from enrollment. The tests do not establish cryptographic validity.
