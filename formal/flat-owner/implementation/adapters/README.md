# Verifier calls from reference signatures

## leanSphincs-f

### Built-in profile 1

[Live.lsf_retire_succeeds and Live.lsf_vote_succeeds](LsfOwner.lean) construct unique successful owner executions from a signature that passes `LeanSphincsF.verify` on the signer's key and the signed digest. For a built-in leanSphincs-f key the owner calls the pinned verifier directly with the fixed 3,000,000-gas stipend; no adapter is involved. The premise `pinned` puts the verified runtime at the pinned address. [lsf_extHash](LsfOwner.lean) derives the pinned code hash from it, and [lsf_direct](LsfOwner.lean) derives the verifier's answer on `key || digest || proof` ([Accepts](../progress/LiveAnswer.lean)) for every static frame the owner can enter, from [lsf_runs](LsfRuns.lean). Neither the verifier's answer nor the execution of the owner is a hypothesis. For retirement these give the issuer's [VerifyWalk.lsf](../progress/LiveVerifyWalk.lean).

The other premises are those of [ReadyRetirement](../progress/LiveRetire.lean) (retirement, 3,590,000 gas at implementation entry) and [Vote.Ready](../votes/VoteReady.lean) (both Safe overloads, 4,000,000 gas), with `pinned` and the reference acceptance in place of the code-hash and answer fields. They need one remaining call level (`s.depth ≠ 0`). Transactions still require the account's nonce answer, and the legacy overload the account's version answer.

### Configured table profile

[Live.lsf_table_retire_succeeds](LsfOwner.lean) is the configured-profile path of `retire_succeeds`: the issuer's key has a table profile (built-in code 0) whose adapter is `LeanSphincsProfile` and whose dependency is the verified leanSphincs-f runtime ([LsfPins](../retire/AdapterLsf.lean)), with zero parameters and height zero. The owner checks that the adapter and dependency are present (`present`: plain code whose hashes match the stored ones, a premise), encodes `adapterInputAt` and calls the adapter, which calls the verifier. [Live.lsf_accepts](LsfApproval.lean) derives the adapter's answer on the owner's exact input from the reference acceptance, which gives the issuer's [VerifyWalk.table](../progress/LiveVerifyTable.lean). This needs two remaining call levels.

### Management actions

[Live.lsf_configure_succeeds, lsf_edit_succeeds and lsf_reset_succeeds](LsfManagement.lean) do the same for `configure`, `edit` and `reset`. [LsfSignature](LsfManagement.lean) is a reference acceptance by a reusable key (height 0) whose profile is admitted and not retired (`Gate`), through either path above (`LsfRoute`: built-in profile 1 with `pinned`, or a present table profile over `LeanSphincsProfile` with `LsfPins`). [LsfSignature.walk](LsfManagement.lean) turns it into the `VerifyWalk` the action takes: the issuer's approval in [Catalog.Ready](../catalog/CatalogSuccess.lean), the grant in [Update.Prepared](../actions/UpdateAction.lean) (`LsfSignature.possession` gives a reusable `next` key's possession proof), and the release in [Recover.Prepared](../actions/RecoverSuccessInputs.lean). The reset's acceptance is by the successor's key; since the successor's profile must be built in, it uses the built-in path (`successor`: code 1), and its pinned code hash follows from the route. The other premises are those of the three structures; the gas premises are theirs (3,780,000, 7,500,000 and 7,500,000). These need two remaining call levels (`2 ≤ s.depth`) for the adapter path.

The adapter's execution:

1. [Decode](LsfDecode.lean) the canonical 4,932-byte outer input, including Solidity's width and slice checks.
2. [Pack](LsfCall.lean) the key, digest and unpadded proof into 4,724 bytes, then [execute STATICCALL](AdapterChild.lean) using the actual cold or warm access cost and the EIP-150 allowance.
3. [Run the verifier](LsfRuns.lean) for exactly 96,703 gas. The [error-field proof](../creation/InstallClean.lean) shows that the successful child is clean when it settles.
4. [Check](LsfReply.lean) the success flag, returndata length and copied word, then [lift the adapter run](LsfSuccess.lean) from PC zero. Of the 3,000,000 gas forwarded by the owner, the adapter leaves 2,901,550 less the dependency access charge.

## WOTS D6

[Live.d6_accepts](WotsApproval.lean) proves that a configured table profile whose adapter is `D6Profile` over the verified WOTS runtime answers true on `adapterInputAt` for a signature accepted by [d6Verify](../d6/D6Model.lean).

1. [Dispatch](WotsDecode.lean) and [check](WotsBounds.lean) the ABI widths, zero parameter word, height in 1 through 64, index below `2^height` and signature length `1240 + 24 * height`.
2. [Decode](WotsKey.lean) the nonzero aligned root and 128-bit seed. [Hash](WotsCommit.lean) the domain, root and seed and compare with the stored key.
3. [Encode](WotsEncode.lean) the proof after the first 64 bytes, accounting for copying, memory growth and padding. [Forward](WotsForward.lean) the resulting input at memory offset 256 to the pinned verifier. The [nested call](WotsChild.lean) covers cold and warm access and the EIP-150 allowance.
4. [Run the verifier](WotsRuns.lean) for exactly `49,843 + 261 × height` gas. [Read](WotsAnswer.lean) the returned word, [compare](WotsReply.lean) it with the committed root and return the 32-byte true word. [The complete adapter execution](WotsSuccess.lean) starts at PC zero with the owner's 3,000,000-gas grant.

The [inverse proof](../d6/README.md) derives the reference root from a successful vote.

## Changes from the previous version

The previous owner called an adapter for every key, so the leanSphincs-f results went through `LeanSphincsProfile`. In this runtime leanSphincs-f (code 1) and D6 (code 3) are built-in profiles that the owner checks in place.

* `lsf_retire_succeeds`: same conclusion, now through the built-in path. The premises follow the new `ReadyRetirement` (`shape`, `deadline`, `Manager`, the new `Untouched`, `genesis`, `builtin`, `height`, `length`) and the gas premise is 3,590,000 (was 3,410,000). `LsfPins`, `params` and `2 ≤ s.depth` are replaced by `pinned` (the verified runtime at the pinned address) and `s.depth ≠ 0`. The reference acceptance is on the 4,660 calldata bytes at the proof pointer.
* `lsf_vote_succeeds`: same conclusion, now through the built-in path and the new `Vote.succeeds`: the premises are `Vote.Ready`'s (`split`, `lane`, `digest`, `self`, `genesis`, `allowed`, `gate`, `builtin`, `height`, `length`) plus `pinned`, `s.depth ≠ 0` and the new `version` premise for the legacy overload.
* New: `lsf_extHash`, `lsf_direct` (built-in path) and `lsf_table_retire_succeeds` (configured-profile path). `lsf_accepts` keeps its premises; its input is written `adapterInputAt p key md 0 0 sig` (the same bytes as the old `adapterInput`).
* Not built in this version: `lsf_approval` and `d6_approval` (the old `Approval` premise of the earlier runtime), `d6_vote_succeeds` (D6 is now built-in code 3; the votes/ D6 path belongs to the build helper), and `LsfSignature.approval` (replaced by `LsfSignature.walk`, below). Their files stay in the folder.
* Second round: `lsf_retire_succeeds` and `lsf_table_retire_succeeds` keep their statements; they now build `ReadyRetirement.verifier` as `VerifyWalk.lsf` and `VerifyWalk.table` (the gate from `issuer` through `issuer_gate`).
* `LsfManagement` is built again over the widened interfaces (round two, item 3). `LsfSignature` keeps its role but its shape follows `VerifyWalk`: it drops the index (always 0 now), adds `gate` and `route` (the old `pins` and `params` are the adapter case of `route`; the built-in case is new) and reads the proof as `ptr`/`len` call-data bytes. `lsf_configure_succeeds`, `lsf_edit_succeeds` and `lsf_reset_succeeds` keep their roles; their premises are now the fields of `Catalog.Ready`, `Update.Prepared` and `Recover.Common` with `LsfSignature` in place of the walks, and their conclusions are those of `Catalog.succeeds`, `Update.succeeds` and `Recover.succeeds` (configure: 3,780,000 gas, was 3,700,000). The reset's acceptance must use the built-in path (`successor`), because the successor's profile must be built in. New: `LsfRoute`, `LsfSignature.walk`, `LsfSignature.possession`.
* Module changes without a statement change: [LiveEncodeBound](LiveEncodeBound.lean) moved here from progress/ (only the WOTS encoder uses it) and lost `padIndex`, `encoded_window` and `encoded_size`, which described the previous owner's argument encoding (the new one is `argWire32` in [LiveCall](../progress/LiveCall.lean)). The adapter walks name `Live.tailAt`, the same definition that `FlatSafeOwner.tailAt` was. [MigrationExit](../migration/MigrationExit.lean), whose `sameStep` the [child call](AdapterChild.lean) uses, imports only Blanc and OwnerEvm modules, so adapters/ no longer compiles the migration and action chain.
