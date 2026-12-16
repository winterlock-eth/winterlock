# Successful group retirement

[Live.retire_succeeds](LiveRetire.lean) constructs an execution of the pinned implementation from PC zero through STOP. Every execution from that entry gives the same successful result. The [existing retirement theorem](../retire/Retire.lean) (`retire_checked`) then supplies the exact writes and checks for that result.

The group's head digest and write count are cleared, the epoch advances by one, and padding and unrelated storage words are unchanged. The issuer manages a different group. The chosen survivor passes the manager check in the updated state.

## Inputs and storage

* The implementation starts in a fresh writable frame on a covered fork, with zero value and the retirement selector. [RetireShape](LiveDecode.lean) is the calldata the compiled decoder accepts: the four head words fit their types (signer and survivor 128 bits, group and struct offset 64 bits), the `Signed` struct, its deadline word and the proof slice lie inside calldata shorter than 2^64 bytes. Trailing bytes are allowed.
* [ReadyRetirement](LiveRetire.lean) states the signed deadline as an input: the block time is not after it (`deadline`). The issuer and survivor are [managers](../retire/RetireManager.lean): their current rows have the management bit and an admitted, unretired profile whose code is present. The target group has room to increment its epoch (`nonwrap`).
* This version proves the default path: the issuer's key is the built-in leanSPHINCS-f (`builtin`: built-in code 1, so `_verify` calls the pinned verifier directly with index 0), its row has height 0 (`height`) and the proof is 4,660 bytes (`length`). The issuer's row may be era 1's genesis row 0; `genesis` (`GenesisHashes`: the genesis stamp and fact hash are nonzero) is the premise that creation proves. The retired group differs from the issuer's group (`other`); it may be era 1's group 0, whose head `_head` computes from the genesis key.
* `pinned` fixes the verifier's code hash and `approval` ([Accepts](LiveAnswer.lean)) requires the verifier to answer true on the exact bytes: the issuer's key material, the retirement digest and the proof. Proving this answer for a particular proof is a separate obligation.
* [Untouched](LiveSurvival.lean) separates the two head words from the survivor's reads (era, row, group epoch, admission and profile words) and requires the owner's own code and the survivor's pinned verifier code to be present. [Manager.of_frame](LiveSurvival.lean) carries the survivor's manager check across the verifier call and both writes. It allows the issuer to be the survivor.

## Gas and memory

A sufficient budget at implementation entry is **3,590,000 gas**. It covers cold accesses, memory growth below 64 KiB, the verifier call, both writes, the second manager check and the event. Proxy and transaction overhead are separate. The bound is conservative.

The walks are forward: [LiveSpent](LiveSpent.lean) tracks the gas left plus the memory cost of the current size (`Ret0`/`Ret1`, `After`), and values returned by callees are read from the retirement's backward lemmas applied to the constructed run. [LiveRetireCheck](LiveRetireCheck.lean) covers the issuer's manager check, the deadline, the group test, the row, the retirement digest, the proof slice and `_verify` ([LiveVerify](LiveVerify.lean), [LiveBuiltin](LiveBuiltin.lean)). [LiveRetireStore](LiveRetireStore.lean) covers the era, the head, the increment, the two head stores, the survivor's manager check and the event. [LiveRetire](LiveRetire.lean) composes them with dispatch, decoding and the final STOP.

## Changes from the previous version

The previous proof targeted the earlier implementation (adapter call for every key, no deadline). Changed statements:

* `retire_succeeds`: same conclusion. The premises `off`, `fits`, `hi` moved into `ReadyRetirement.shape`; the gas premise is 3,590,000 (was 3,410,000).
* `ReadyRetirement`: new fields `shape`, `deadline` (the deadline is an explicit input), `genesis`, `head`, `builtin`, `height`, `length`, `pinned`, `approval` (replaces `ApprovesRetirement` and `cap`); `issuer`/`survivor` are `Manager` (was `CanManage`); `sep` uses the new `Untouched`.
* `startRoom`, `startSize`, `call_capped`, `prepare`, `reply`, `answer` keep their statements. The other results are new walks of the new program (`*_fwd`); the old ones (LiveRow*, LiveActive*, LiveVerifier*, LiveCommit*, LiveFront, LiveApprove, LiveEnabled, LivePreserve, LiveEnd, LiveRights, LiveArgs*, LiveEncode*, LiveDigest{Domain,Pack,Row,Seal}, LivePresence) are no longer built.
* Open: an issuer key in a configured profile (adapter call through the profile table) is not covered; `retire_succeeds` requires the built-in key.
* For the getter proofs (views/), which start with the free pointer (128) above the memory size (96): `genesis_fwd`, `builtinProfile_fwd`, `profile_fwd`, `head_fwd`, `statement_fwd`, `headPub_fwd`, `retireDigest_fwd` and `genesisPlan_fwd` are now one-line wrappers, with their statements unchanged, of `*Any_fwd` versions. These have `big : 96 ≤ M.size` in place of `fin : f ≤ M.size`, with the same proof.
* `ReadyRetirement.head` (the retired group is not era 1's group 0) is removed: the retirement digest and the head read now walk every group ([LiveHeadAll](LiveHeadAll.lean): `headEvery_fwd` for `_head` (172), `headPubEvery_fwd` for `head` (89), `retireDigestEvery_fwd` for entry 105, with `GenesisHashes` for `_genesis`'s two checks). `retireVerify_fwd` loses its `ngh` premise; `retireHead_fwd` takes `GenesisHashes s b` in place of `ngh` and its budget is 80,000 gas (was 64,000). `retire_succeeds` keeps its statement and its 3,590,000 gas premise. `head_fwd`, `headPub_fwd` and `retireDigest_fwd` (not era 1's group 0) are unchanged.
