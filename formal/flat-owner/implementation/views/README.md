# Getter return values

These results concern the pinned FlatSafeOwner implementation of 05870c16, starting at PC zero in a fresh frame on a covered fork. They cover the 19 getters of the compiled ABI: every method except the four mutations (`edit`, `reset`, `configure`, `retire`) and the two `isValidSignature` methods. Each forward result constructs the execution, proves that every execution has that successful result, and shows unchanged storage at every address. Gas allowances apply at implementation entry and include cold reads. Proxy and transaction costs are separate.

A getter call starts with the free pointer at 128 and memory of 96 bytes. The live walks of [progress/](../progress) assumed the memory had already grown to the free pointer (`fin : f ≤ M.size`). Each walk the getters use now has an `Any` form with `big : 96 ≤ M.size` instead (`genesisAny_fwd`, `profileAny_fwd`, `builtinProfileAny_fwd`, `headAny_fwd`, `headPubAny_fwd`, `statementAny_fwd`, `retireDigestAny_fwd`, `genesisPlanAny_fwd`). The old names keep their statements as wrappers. Walks that may return without allocating end in [`RetW`](ViewRead.lean) (a `Ret1` without `fin`): [planW_fwd and activeW_fwd](ViewWalks.lean), [history_fwd](ViewHistory.lean).

The runtime has no `VERSION()` getter. The version is part of the signing domain (see the digests below).

## Reading a row

[Views.rowAt](ViewQuery.lean) starts with any successful execution with selector `0x49dd8510`. It proves that the argument fits in 128 bits and that the output is exactly [nine ABI words](ViewRow.lean) in order: profile ID, material, scope, start, height, rights, stamp, era and epoch, of `rowView` ([RowLookup](../retire/RowLookup.lean)). `rowView` is the stored row, or era 1's computed genesis row 0 while the root has not been written, and nine zero words when the row's era or epoch is stale. [`Views.entered`](ViewEntry.lean) shows that every successful call enters the entry the dispatcher lists for its selector, with the initial memory; [`id_decode`](ViewEntry.lean) is the 128-bit decoder (entry 94) and [`encode`](ViewQuery.lean) the row encoder (entries 101 and 179), which follows the pointer to the nested key and checks the masks, writes, return offset and length. [`widths`](ViewRow.lean) gives the field widths that make the masks exact.

[Views.rowAt_succeeds](ViewRow.lean) constructs the execution for arbitrary storage. It requires zero value, the matching selector, a 128-bit argument, calldata length from 36 through `2^255 - 1`, `GenesisHashes` and at least 30,000 gas. `GenesisHashes` ([LiveRowAt](../progress/LiveRowAt.lean)) states that the two hashes `_genesis` checks with `require(result != 0)` are nonzero. The [forward encoder](ViewRow.lean) (`encodeExact`) bounds the cost of the nine writes and identifies the resulting bytes.

[`historyRoot(uint128)`](ViewQuery.lean) returns `Edit.historyOf` ([EditHistoryRoot](../edit/EditHistoryRoot.lean)): the dated root at the row's slot 6 mapping cell, or for era 1's genesis row 0 the root dated at creation (zero on a member with no creation time). [`historyRoot_succeeds`](ViewHistory.lean) gives a sufficient allowance of 28,000 gas under the same argument conditions and `HistoryHashes` (`GenesisHashes` and a nonzero genesis date hash). This getter is raw. Only a matching live `rowAt` response from the same snapshot authorizes using it.

The proofs make no assumption that the row is authorized.

## The member proxy relays the implementation's answer

[FlatProxy.delegated](ViewProxy.lean) proves that a successful proxy frame forced a successful child execution and relayed the complete output. It reuses the [proxy prefix, DELEGATECALL step and suffix](../../proxy/Forward.lean), then compares the result to the observed execution by determinism. The member remains the storage address. It holds for the member code of every key (the 45-byte proxy followed by the 32-byte key, which is never executed).

The transaction guard is not deployed at first launch, so the guard results are not covered for this runtime and are not in the pipeline: `rowOutput`, `guardReply`, `guardHistoryReply` ([ViewGuard](ViewGuard.lean)), `memberAnswers`, `directAnswers`, `memberHistoryAnswers`, `directHistoryAnswers` ([ViewMember](ViewMember.lean)), `stable`, `implementationCall` ([ViewCall](ViewCall.lean)), `observed` ([ViewSigner](ViewSigner.lean)), `accepted` and `countedCalls` ([ViewThreshold](ViewThreshold.lean)). Those five files stay as the template for a later guard port and are not compiled.

ViewCall, ViewGuard, ViewMember, ViewSigner and ViewThreshold are guard-bundle modules outside the views list in verify.py: they import the bundle in [implementation/guard](../guard/BUNDLE.md), and the guard (out of the first launch, but kept) imports them, so the cleanup that deleted the unused modules kept them.

## Group and profile storage

These proofs use the same zero-value, selector and length requirements as `rowAt`. The [common dispatch proof](ViewRead.lean) connects the return bytes to a unique execution and unchanged storage.

| Method | Result | Sufficient gas |
| --- | --- | ---: |
| [retired(bytes32)](ViewRetired.lean) | One if the retirement byte (bits 64 to 71 of the profile's status word, mapping slot 5) is nonzero, otherwise zero | 3,100 |
| [head(uint64)](ViewHead.lean) | Digest, epoch and write count for the group in the current era; for era 1's group 0 with an untouched head on a created member, the computed genesis head | 25,000 |
| [profileOf(bytes32)](ViewProfile.lean) | The built-in profile for identifiers 1, 2 and 3 (leanSPHINCS-f, leanSPHINCS original, D6), otherwise the six stored fields, including those of inactive profiles | 18,000 |
| [active(bytes32)](ViewActivity.lean) | One exactly when `Active` holds: admitted in the current era (or the built-in leanSPHINCS-f in era 1), not retired, and `_present` passes (a built-in profile's pinned verifier has its pinned code hash; any other profile's adapter and dependency code have their registered hashes) | 44,000 |

`head` needs a group below `2^64` and `GenesisHashes`. [The encoder](ViewHeadEncode.lean) returns three full ABI words. The current era is `eraWord`, which is 1 while the stored era is 0. The head reads of entries 172 and 89 are progress/'s all-groups walks `Live.headEvery_fwd` and `Live.headPubEvery_fwd` ([LiveHeadAll](../progress/LiveHeadAll.lean)), which start from the getter's memory.

[The profile encoder](ViewProfileEncode.lean) returns the adapter address, its runtime hash, the dependency address and runtime hash, the parameters and the one-time flag. It masks both addresses to 160 bits and normalizes the low byte of the last slot to a Boolean. `profileOf` reads storage without probing code; `profileBlank_fwd` is its walk of `_profile` (entry 98).

`active` returns the value of `Active` for every input, so the earlier zero-return lemma for presence failures (`presenceMiss`) and its code-length premise `ProbeBounds` are no longer needed.

## Calls with no arguments

The following proofs assume zero value, a matching selector and calldata length from 4 through `2^256 - 1`.

| Method | Result | Sufficient gas |
| --- | --- | ---: |
| [MANAGE, ROTATE, ISSUE, TX, MESSAGE, RECOVER](ViewFlags.lean) | One ABI word containing 1, 2, 4, 8, 16 or 32 respectively | 510 |
| [planHash](ViewPlan.lean) | `planWord`: storage word 1, or the computed genesis plan hash while the stored era is 0 | 7,500 |
| [era](ViewPlan.lean) | `eraWord`: the low 64 bits of storage word 0, or 1 while they are 0 | 2,600 |

## Signing digests

Each proof constructs a unique successful execution with unchanged storage and exactly 32 output bytes. It assumes zero value, a matching selector, canonical ABI field widths, `GenesisHashes` and calldata shorter than `2^255` bytes. On a created member, [Installed.genesisHashes](../creation/InitGenesisOf.lean) supplies `GenesisHashes`. The table gives minimum calldata lengths including the selector and sufficient gas.

| Method | Operation | Body before hashing | Bytes | Gas |
| --- | ---: | --- | ---: | ---: |
| [configureDigest](ViewConfigureDigest.lean) | 0 | Profile identifier, enable flag and deadline | 132 | 44,000 |
| [editDigest](ViewDigest.lean) | 1 or 2 | Target, target group head, six key fields and deadline | 324 | 80,000 |
| [retireDigest](ViewRetireDigest.lean) | 3 | Group, its current epoch and deadline | 100 | 69,000 |
| [resetDigest](ViewGrant.lean) | 4 or 5 | Signer group head, four plan fields and deadline | 228 | 74,000 |
| [approvalDigest](ViewApprovalDigest.lean) | 6 | The six vote words: row, voter, digest, message flag, nonce and kind | 196 | 50,000 |

The statement (`statementWord`, [DigestMemory](../retire/DigestMemory.lean)) binds the domain, operation, signer row ID, the signer's current lookup stamp (`rowView`) and the body hash. The domain covers the version, chain, member and plan hash (`planWord`, computed while the era is 0). For edit and reset the Boolean selects the role. The group heads are those of `head`, so era 1's genesis group 0 is included. The [vote decoder](ViewApprovalArgs.lean) accepts the entire uint8 range for kind, independently of the message flag. The head steps use `Live.headPubEvery_fwd`; `Live.retireDigestEvery_fwd` is the retirement digest walk (entry 105) with that head step, and the edit and reset walks follow the update and recovery proofs.

Storage is arbitrary. A stale signer contributes a zero stamp. Computing a digest does not establish that the signer may perform the corresponding action.

## Changes from the previous runtime

| Result | Change | Why |
| --- | --- | --- |
| `rowAt`, `rowAt_succeeds`, `widths`, `encode` | Output `rowView` includes era 1's computed genesis row; `rowAt_succeeds` needs `GenesisHashes`; 30,000 gas (was 45,000) | Genesis row 0 is computed while the root is unwritten; `_genesis` checks two hashes are nonzero |
| `encodeExact` | Now the forward walk of the row encoder (was the exact run at a fixed offset) | The forward proof needs the cost and the bytes for any free pointer |
| `historyRoot`, `historyRoot_succeeds` | Output `historyOf` (slot 6 dated root, or the genesis dated root); new premise `HistoryHashes`; 28,000 gas (was 3,400) | The history is dated by timestamp (tag v3) and the genesis root is computed |
| `retired` | Byte 8 of the status word in slot 5 (was the low byte of the retirement slot) | Packed status word |
| `active` | Value of `Active` for every input; no `ProbeBounds`; 44,000 gas (was 41,000) | Built-in profiles and packed status words |
| `head` | Era from `eraWord`, genesis head included; `GenesisHashes`; 25,000 gas (was 7,300) | `era()` is 1 while `_era` is 0; computed genesis head |
| `profileOf` | `profileWord` with the built-in profiles; 18,000 gas (was 13,800) | Built-in profiles 1, 2 and 3 |
| `planHash` | `planWord` (genesis plan while the era is 0); 7,500 gas (was 2,385) | Computed genesis plan |
| `era` | `eraWord`; 2,600 gas (was 2,400) | `era()` returns 1 while `_era` is 0 |
| `flag` | 510 gas (was 305) | Longer dispatch |
| `presenceMiss` | Dropped | `active` gives the exact value for every input |
| `configureDigest`, `editDigest`, `retireDigest`, `resetDigest`, `approvalDigest` | Deadline in the body; `GenesisHashes`; gas 44,000, 80,000, 69,000, 74,000 and 50,000 (was 51,000, 91,100, 61,000, 91,100 and 53,300); `editDigest` needs `Edit.Fits` for the key fields; the approval value is `approvalDigestWord` (was `approvalHash`) | Signed deadlines, the computed genesis row, plan and head |
| `retireArgs`, `configureArgs`, `resetArgs`, `editArgs`, `approvalArgs` | Forward walks of the decoders (entries 104, 84, 96, 79 and 102) | The getters are proved forward |
| `digestBody` | Now the walk of entry 85 (the configure body) | The statement is reached through the body walk |
| `returnDigest` | Dropped | The word return is `returnWord` |

New results: `entered`, `returnWord`, `planW_fwd`, `activeW_fwd`, `history_fwd`, `profileBlank_fwd`. The all-groups head and retirement digest walks are progress/ results (`headEvery_fwd`, `headPubEvery_fwd`, `retireDigestEvery_fwd`).
