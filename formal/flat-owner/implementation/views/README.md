# Getter return values

These results concern the pinned FlatSafeOwner implementation starting at PC zero in a fresh frame on a covered fork. Each result includes unchanged storage at every address.

## Reading the credential used by a guard

[Views.rowAt](ViewQuery.lean) starts with any successful execution with selector `0x49dd8510`. It proves that the argument fits in 128 bits and that the output is exactly [nine ABI words](ViewPack.lean) in order — profile ID, material, scope, start, height, rights, stamp, era and epoch. The [encoder proof](ViewEncoder.lean) follows the pointer to the nested key and checks the masks, writes, return offset and length.

[Views.rowAt_succeeds](ViewForward.lean) constructs the execution for arbitrary storage and proves that every execution has that successful result. It requires zero value, the matching selector, a 128-bit argument, calldata length from 36 through `2^255 - 1` and at least 45,000 gas at implementation entry. This is a sufficient allowance including cold reads. Proxy and transaction costs are separate.

[`historyRoot(uint128)`](ViewQuery.lean) returns the single word at the row ID’s slot 7 mapping cell. [`historyRoot_succeeds`](ViewRetired.lean) gives a sufficient entry allowance of 3,400 gas under the same argument conditions. This getter is raw. Only a matching live `rowAt` response from the same snapshot authorizes using it. [The direct and member proofs](ViewMember.lean) identify both returned values through the corresponding calls.

The [shared lookup proof](../actions/UpdateOpeningLookup.lean) handles both the initial free pointer of 128 and the edit path’s pointer of 768. For `rowAt`, the current row starts at 448. Either stale branch allocates a blank row at 768. The [forward encoder](ViewForwardEncoder.lean) checks that the reads stay inside the row and bounds the cost of the nine writes. It reuses the return-value proof to identify the resulting bytes.

This is the same [lookup](../retire/RowLookup.lean) used by the manager checks. An era or group epoch mismatch produces nine zero words. The proof makes no assumption that the row is authorized. [Views.guardReply](ViewGuard.lean) specializes this result to the [guard’s exact request and response projection](../guard/BundleRow.lean). The compiled guard validates the nonzero stamp and applies its policy to that profile and stamp.

## From the guard’s STATICCALL to the live row

[Views.memberAnswers and Views.directAnswers](ViewMember.lean) discharge [Hook.Rows](../../guard/HookComplete.lean) for the history fixture’s member proxy and the current fixture’s direct owner. Both use the hook entry storage snapshot. The lookup is defined for all rows, including blank stale rows. [StaticAnswered.runAt](../../../owner-evm/OwnerEvm/Callee.lean) recovers the actual call’s target, state, depth and input. Both image sizes rule out EIP-7702 delegation. For each of the threshold headers, the address must be outside the precompile set and have nonempty code at hook entry, and equality with the pinned code hash must identify the reviewed bytes.

For a member, the initial state must also contain the exact implementation at the proxy’s embedded address. The guard preserves that image across its getters and earlier votes. [FlatProxy.delegated](ViewProxy.lean) proves that a successful proxy frame forced a successful child execution and relayed the complete output. It reuses the [proxy prefix, DELEGATECALL step and suffix](../../proxy/Forward.lean), then compares the result to the observed execution by determinism. The member remains the storage address.

The member theorem assumes room for two nested calls and the forwarding bounds in `Resources`. Each successful compatible proxy frame must have enough gas for the prefix and account access. For the actual settled child, the return length must fit in a word and the resumed proxy must have enough gas to copy and relay that output on either branch. There is no assumed child success or row response. The proof makes no claim that a particular transaction gas limit suffices.

[Views.stable](ViewCall.lean) identifies the profile, stamp and dated root used by the threshold proof when the session uses this snapshot. Comparing the snapshot to storage after Safe signature validation and verifying the original code hash binding remain explicit premises.

[The threshold proof](../guard/BUNDLE.md#from-safes-signature-calls-to-counted-observations) uses the same proxy result to recover Safe’s successful contract-signature calls and prove their magic values. These are soundness results for the observed executions.

## Group and profile storage

These proofs use the same zero-value, selector and length requirements as `rowAt`. The allowances include cold reads. The `head`, `retired` and `profileOf` results allow arbitrary storage. The [common dispatch proof](ViewRead.lean) connects the precise return bytes to a unique execution and unchanged storage.

| Method | Result | Sufficient gas |
| --- | --- | ---: |
| [retired(bytes32)](ViewRetired.lean) | One if the low byte of the retirement slot is nonzero, otherwise zero | 3,100 |
| [head(uint64)](ViewHead.lean) | Digest, epoch and write count for the selected group in the current era | 7,300 |
| [profileOf(bytes32)](ViewProfile.lean) | The six stored profile fields, including those of inactive profiles | 13,800 |
| [active(bytes32)](ViewActivity.lean) | One exactly when the profile passes the admission, retirement and code checks | 41,000 |

The group argument must fit in 64 bits. [The encoder](ViewHeadEncode.lean) returns three full ABI words. Both counters come from the second slot, with the epoch in the low 64 bits and the count in the next 64. Higher bits have no effect.

[The profile encoder](ViewProfileEncode.lean) returns the adapter address, its runtime hash, the dependency address and runtime hash, the parameters and the one-time flag. It masks both addresses to 160 bits and normalizes the low byte of the last slot to a Boolean. This getter reads storage without probing code.

For `active`, an admission from a different era or a nonzero retirement byte returns zero without probing code. Otherwise the [presence proof](../progress/LivePresence.lean) checks that the adapter has nonempty code with the registered hash. The same check applies to a nonzero dependency. A zero dependency address requires a zero dependency runtime hash.

[`presenceMiss`](ViewMismatch.lean) covers a missing adapter, changed adapter code, a missing or changed dependency and a stray runtime hash for a zero dependency address. All these cases return zero. `ProbeBounds` requires each code length the execution reads to fit in a 256-bit word. The dependency length matters only after the adapter passes and the dependency address is nonzero.

## Calls with no arguments

The following proofs construct an execution and show that every execution has that successful result. They assume zero value, a matching selector and calldata length from 4 through `2^256 - 1`. Gas allowances apply at implementation entry.

| Method | Result | Sufficient gas |
| --- | --- | ---: |
| [MANAGE, ROTATE, ISSUE, TX, MESSAGE, RECOVER](ViewFlags.lean) | One ABI word containing 1, 2, 4, 8, 16 or 32 respectively | 305 |
| [planHash](ViewPlan.lean) | Storage word 1 | 2,385 |
| [era](ViewPlan.lean) | Low 64 bits of storage word 0 | 2,400 |

The plan hash proof uses [Live.plan_succeeds](../liveness/LivePlan.lean). The gas bounds include cold access where applicable.

## Signing digests

Each proof constructs a unique successful execution with unchanged storage and exactly 32 output bytes. It assumes zero value, a matching selector, canonical ABI field widths and calldata shorter than `2^255` bytes. The table gives minimum calldata lengths including the selector and sufficient gas at implementation entry, including cold reads.

| Method | Operation | Body before hashing | Bytes | Gas |
| --- | ---: | --- | ---: | ---: |
| [configureDigest](ViewConfigureDigest.lean) | 0 | Profile identifier and enable flag | 100 | 51,000 |
| [editDigest](ViewGrant.lean) | 1 or 2 | Target, target group head and six key fields | 292 | 91,100 |
| [retireDigest](ViewRetireDigest.lean) | 3 | Group and current epoch | 68 | 61,000 |
| [resetDigest](ViewGrant.lean) | 4 or 5 | Signer group head and four plan fields | 196 | 91,100 |
| [approvalDigest](ViewApprovalDigest.lean) | 6 | Signer, account, digest, message flag, nonce and kind | 196 | 53,300 |

The [shared statement](ViewDigest.lean) binds the domain, operation, signer row ID, current lookup stamp and body hash. The domain covers the version, chain, member and stored plan hash. For edit and reset the last Boolean selects the role. The [vote decoder](ViewApprovalArgs.lean) accepts the entire uint8 range for kind, independently of the message flag.

Storage is arbitrary. [The row proof](../actions/GrantDomain.lean) accounts for the additional blank allocation on either stale branch. A stale signer contributes a zero stamp. Computing a digest does not establish that the signer may perform the corresponding action.
