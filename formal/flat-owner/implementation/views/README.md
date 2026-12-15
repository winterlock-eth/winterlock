# Getter return values

These results concern the pinned FlatSafeOwner implementation starting at PC zero in a fresh frame on a covered fork. Each result includes unchanged storage at every address.

## Reading the credential used by a guard

[Views.rowAt](ViewQuery.lean) starts with any successful execution with selector `0x49dd8510`. It proves that the argument fits in 128 bits and that the output is exactly [nine ABI words](ViewPack.lean) in order — profile ID, material, scope, start, height, rights, stamp, era and epoch. The [encoder proof](ViewEncoder.lean) follows the pointer to the nested key and checks the masks, writes, return offset and length.

This is the same [lookup](../retire/RowLookup.lean) used by the manager checks. An era or group epoch mismatch produces nine zero words. The proof makes no assumption that the row is authorized. [Views.guardReply](ViewGuard.lean) specializes this result to the [guard’s exact request and response projection](../guard/BundleRow.lean). The compiled guard validates the nonzero stamp and applies its policy to that profile and stamp.

## From the guard’s STATICCALL to the live row

[Views.memberAnswers and Views.directAnswers](ViewMember.lean) discharge [Hook.Rows](../../guard/HookComplete.lean) for the history fixture’s member proxy and the current fixture’s direct owner. Both use the hook entry storage snapshot. The lookup is defined for all rows, including blank stale rows. [StaticAnswered.runAt](../../../owner-evm/OwnerEvm/Callee.lean) recovers the actual call’s target, state, depth and input. Both image sizes rule out EIP-7702 delegation. For each of the threshold headers, the address must be outside the precompile set and have nonempty code at hook entry, and equality with the pinned code hash must identify the reviewed bytes.

For a member, the initial state must also contain the exact implementation at the proxy’s embedded address. The guard preserves that image across its getters and earlier votes. [FlatProxy.delegated](ViewProxy.lean) proves that a successful proxy frame forced a successful child execution and relayed the complete output. It reuses the [proxy prefix, DELEGATECALL step and suffix](../../proxy/Forward.lean), then compares the result to the observed execution by determinism. The member remains the storage address.

The member theorem assumes room for two nested calls and the forwarding bounds in `Resources`. Each successful compatible proxy frame must have enough gas for the prefix and account access. For the actual settled child, the return length must fit in a word and the resumed proxy must have enough gas to copy and relay that output on either branch. There is no assumed child success or row response. The proof makes no claim that a particular transaction gas limit suffices.

[Views.stable](ViewMember.lean) identifies the two words used by the threshold proof when the session uses this snapshot. Comparing the snapshot to storage after Safe signature validation and verifying the original code hash binding remain explicit premises.

[The threshold proof](../guard/BUNDLE.md#from-safes-signature-calls-to-counted-observations) uses the same proxy result to recover Safe’s successful contract-signature calls and prove their magic values. These are soundness results for the observed executions.

## Calls with no arguments

The following proofs construct an execution and show that every execution has that successful result. They assume zero value, a matching selector and calldata length from 4 through `2^256 - 1`. Gas allowances apply at implementation entry.

| Method | Result | Sufficient gas |
| --- | --- | ---: |
| [MANAGE, ROTATE, ISSUE, TX, MESSAGE, RECOVER](ViewFlags.lean) | One ABI word containing 1, 2, 4, 8, 16 or 32 respectively | 305 |
| [planHash](ViewPlan.lean) | Storage word 1 | 2,385 |
| [era](ViewPlan.lean) | Low 64 bits of storage word 0 | 2,400 |

The plan hash proof uses [Live.plan_succeeds](../liveness/LivePlan.lean). The gas bounds include cold access where applicable. Forward execution for `rowAt` and both directions for the other nine views remain open in #208.
