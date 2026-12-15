# Getter return values

These results concern the pinned FlatSafeOwner implementation starting at PC zero in a fresh frame on a covered fork. Each result includes unchanged storage at every address.

## Reading the credential used by a guard

[Views.rowAt](ViewQuery.lean) starts with any successful execution with selector `0x49dd8510`. It proves that the argument fits in 128 bits and that the output is exactly [nine ABI words](ViewPack.lean) in order — profile ID, material, scope, start, height, rights, stamp, era and epoch. The [encoder proof](ViewEncoder.lean) follows the pointer to the nested key and checks the masks, writes, return offset and length.

This is the same [lookup](../retire/RowLookup.lean) used by the manager checks. An era or group epoch mismatch produces nine zero words. The proof makes no assumption that the row is authorized. [Views.guardReply](ViewGuard.lean) specializes this result to the [guard’s exact request and response projection](../guard/BundleRow.lean). The compiled guard validates the nonzero stamp and applies its policy to that profile and stamp. The call boundary must still identify the successful implementation frame, including the delegated frame for a member.

## Calls with no arguments

The following proofs construct an execution and show that every execution has that successful result. They assume zero value, a matching selector and calldata length from 4 through `2^256 - 1`. Gas allowances apply at implementation entry.

| Method | Result | Sufficient gas |
| --- | --- | ---: |
| [MANAGE, ROTATE, ISSUE, TX, MESSAGE, RECOVER](ViewFlags.lean) | One ABI word containing 1, 2, 4, 8, 16 or 32 respectively | 305 |
| [planHash](ViewPlan.lean) | Storage word 1 | 2,385 |
| [era](ViewPlan.lean) | Low 64 bits of storage word 0 | 2,400 |

The plan hash proof uses [Live.plan_succeeds](../liveness/LivePlan.lean). The gas bounds include cold access where applicable. Forward execution for `rowAt` and both directions for the other nine views remain open in #208.
