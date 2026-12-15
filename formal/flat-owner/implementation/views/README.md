# Getter return values

These results concern the pinned FlatSafeOwner implementation starting at PC zero in a fresh frame on a covered fork. Each result includes unchanged storage at every address.

## Reading the credential used by a guard

[Views.rowAt](ViewQuery.lean) starts with any successful execution with selector `0x49dd8510`. It proves that the argument fits in 128 bits and that the output is exactly [nine ABI words](ViewPack.lean) in order — profile ID, material, scope, start, height, rights, stamp, era and epoch. The [encoder proof](ViewEncoder.lean) follows the pointer to the nested key and checks the masks, writes, return offset and length.

[Views.rowAt_succeeds](ViewForward.lean) constructs the execution for arbitrary storage and proves that every execution has that successful result. It requires zero value, the matching selector, a 128-bit argument, calldata length from 36 through `2^255 - 1` and at least 45,000 gas at implementation entry. This is a sufficient allowance including cold reads. Proxy and transaction costs are separate.

The [shared lookup proof](../actions/UpdateOpeningLookup.lean) handles both the initial free pointer of 128 and the edit path’s pointer of 768. For `rowAt`, the current row starts at 448. Either stale branch allocates a blank row at 768. The [forward encoder](ViewForwardEncoder.lean) checks that the reads stay inside the row and bounds the cost of the nine writes. It reuses the return-value proof to identify the resulting bytes.

This is the same [lookup](../retire/RowLookup.lean) used by the manager checks. An era or group epoch mismatch produces nine zero words. The proof makes no assumption that the row is authorized. An account guard still has to identify the right owner and row at the same state and validate the returned stamp.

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

The plan hash proof uses [Live.plan_succeeds](../liveness/LivePlan.lean). The gas bounds include cold access where applicable. Return values and forward execution for the five digest views remain open in #208.
