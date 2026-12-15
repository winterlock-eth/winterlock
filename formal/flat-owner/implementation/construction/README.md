# When the member constructor succeeds

[Member.build_install](BuildInstall.lean) proves that **595,000 gas at creation frame entry suffices** for a valid flat member. Jaune's `processCreateMessage` returns a clean result, installs the 45-byte proxy and establishes the [initial storage invariant](../creation/InitMember.lean). If the frame receives more gas, at least the excess remains. This is a conservative upper bound. A transaction or a factory also pays costs outside this frame.

## Inputs

* The zero-value, nonstatic message creates a contract on a covered fork. The image consists of the checked creation prefix, the exact implementation runtime and the canonical arguments.
* [Ready](BuildInstall.lean) requires addresses and words of the indicated widths, a reusable profile, nonzero key material, the matching implementation hash and matching profile code. The optional dependency may be absent. The two code lengths fit in EVM words.
* The bootstrap authority digest, initial registration stamp and dated history root must be nonzero. These are checks on three concrete inputs to Keccak. The theorem makes no general assumption that Keccak avoids zero.
* The 17 storage slots are distinct. The [local frame conditions](../creation/InitStorage.lean) cover the reads selected for the runtime invariant. The creation message supplies empty member storage.

## Gas accounting

| Part of the execution | Gas allowance |
|---|---:|
| [Prologue and argument copy](BuildFront.lean) | 154 |
| [ABI decoder](BuildDecode.lean) | 2,000 |
| [Key and code checks](BuildCheck.lean) | 11,100 |
| [Profile identifier](BuildHash.lean) | 432 |
| [Descriptor writes, plan and bootstrap fact](BuildPrepare.lean) | 142,000 |
| [Manager registration](BuildManager.lean) | 410,000 |
| [Implementation check and proxy return](BuildReturn.lean) | 20,000 |
| Rounding allowance | 314 |
| [Code deposit](../creation/InitDeposit.lean) | 9,000 |
| **Total** | **595,000** |

[Reaches](BuildWalk.lean) allows the final gas and state to depend on cold or warm accesses. [The group update](BuildAdvance.lean) constructs an exact execution and reuses the storage proof to identify the resulting digest, epoch and count. The [registration proof](BuildRegister.lean) uses those values to show why the zero-stamp rejection is unreachable. The [event path](BuildEvents.lean) computes the dated history root, pays for its storage write and emits both row logs. The [inverse proof](../creation/InitRowEvents.lean) identifies the stored root and both event payloads.

[build_raw](BuildInstall.lean) constructs the walk from PC zero with at most 586,000 gas spent. [installs_exact](../liveness/InstallExact.lean) transfers it to the checked image and applies the [settlement proof](../creation/README.md). Neither successful bytecode execution nor a returned proxy is a premise of `build_install`.

The [implementation check](../README.md#run-locally) verifies [the exported theorems](BuildReport.lean) against the pinned artifacts. The theorem leaves the factory, address calculation and live-chain conditions to deployment checks.
