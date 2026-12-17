# When the member constructor succeeds

[Member.build_install](BuildInstall.lean) proves that **57,287 gas at creation frame entry suffices** for the flat member constructor on every covered fork (Prague, Osaka, BPO1 and BPO2). Jaune's `processCreateMessage` returns a clean result, installs the 77-byte `FlatProxy` runtime (the implementation address and the key in the code) and establishes [`Installed`](../creation/InitMember.lean): slot 0's creation time, the four events (Reset, Configured, Installed, Written) and the four checked facts. If the frame receives more gas, at least the excess over 57,287 remains. [build_raw](BuildInstall.lean) shows the constructor itself halts having spent at most **41,887 gas**; the other 15,400 is the code deposit (200 gas a byte for 77 bytes).

The bound is derived from the proof: every instruction on the success path is charged exactly, except four charges that depend on the state, which are bounded by their maxima. It is also the measured figure of the cold path: the 41,887 gas is 14,587 gas of fixed charges plus 2,600 (cold `EXTCODEHASH` of the implementation), 2,600 (cold `EXTCODEHASH` of the verifier), 2,100 (cold `SLOAD` of slot 0) and 20,000 (`SSTORE` of a fresh nonzero slot 0, warm after the load).

## How it compares with measured creation gas

The bound covers the creation frame only: from the constructor's first instruction to the code deposit. It does not include what the transaction or factory pays around the frame: the 21,000 base cost, the 32,000 creation charge, the charges for the 2,945-byte image as calldata and initcode, the address calculation, a new account, and the caller's own work. The 159,772 gas measured on mainnet rules ([decisions](../../../../docs/decisions.md), a read-only simulation of the whole creation) includes those costs. The 41,887 gas inside the frame is below that, as it should be.

The 512,602 gas measured on Sepolia uses Glamsterdam's state pricing (EIP-8037: a new storage slot and new code cost far more). Glamsterdam (Amsterdam) is **not a covered fork**: Blanc's semantics cover Prague, Osaka, BPO1 and BPO2 only, so this theorem says nothing about gas under Glamsterdam pricing.

## Inputs

* The zero-value, nonstatic message creates a contract on a covered fork. The image is the checked creation code (2,881 bytes) followed by the canonical arguments (the implementation address and the key, 64 bytes).
* [Ready](BuildInstall.lean) has the four facts the constructor checks, each one of the fields of `Installed`: the implementation's code hash is the pinned runtime hash, the leanSPHINCS-f verifier's code hash is the pinned verifier hash (on the creation frame's state), the key is nonzero, and row 0's genesis stamp (`stampWord`, a Keccak digest of concrete inputs) is nonzero. The theorem makes no general assumption that Keccak avoids zero.
* No execution is a premise. Storage is not a premise either: slot 0 is the only slot written, and its value does not affect the path.

## Gas accounting

| Part of the execution | Gas |
|---|---:|
| [Prologue and argument copy](BuildFront.lean) | 118 |
| [ABI decoder](BuildDecode.lean) | 128 |
| [Implementation check](BuildCheck.lean): fixed charges and cold `EXTCODEHASH` | 22 + at most 2,600 |
| [Built-in profile descriptor](BuildCheck.lean) and call | 337 |
| [Profile identifier](BuildLeaf.lean) (`build_hash`) and call | 445 |
| [Profile check](BuildAnnounce.lean): identifier against the code constant, reusable | 116 |
| [Verifier presence](BuildLeaf.lean) (`build_presence`): fixed charges and cold `EXTCODEHASH` | 162 + at most 2,600 |
| Nonzero key and the [built-in keep](BuildLeaf.lean) | 169 |
| [Slot 0](BuildStore.lean): read, new value, write, root key struct | 192 + at most 2,100 + at most 20,000 |
| [Genesis](BuildGenesis.lean) (`build_register`): plan, write encoding, domain, context, fact, stamp | 3,049 |
| [Reset and Configured events, bootstrap fact](BuildTail.lean) (`build_configured`) | 3,349 |
| [Installed event, key encoding, Written event](BuildTail.lean) (`build_written`) | 6,321 |
| [Runtime image and return](BuildReturn.lean) | 179 |
| **Constructor (`build_raw`)** | **at most 41,887** |
| [Code deposit](../creation/InitDeposit.lean), 77 bytes | 15,400 |
| **Total (`build_install`)** | **57,287** |

## How the walk is built

[Reaches](BuildWalk.lean) states that an exact run reaches an outcome with a property. Straight-line code is walked one instruction at a time with exact charges ([BuildSteps](BuildSteps.lean): `rwalk`, and the memory steps `fws`, `frs`, `fks`). The four state-dependent charges use bounded steps: [`Reaches.codehash`](BuildSteps.lean) (an account access, at most 2,600), [`Reaches.callBound`](BuildSteps.lean) (a callee whose exact charge contains one), [`Reaches.sload`](BuildWalk.lean) (at most 2,100) and [`Reaches.sstoreWarm`](BuildSteps.lean) (a write to the slot the frame just loaded: at most 20,000). After each bounded step the remaining gas is re-split with `Reaches.pay`.

Internal calls are walked by the callee's own lemma ([BuildLeaf](BuildLeaf.lean), [BuildHash](BuildHash.lean)). What a callee returned is read off its run with the backward lemma of [creation](../creation/README.md) (`genesisPlan`, `writeEncode`, `domain`, `fact`, `bind`, `keyEncode`, `profileId`, `genesis`), which also says the memory below the free pointer is kept. The walk branches on values only at the two code-hash checks, the profile identifier and its reusable flag, the nonzero key, the built-in keep, the two fact checks and the stamp check; the event topics and data are left as computed. The stamp's nonzero check is where `Ready.root` is used: [build_register_link](BuildHash.lean) identifies the digest as `bindHash 0 context authority 0`, and [build_register](BuildGenesis.lean) identifies the context and authority as `contextWord` and `factHash 0 LEAN_SPHINCS_F`, so the digest is `stampWord`.

[build_raw](BuildInstall.lean) joins the prologue, the decoder and [build_check](BuildCheck.lean) into a run from PC zero. [installs_exact](../liveness/InstallExact.lean) transfers it to the checked image and applies the [settlement proof](../creation/README.md).

## Changes from the previous constructor

The previous constructor copied a profile from storage and registered the first manager, plan, group head and history root in 17 storage slots; its bound was 595,000 gas (586,000 for the constructor and 9,000 for a 45-byte proxy). The flat member computes the genesis state from the key and stores one word, so the proof and its premises changed:

* `Ready` now has the four facts above. The profile premises (widths, reusable profile, matching profile code, code lengths), the bootstrap fact and dated history root, and `Pinned` are gone: the profile is the built-in leanSPHINCS-f constant and only its verifier's code hash is checked. The 17-distinct-slots premise (`Distinct`) and the frame conditions for runtime reads (`Frame`, `reads`) are gone: one slot is written and `Installed` no longer has a storage invariant over reads.
* `build_raw` and `build_install` keep their names and claim strength (a run from PC zero, then a clean install with at least the excess left) with the new bound: 41,887 and 57,287 gas.
* Kept with the same statement: `hash_store`, `hash_load`, `hash_log`, `Pinned.state` ([BuildState](BuildState.lean)) and `erase_exact` ([BuildAdvanceErase](BuildAdvanceErase.lean)). `Pinned` itself is no longer used by any other result; the implementation hash is linked to the proved bytes by check-proxy.py. `buf_size`, `build_front` and `build_decode` keep their names for the new argument buffer (the implementation and the key, no profile), prologue (118 gas) and decoder (128 gas, two words).
* Same name, new code: `build_presence` (the verifier's presence check), `build_hash` (the built-in profile's identifier), `build_check` (now the whole body after the decoder), `build_plan`, `build_write`, `build_key`, `build_fact`, `build_register_domain`, `build_register_link`, `build_register` and `build_return`.
* New: `build_builtin`, `build_keep`, `build_fact_configured`, `build_configured`, `build_written`, `build_store`, `build_announce`.
* Removed with the code they walked: `build_prepare`, `build_era`, `build_admit`, `build_begin`, `build_head`, `build_finish`, `advance_tail`, `advance_reaches`, `build_advance`, `build_register_context`, `build_locate`, `build_fields`, `build_meta`, `build_relay`, `build_events`, `build_manager` and `build_book`.

The [implementation check](../README.md#run-locally) verifies [the exported theorems](BuildReport.lean) against the pinned artifacts. The theorem leaves the factory, address calculation and live-chain conditions to deployment checks.
