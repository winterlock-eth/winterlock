# FlatSafeOwner bytecode

Every successful execution of the pinned implementation from a fresh entry on a covered fork selects one of the 24 declared methods. Both external call sites in the checked program use STATICCALL. We still need to prove which credentials each method accepts and what it writes.

## Run locally

From the repository root, use the toolchains in the proof workflow. The first command builds the existing owner proof dependencies. Skip it on subsequent runs with the same pins.

```sh
./check-proofs.py proofs bytes
python3 formal/flat-owner/check-storage.py
python3 formal/flat-owner/check-proxy.py --implementation
```

[CheckFlatProxy](../../../contracts/script/CheckFlatProxy.s.sol) deploys the local fixture. [check-proxy.py](../check-proxy.py) compares the implementation's deployed code with the Forge artifact and checks the candidate manifest. [verify.py](verify.py) pins SHA-256 of all 14,407 runtime bytes to `a8b82e83e6ac3a7c63e22bc7ecee8b65996d6271fcedb12e8e98eae9e3e28af1`. A changed runtime requires review of the target and a new proof run.

The pinned Blanc generator produces a certificate in a temporary directory. Lean checks it in three parts, with at most two parts in parallel. The script compares the image exported from Lean byte for byte with the deployment and the selector list with the compiler's method identifiers. It rejects any reported theorem dependency outside `propext`, `Classical.choice` and `Quot.sound`.

## What the proof establishes

* [Calls](Calls.lean) checks every external instruction in the lifted program. STATICCALL limits what an adapter can do. It gives no guarantee that the adapter returns a correct verdict.
* [Execution](Execution.lean) and [Lift](Lift.lean) use the checked certificate to show that a successful execution in Jaune's EVM semantics has a corresponding run of the structured Blanc program. The generator's own self-check is unnecessary for this implication.
* `member_run` specializes the [proxy proof](../proxy/README.md) to this implementation. Given a clean delegated execution, the program runs in the member's context and the proxy returns the same output and final state. The proxy's depth, fork, size and gas premises still apply. The theorem does not establish that the call succeeds.
* [Dispatch](Dispatch.lean) follows the compiled selector comparisons and excludes successful fallback. The [retirement proof](retire/README.md) follows `retireGroup` from argument decoding through both manager checks and the storage update. It derives allocator bounds and connects the exact verifier input and reply to the model under explicit assumptions.

The EVM model, Lean kernel and imported definitions underlie these results. The local deployment link also relies on Forge, the compiler, Lean evaluation and Python comparisons. It queries no live chain.

## Next proof step

Discharge the [remaining interpretation laws](retire/README.md#connecting-the-checks-to-the-model). Connect the compiled profile-presence check to the model’s adapter and dependency observations, including code resolution. Prove the manager enrollment invariants and adapter soundness. Cover `edit`, `configure`, `reset` and the read-only paths, including absence of unexpected state changes. Prove the constructor postcondition for arbitrary accepted inputs, account for mapping aliasing and commitment assumptions, and prove verifier, Safe parsing and guard behavior. Only then can we remove the authority-step hypothesis in [Forward](../proxy/Forward.lean).
