# FlatSafeOwner bytecode

[All.refines](refinement/README.md) covers every successful execution of the pinned implementation from a fresh entry on a covered fork. Under the selected method’s premises, the result is a represented Agile step, a counted Safe approval or one of the other 18 storage-preserving views. The proof follows the result through the member proxy. Both external call sites use STATICCALL.

## Run locally

From the repository root, use the toolchains in the proof workflow. The first command builds the owner, joint call, WOTS and leanSphincs-f proof dependencies. Skip it on subsequent runs with the same pins.

```sh
./check-proofs.py proofs bytes
python3 formal/flat-owner/check-storage.py
python3 formal/flat-owner/check-proxy.py --implementation
```

[CheckFlatProxy](../../../contracts/script/CheckFlatProxy.s.sol) deploys the local fixture. [check-proxy.py](../check-proxy.py) compares the implementation's deployed code with the Forge artifact and checks the candidate manifest. [verify.py](verify.py) pins SHA-256 of all 14,407 runtime bytes to `a8b82e83e6ac3a7c63e22bc7ecee8b65996d6271fcedb12e8e98eae9e3e28af1`. The same script pins the 480-byte leanSphincs-f adapter to SHA-256 `1721a744a77a98f6f2574114797c00424bcb9be51bf54dd545d6029cede5f61f`. The deployment check also compares the dependency with the [proved verifier bytes](../../lsf/LeanSphincsFVerifier.runtime.hex). The 1,251-byte D6 adapter is pinned to SHA-256 `25e72eba69ce4215e9fd37779a6bb7626ab29d2ee2df7452ec86fbe3c61303a2` and its deployment is checked together with the [WOTS verifier](../../wots/test/WotsVerifierD6.runtime.hex). A changed runtime requires review of the target and a new proof run.

The pinned Blanc generator produces separate owner and adapter certificates in a temporary directory. Lean checks the owner certificate in three parts, with at most two parts in parallel. The script compares the images exported from Lean byte for byte with the deployment and the selector list with the compiler's method identifiers. It rejects any reported theorem dependency outside `propext`, `Classical.choice` and `Quot.sound`.

## What the proof establishes

* [Forward execution](liveness/README.md) checks dispatch costs for 24 methods and constructs unique successful executions for all four mutations, both signature methods and eight getters. [Edits and resets](actions/README.md) include both verifier calls when required. [Constructor execution](construction/README.md) proves installation from valid inputs with 575,000 gas at frame entry, including deposit.
* [Verifier liveness](adapters/README.md) constructs retirement and both Safe validation executions from a reference leanSphincs-f signature through both pinned runtimes. For WOTS D6 it constructs both Safe validation executions for transactions from reference acceptance at the nonce-selected leaf.
* [Getter results](views/README.md) specify the exact ABI return values for `rowAt`, the six permission constants, `planHash` and `era`. The `rowAt` result starts from a successful call and covers stale and current rows.
* [Reference.refines](reference/README.md) derives the verifier implications for leanSphincs-f and WOTS D6 from the pinned code and the interpretation of the model on the checked statements. [Reference.member_refines](reference/ReferenceMember.lean) applies that result to the proxy.
* [Creation](creation/README.md) proves that a successful creation installs the exact proxy and establishes all 16 initial storage words, zero elsewhere, and the represented initial book. It assumes the selected image, zero value and local slot separation.
* [Calls](Calls.lean) checks every external instruction in the lifted program. STATICCALL limits what an adapter can do. It gives no guarantee that the adapter returns a correct verdict.
* [Execution](Execution.lean) and [Lift](Lift.lean) use the checked certificate to show that a successful execution in Jaune's EVM semantics has a corresponding run of the structured Blanc program. The generator's own self-check is unnecessary for this implication.
* `member_run` specializes the [proxy proof](../proxy/README.md) to this implementation. Given a clean delegated execution, the program runs in the member's context and the proxy returns the same output and final state. The proxy's depth, fork, size and gas premises still apply. The theorem does not establish that the call succeeds.
* [Operation paths](operations/README.md) checks the order of selected helpers and the possible SSTORE counts across the entire program. This result leaves the stack arguments and individual slots open.
* [Edit](edit/README.md) proves the permission checks from live rows and follows non-deletion edits through both verifier branches to all six stored fields. Lean derives the allocator bounds and checks the rotation and delegation restrictions. The [authorization proof](edit/README.md#what-the-verifier-checked) binds each grant and required possession check to its key, canonical digest and exact adapter input. The [survivor and deletion proof](edit/README.md#survivor-and-deletion) checks the named manager in final storage and proves the clearing of all nine row fields. Excluding self-deletion needs an explicit second-preimage premise for the blank tuple. The [storage proof](edit/README.md#registration-and-live-lookup) derives the group update on both paths and the registration stamp on installation. Local slot separation gives the new live row and preservation of unrelated lookups. The [model refinement](edit/README.md#from-a-call-to-a-model-step) derives an Agile step and the new storage relation under the stated representation, environment, layout and hash premises. It connects the stored stamp to reference journal replay.
* [The registration proof](edit/README.md#registration-logs) connects the two logs emitted by the shared runtime helper to the stored stamp, its opening and the six key fields. The full call and proxy receipt still need a separate correspondence proof.
* [Dispatch](Dispatch.lean) follows the compiled selector comparisons and excludes successful fallback. The [retirement proof](retire/README.md) follows `retireGroup` from argument decoding through both manager checks and the storage update. It derives allocator bounds and connects the exact verifier input and reply to the model under explicit assumptions.
* [Configuration](configure/README.md) proves the profile ID, signed order, code checks, both storage branches, and live manager checks before and after the change. The proxy result reaches an Agile catalog step under the stated representation and environment premises.
* [Reset](reset/README.md) binds both signatures to the same plan under separate roles. It proves the first group update, registration stamp and final manager check, then relates the resulting storage to a fresh book under explicit layout and history premises.
* [Safe signatures](signature/README.md) connects both selectors to counted approvals under storage, profile and verifier premises. Lean derives the Safe hash, transaction nonce response, permissions, WOTS index, exact adapter input and magic return through the member proxy. It also proves when two tree calls select the same index.
* [D6 transaction verification](d6/README.md) connects a counted approval to the reference WOTS root at the nonce-selected leaf. It requires the exact adapter and verifier code at ordinary addresses.
* [Generation bounds and registered profiles](generations/README.md) exclude stale rows becoming live through retirement or reset. The proof carries registration and the zero contents of selected future group heads across calls.
* [Signed credential history](history/README.md) traces a live key to the first manager. For D6 it links the current transaction to the historical leanSphincs-f grant that enrolled the tree. Each historical signature is checked against its own answering world.
* [Single-manager migration](migration/README.md) composes activation, in-place rotation and permanent retirement through the deployed member, including sufficient gas and clean returns under explicit input and environment conditions.
* [Digest binding](refinement/AllEncoding.lean) shows that distinct signed fields with the same digest imply a Keccak collision. Different roles imply a collision in the outer statement.
* [Reusable verification](retire/README.md#what-the-reusable-verifier-proves) follows the adapter into the exact leanSphincs-f verifier and derives reference acceptance for retirement, configuration, edit grants, reusable possession, both reset roles and Safe approvals under the respective key, code and dispatch premises.

The EVM model, Lean kernel and imported definitions underlie these results. The local deployment link also relies on Forge, the compiler, Lean evaluation and Python comparisons. It queries no live chain.

## Next proof step

Connect [reference journal replay](edit/README.md#authenticated-openings) to the actual emitted log contents. Supply read coverage and the local separation conditions for the intended history. Discharge the [remaining retirement obligations](retire/README.md#connecting-the-checks-to-the-model), including the deployment and model interpretation of approved profiles. The consumer evidence parser and guard still need semantic proofs.
