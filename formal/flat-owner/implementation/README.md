# FlatSafeOwner bytecode

[All.refines](refinement/README.md) covers every successful execution of the pinned implementation from a fresh entry on a covered fork. Under the selected method’s premises, the result is a represented Agile step, a counted Safe approval or one of the other 19 storage-preserving views. The proof follows the result through the member proxy. All four external call sites use STATICCALL: the Safe's `nonce()`, the caller's `VERSION()`, and two calls bounded to 3,000,000 gas, one to a configured adapter and one straight to a built-in profile's verifier. The two `EXTCODECOPY` reads (the first byte of a profile's code, a member's trailing key) are ordinary lifted instructions. They need a Blanc lifter and checker that accept `EXTCODECOPY`, a stack transfer that pops four words. The pinned Blanc revision does not accept it. The repository's [Blanc patch](../../patches/README.md) adds it with one lemma, proved against Blanc's EVM semantics, and adds no axiom or assumption.

## Run locally

From the repository root, use the toolchains in the proof workflow. The first command applies the Blanc patch to the fetched Blanc, then builds the shared EVM helpers and both verifier proofs. Rebuild when their sources, pins or the patch change. `check-proxy.py` applies the patch to the Blanc used by `owner-evm`, `lsf-evm` and `wots-evm`, or confirms that it is already there. The script stops if one of their builds predates the patch. The flat proof imports the [callee execution theorem](../../owner-evm/OwnerEvm/Callee.lean), [Safe hashes](../../owner-evm/OwnerEvm/SafeHash.lean) and [word encoding](../../owner-evm/OwnerEvm/WordEncoding.lean) directly. These helpers require no owner model, runtime certificate or joint proof.

```sh
SHARE_LAKE_PACKAGES=1 ./check-proofs.py proofs bytes
python3 formal/flat-owner/check-storage.py
git submodule update --init --depth 1 contracts/lib/safe-smart-account-v1.5.0
python3 formal/flat-owner/check-proxy.py --implementation
```

The transaction guard (the [guard proofs](guard/README.md), their bundle and [check-guard.py](../check-guard.py)) is not covered for this runtime. Its modules are kept but no longer run.

[CheckFlatProxy](../../../contracts/script/CheckFlatProxy.s.sol) deploys the local fixture. [check-proxy.py](../check-proxy.py) compares the implementation's deployed code with the Forge artifact and checks the candidate manifest. [verify.py](verify.py) pins SHA-256 of all 19,629 runtime bytes to `ce2b2139d947b4fdb425f19c38cd567059b6bf7c577dcc0984b9b493d25617ae`. The same script pins the 480-byte leanSphincs-f adapter to SHA-256 `1721a744a77a98f6f2574114797c00424bcb9be51bf54dd545d6029cede5f61f`. The deployment check also compares the dependency with the [proved verifier bytes](../../lsf/LeanSphincsFVerifier.runtime.hex). The 1,251-byte D6 adapter is pinned to SHA-256 `25e72eba69ce4215e9fd37779a6bb7626ab29d2ee2df7452ec86fbe3c61303a2` and its deployment is checked together with the [WOTS verifier](../../wots/test/WotsVerifierD6.runtime.hex). A changed runtime requires review of the target and a new proof run.

The pinned, patched Blanc generator produces separate owner and adapter certificates in a temporary directory. Lean checks the owner certificate in three parts, with at most two parts in parallel. The script compares the images exported from Lean byte for byte with the deployment and the selector list with the compiler's method identifiers. It rejects any reported theorem dependency outside `propext`, `Classical.choice` and `Quot.sound`.

### Developer mode

`--work DIR` keeps the implementation proof in a persistent directory. A module is compiled again only when its `.lean` bytes or one of its imports changed. `--only FOLDER...` checks the base (certificate, lift and dispatch) and the named folders of this directory, with whatever they import, and runs only those folders' result checks. `--jobs N` sets how many certificate parts compile side by side. The default run without `--work` stays fresh and checks everything.

```sh
python3 formal/flat-owner/check-proxy.py --work .work/flat --only retire edit
```

A copied work directory is reused as long as the Lean toolchain, Blanc, the owner-evm, lsf-evm and wots-evm builds and the flat model produce the same `.olean` files. Copy those builds along with it, or build them from the same sources. Each part of the certificate peaks at about 5.4 GB. Two parts side by side peaked at 6.4 GB. Under a 7 GB cap, use `--jobs 1` if the parts must be rebuilt.

During the bytecode port, a built base (certificate, lift, dispatch, both adapter certificates and the Blanc copies) lives in `/mnt/scratch/wl-proof/base/.work/flat`. To check a folder against it from a worktree `W`, use the same Blanc and dependency builds. Then copy the directory and run the check in a shared slot:

```sh
for p in owner-evm lsf-evm wots-evm; do
  ln -sfn /mnt/scratch/wl-proof/tmp/base/pkgx W/formal/$p/.lake/packages
  cp -a /mnt/scratch/wl-proof/base/formal/$p/.lake/build/. W/formal/$p/.lake/build/
done
mkdir -p W/.work && cp -a /mnt/scratch/wl-proof/base/.work/flat W/.work/flat
cd W && PATH=$HOME/.elan/bin:$HOME/.foundry/bin:$PATH /mnt/scratch/wl-proof/slot.sh \
  python3 formal/flat-owner/check-proxy.py --work W/.work/flat --only FOLDER --jobs 1
```

## What the proof establishes

* [Forward execution](liveness/README.md) checks dispatch costs for 25 methods and constructs unique successful executions for all four mutations, both signature methods and all 19 getters. [Edits and resets](actions/README.md) include both verifier calls when required. [Constructor execution](construction/README.md) proves installation from valid inputs with 57,287 gas at frame entry, including the deposit.
* [Getter results](views/README.md) specify the exact ABI return values of all 19 getters: `rowAt`, `historyRoot`, `head`, `retired`, `profileOf`, `active`, the five signing digests, the six permission constants, `planHash` and `era`. The `active` proof gives the value of the admission, retirement and code checks for every input. The `rowAt` execution proof covers stale and current rows and era 1's computed genesis row for arbitrary storage.
* [Reference.refines](reference/README.md) derives the verifier implications for leanSphincs-f and WOTS D6 from the pinned code and the interpretation of the model on the checked statements. [Reference.member_refines](reference/ReferenceMember.lean) applies that result to the proxy.
* [Verifier liveness](adapters/README.md) constructs all four mutations and both Safe validation executions from reference-accepted leanSphincs-f signatures through both pinned runtimes. For WOTS D6 it constructs both Safe validation executions for transactions from reference acceptance at the nonce-selected leaf.
* [Creation](creation/README.md) proves that a successful creation installs the exact proxy and establishes all 16 initial storage words, zero elsewhere, and the represented initial book. The [bootstrap events](creation/README.md#bootstrap-events) survive deposit and both stamp topics agree with genesis replay. It assumes the selected image, zero value and local slot separation.
* [Journal replay](creation/README.md#replay-across-member-calls) composes creation and the four mutations. The member appends the exact events for each call and replay agrees with every live stamp, given the selected plan hashes, group prefix digests and method premises.
* [Calls](Calls.lean) checks every external instruction in the lifted program. STATICCALL limits what an adapter can do. It gives no guarantee that the adapter returns a correct verdict.
* [Execution](Execution.lean) and [Lift](Lift.lean) use the checked certificate to show that a successful execution in Jaune's EVM semantics has a corresponding run of the structured Blanc program. The generator's own self-check is unnecessary for this implication.
* `member_run` specializes the [proxy proof](../proxy/README.md) to this implementation. Given a clean delegated execution, the program runs in the member's context and the proxy returns the same output and final state. The proxy's depth, fork, size and gas premises still apply. The theorem does not establish that the call succeeds.
* [Operation paths](operations/README.md) checks the order of selected helpers and the possible SSTORE counts across the entire program. This result leaves the stack arguments and individual slots open.
* [Edit](edit/README.md) proves the permission checks from live rows and follows non-deletion edits through both verifier branches to all six stored fields. Lean derives the allocator bounds and checks the rotation and delegation restrictions. The [authorization proof](edit/README.md#what-the-verifier-checked) binds each grant and required possession check to its key, canonical digest and exact adapter input. The [survivor and deletion proof](edit/README.md#survivor-and-deletion) checks the named manager in final storage and proves the clearing of all nine row fields. Excluding self-deletion needs an explicit second-preimage premise for the blank tuple. The [storage proof](edit/README.md#registration-and-live-lookup) derives the group update on both paths and the registration stamp on installation. Local slot separation gives the new live row and preservation of unrelated lookups. The [model refinement](edit/README.md#from-a-call-to-a-model-step) derives an Agile step and the new storage relation under the stated representation, environment, layout and hash premises. It connects the stored stamp to reference journal replay.
* For the previous runtime, [guard evidence](guard/README.md) connected a Lean model of preview to the live transaction policy under explicit stamp and allowlist premises. It checked the byte order, link cap and separate fact count. The [compiled guard check](../guard/README.md) proved that an ABI true return on either fixture satisfies this model. The [combined proof](../guard/README.md) followed the compiled hook through signature parsing, row lookup and internal preview. The [threshold proof](guard/BUNDLE.md) identified the counted signatures under the listed Safe, code and state assumptions. These guard proofs are not checked for runtime `05870c16`: the guard is not part of the first launch.
* From PC zero, a successful [installation or replacement](edit/README.md#registration-logs) appends exactly `Installed` and `Written`, in that order. The proofs relate their topics and data to the issuer at entry, the stored stamp, journal replay and the six key fields. [Deletion](edit/README.md#deletion-logs) appends exactly one zero-stamp `Written`. The [member proof](edit/README.md#member-logs) transports both cases through proxy forwarding. Receipt completeness and finality remain external.
* [Dispatch](Dispatch.lean) follows the compiled selector comparisons and excludes successful fallback. The [retirement proof](retire/README.md) follows `retireGroup` from argument decoding through both manager checks, the storage update and the [single group retirement event](retire/README.md#group-retirement-log) at the member. It derives allocator bounds and connects the exact verifier input and reply to the model under explicit assumptions.
* [Configuration](configure/README.md) proves the profile ID, signed order, code checks, both storage branches, and live manager checks before and after the change. Both branches append [one `Configured` event](configure/README.md#configuration-logs) at the member address. The proxy result reaches an Agile catalog step under the stated representation and environment premises.
* [Reset](reset/README.md) binds both signatures to the same plan under separate roles. It proves the first group update, registration stamp and final manager check, then relates the resulting storage to a fresh book under explicit layout and history premises. The [four events](reset/README.md#events) carry the issuer’s pre-reset stamp and the successor stamp reconstructed by replay.
* [Safe signatures](signature/README.md) connects both selectors to counted approvals under storage, profile and verifier premises. Lean derives the Safe hash, transaction nonce response, permissions, WOTS index, exact adapter input and magic return through the member proxy. It also proves when two tree calls select the same index.
* [D6 transaction verification](d6/README.md) connects a counted approval to the reference WOTS root at the nonce-selected leaf. It requires the exact adapter and verifier code at ordinary addresses.
* [Generation bounds and registered profiles](generations/README.md) exclude stale rows becoming live through retirement or reset. The proof carries registration and the zero contents of selected future group heads across calls.
* [Signed credential history](history/README.md) traces a live key to the first manager. For D6 it links the current transaction to the historical leanSphincs-f grant that enrolled the tree. Each historical signature is checked against its own answering world.
* [Single-manager migration](migration/README.md) composes activation, in-place rotation and permanent retirement through the deployed member, including sufficient gas and clean returns under explicit input and environment conditions.
* [Digest binding](refinement/AllEncoding.lean) shows that distinct signed fields with the same digest imply a Keccak collision. Different roles imply a collision in the outer statement.
* [Reusable verification](retire/README.md#what-the-reusable-verifier-proves) follows the adapter into the exact leanSphincs-f verifier and derives reference acceptance for retirement, configuration, edit grants, reusable possession, both reset roles and Safe approvals under the respective key, code and dispatch premises.

The EVM model, Lean kernel and imported definitions underlie these results, including Blanc with the repository's patch. The local deployment link also relies on Forge, the compiler, Lean evaluation and Python comparisons. It queries no live chain.

## Next proof step

Supply read coverage and the local separation conditions for the intended history. Discharge the [remaining retirement obligations](retire/README.md#connecting-the-checks-to-the-model), including the deployment and model interpretation of approved profiles. Check the Safe dispatch, call order, getter responses and state continuity against the chosen deployment. The guard proofs covered two local combinations of immutable inputs of the previous runtime. They must be redone before the guard is used with this owner.
