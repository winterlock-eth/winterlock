# FlatMember forwarding proof

Run from the repository root with the toolchains used by the proof workflow.

```sh
./check-proofs.py proofs bytes
python3 formal/flat-owner/check-proxy.py
```

The first command builds the existing Jaune and Blanc dependencies in `formal/owner-evm` and makes the pinned Solidity compiler available. Once these are built, rerun only the second command. It builds `Flat.Agile.Safety`, checks [Forward.lean](Forward.lean) against both projects and rejects any reported axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

## What Lean proves

The proof specializes the existing [proxy machinery](../../owner-evm/OwnerEvm/ProxyBase.lean) to the flat implementation address. It executes the 45 bytes of the ERC-1167 proxy under Jaune's EVM semantics.

* `spawn` and `child_context` show where DELEGATECALL goes and how it passes the input. The code address is `0xE603A09E0942361cb69B6088e350c4346cAe7C25`. The current account remains the member. Caller, value, static flag, calldata, world state and transient storage carry over. No second value transfer occurs.
* `forward` takes an execution of this child frame as a premise. On success the proxy returns the child's bytes with the child's world state and appends the child's logs, in order, to the incoming log list. On explicit revert it reverts with the same bytes and restores the incoming world state and logs. [Member edits](../implementation/edit/README.md#member-logs) specialize this result to the concrete event topics and data.
* `lifts_step` states the remaining connection to the authority model as a hypothesis. Given a representation relating the member's EVM state to the model and a proof that a successful child execution implements a `Flat.Agile.step`, the proxy implements that same step at the member address. The model's surviving manager witness still holds. [All.member_refines](../implementation/refinement/README.md) derives this step for all four mutations of the exact implementation and covers the read-only methods separately.

The theorems assume the exact proxy image, a fresh entry frame, a fork covered by Blanc, available call depth, sizes fitting EVM words and enough gas for forwarding and for copying the result. They assume the target contains 14,407 bytes. That length rules out a delegation designator. The proof allows **any** child code of this length. Exceptional halts and insufficient gas are outside the claim.

### Inverting a successful proxy call

The [getter checker](../implementation/views/README.md) also checks [FlatProxy.delegated](../implementation/views/ViewProxy.lean). It starts with a successful proxy execution and proves the matching child execution and output. It uses `spawnAt`, which computes the minimum of the GAS word and the EIP-150 allowance even when a model balance exceeds 256 bits. The original `spawn` specializes this result to a balance that fits in a word. The converse assumes depth, prefix gas, return size and relay gas. It supplies the delegated row lookup for the history guard fixture.

## How this connects to the candidate

[check-proxy.py](../check-proxy.py) builds a fresh isolated Forge project with the repository's settings. [CheckFlatProxy](../../../contracts/script/CheckFlatProxy.s.sol) installs the deterministic deployer in a local simulation, deploys the shared contracts and executes the real member constructor for the public fixture. That constructor returns custom bytes, so inspecting the generic Solidity runtime artifact would miss the proxy. The check compares all 45 deployed bytes with the image evaluated by Lean. It also checks the target, implementation size, both runtime hashes, deployer, salts, constructor prefix, example address, initial material and era against the candidate inputs. The check also alters each of four address or hash pins and both chain approval flags in turn and requires all six variants to fail. Every public deployment approval must remain disabled.

The compiler, Forge simulation, Lean evaluator and Python comparisons are trusted for this link. The fixture exercises initialization for one input. With [--implementation](../implementation/README.md), the check also specializes forwarding to the exact candidate code and checks its control flow. The [retirement proof](../implementation/retire/README.md) derives the group head update through the proxy and carries both manager checks and the verifier response in the delegated context. The implementation proof derives allocator bounds and the exact verifier call for a represented reusable issuer and matching target epoch. The model step requires a reachable model history, registered profile and environment facts, storage representation and adapter soundness. For leanSphincs-f, the [adapter proof](../implementation/retire/README.md#what-the-reusable-verifier-proves) supplies soundness under the code identity, dispatch and model interpretation premises. The [implementation paths](../implementation/operations/README.md) establish read-only storage preservation and the order of selected helpers and writes. The [creation proof](../implementation/creation/README.md) derives the returned bytes and initial storage for every successful zero-value creation with the selected image, word bounds and local slot assumptions. [Constructor execution](../implementation/construction/README.md) proves that 575,000 gas suffices at creation frame entry under the stated input and code conditions. No chain state is queried and this check grants no release approval.
