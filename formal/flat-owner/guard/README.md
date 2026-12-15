# Compiled guard fixtures

[check-guard.py](../check-guard.py) builds the actual [FlatTransactionGuard](../../../contracts/src/flat/FlatTransactionGuard.sol) in a temporary project using the repository's [Forge settings](../../../contracts/foundry.toml). The build uses the six Safe source files imported transitively from the pinned 1.5.0 submodule commit. It needs no Safe deployment or Safe release artifacts.

Run from the repository root with Forge and Solidity 0.8.28 installed. The last command also requires the owner-evm dependencies built by the [proof workflow](../../../.github/workflows/check-proofs.yml).

```sh
git submodule update --init --depth 1 contracts/lib/safe-smart-account-v1.5.0
python3 formal/flat-owner/check-guard.py
python3 formal/flat-owner/check-guard.py --lift
```

With a local Safe checkout containing the pinned commit, use `--safe-root PATH` instead of initializing the submodule. The checker reads the blobs at the gitlink revision. Forge runs offline and the script never broadcasts.

## What is pinned

The [local fixture](CheckGuard.s.sol) deploys two 4,657-byte guard images. Each Safe address is a synthetic twenty-byte value. The runtime hashes identify the candidate [member and direct owner](../../../contracts/flat-owner.json).

| Mode | Safe address bytes | Trusted runtime | Link cap |
| --- | --- | --- | ---: |
| History | `0x11` repeated | FlatMember | 256 |
| Current | `0x22` repeated | FlatSafeOwner | 0 |

Solidity places the Safe address in five PUSH32 operands, the trusted runtime hash in two and the cap in three. The checker resolves each immutable by name through the compiler AST, checks every offset and width, reconstructs the runtime from the template and compares every byte with the deployment. SHA-256 pins cover the template and each instantiated image. Negative checks flip a byte in each occurrence and one byte outside the immutable operands. The initial allowlist lives in storage and is exercised by calls in the fixture.

Both fixtures run preview tests. They cover the current transaction fact, empty and partial evidence, the supplied order, the final stamp, denied authority and acceptance facts, and the 256-link maximum and 257-link rejection. These are local examples and supply no deployment approval.

## What Lean proves

With `--lift`, Blanc generates a fresh certificate for **each** exact runtime. The checker compares the selector to Forge, the complete Lean byte array to the local deployment and the axiom dependencies to the proof workflow’s allowlist.

[PreviewHistory](PreviewHistory.lean) and [PreviewCurrent](PreviewCurrent.lean) start from a fresh EVM frame on a covered fork with the corresponding code, selector `0xc767819d` and canonical evidence offset 96. If execution succeeds and returns the 32-byte ABI word one, [the policy model](../implementation/guard/README.md) returns `some true` for the supplied profile, stamp, evidence slice and initial storage mapping. The calldata can contain bytes after that slice. For each fact the permission test reads the low byte of storage at slot `keccak256(abi.encode(fact, uint256(0)))` on the current target.

* [Entry](PreviewEntry.lean) derives the argument words, 64-bit length bound and calldata coverage. [Gate](PreviewGate.lean) connects the ABI boolean return to the internal result and checks the nonzero role-5 fact and its permission. Both fixtures use this proof. The zero-cap path also requires an empty slice.
* [Bounds](PreviewBounds.lean) proves the history slice contains 1 through 256 whole links. [Link](PreviewLink.lean) follows the checked additions, slicing and three calldata loads per link. [Permit](PreviewPermit.lean) checks every authority and every nonzero acceptance against the initial mapping.
* [Hash](PreviewHash.lean) derives each nonzero registration digest from the compiler’s memory writes and KECCAK256 instructions. [Loop](PreviewLoop.lean) proves the scan advances by 96 bytes, starts with stamp zero and compares the final digest with the supplied stamp. It accounts for 96 bytes of link memory and 192 bytes of hashing workspace per iteration.

The theorems establish soundness of returned approvals. They do not prove availability, classify every false return or revert, or cover another immutable tuple. The policy implication additionally requires the live transaction, stamp history, binding and allowlist premises in [GuardReference](../implementation/guard/GuardReference.lean). The [threshold proof](../implementation/guard/BUNDLE.md) addresses bundle identity under explicit Safe and hook assumptions. Full hook bytecode, receipt provenance and guard installation on an account remain open.
