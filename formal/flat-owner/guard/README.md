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

## Proof boundary

With `--lift`, Blanc generates a fresh certificate for the exact **history** image. [PreviewEntry](PreviewEntry.lean) checks that a successful execution from a fresh frame with selector `0xc767819d` and evidence offset 96 reaches the internal preview body at PC `0x3ad`. The theorem fixes the full stack and memory at that point. The arguments are the supplied profile and stamp, byte offset 132 and the evidence length. The free memory pointer starts at 128. That length fits 64 bits and the full slice lies within calldata. The internal result continues to the ABI boolean return wrapper. The checker compares the selector to Forge and the complete Lean byte array to the local deployment.

The [policy proof](../implementation/guard/README.md) starts from a Lean model of preview. Relating the compiled loop and returned boolean to that model remains open. The certificate is specific to the stated history fixture. A different immutable tuple changes deployed code and requires its own checked image or a proof parameterized by immutable values. The checks do not establish bundle identity, receipt provenance or a guard installation on an account.
