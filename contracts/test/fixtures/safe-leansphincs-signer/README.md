# Safe's leanSPHINCS signer factory, as creation code

`LeanSphincsSignerFactory.initcode.hex` is compiled code of [Safe](https://github.com/safe-fndn/safe-smart-account). It is **not** Winterlock's code and not under this repository's licence. Safe's contracts are licensed under LGPL-3.0 (`LGPL-3.0-only` in the source files). The source is in Safe's repository at the commit below.

| | |
|---|---|
| Repository | https://github.com/safe-fndn/safe-smart-account |
| Commit | `beb51a4d01841a86be61f92860ef646907a11045` (branch `main`, 23 December 2026) |
| Contract | `contracts/signers/LeanSphincsSignerFactory.sol`, which carries the creation code of `contracts/signers/LeanSphincsSigner.sol` |
| Other sources | `contracts/common/CodeChecker.sol`, `contracts/interfaces/ILeanSphincs.sol`, `contracts/interfaces/ISignatureValidator.sol` |
| Compiler | solc 0.7.6 (`0.7.6+commit.7338295f`), the default of Safe's `hardhat.config.ts` |
| Settings | optimizer off (`runs` 200), default EVM version, `metadata.useLiteralContent` true, source names as the paths above |
| Constructor argument | the verifier `0x65af858d458f0ddD3191473930570205fA8c065F`, as one ABI word after the creation code |

The file holds 3,513 bytes as hexadecimal digits, with no prefix and no line end: 3,481 bytes of creation code and the 32-byte argument.

| | keccak256 |
|---|---|
| The file's bytes | `0xa3a76833eb8700c6454e7933621f67d280057455a2a8b7cada33a5d0f8bdb065` |
| The factory's runtime, 3,318 bytes | `0x801186c353c1599478636cd487009c401fa0c8d2d7edc5f12d9bd9a0c5bca4ab` |

Sent through the deterministic deployment proxy `0x4e59b44847b379578588920cA78FbF26c0B4956C` with the zero salt, as `deterministicDeployment: true` in Safe's `src/deploy/deploy_signers.ts` does, these bytes give the address `0x03Eb1c20d4aA561aB4C27344489B4482dA97558D`. Sepolia holds a factory at that address. Its runtime hash, read on 25 December 2026, is the one above. An address made this way follows from the creation code, so the factory on Sepolia was created from these bytes. Who sent that transaction is not recorded here.

[LeanSphincs160Exit.t.sol](../../flat/LeanSphincs160Exit.t.sol) deploys the factory from this file and checks the address and both hashes. Nothing in `src/` or `script/` uses it. Safe's signer and factory are on Safe's `main` branch. This repository makes no statement about their review or release state.

## Making the file again

Compile the five sources at the commit with solc 0.7.6 through its standard JSON interface, with the settings above. Take `evm.bytecode.object` of `LeanSphincsSignerFactory` and append the verifier's address as a 32-byte word. Then compare:

```sh
cast keccak "0x$(cat LeanSphincsSignerFactory.initcode.hex)"
cast create2 --deployer 0x4e59b44847b379578588920cA78FbF26c0B4956C \
  --salt 0x0000000000000000000000000000000000000000000000000000000000000000 \
  --init-code-hash 0xa3a76833eb8700c6454e7933621f67d280057455a2a8b7cada33a5d0f8bdb065
cast keccak "$(cast code 0x03Eb1c20d4aA561aB4C27344489B4482dA97558D --rpc-url "$SEPOLIA_RPC")"
```
