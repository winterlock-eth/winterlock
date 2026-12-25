# Ethereum's standalone leanSPHINCS verifier, 20-byte set

These files are copied unchanged from [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) at tag `v0.2`, commit `395169fc92c7c378aa7f39ef9c06af38a2ace67c`. Upstream licenses them under MIT or Apache-2.0: see [LICENSE-MIT](LICENSE-MIT) and [LICENSE-APACHE](LICENSE-APACHE).

**Experimental.** Upstream's README at that commit says: "Under audit. The scheme is currently undergoing an audit and may change for security reasons. Do not use in production." Winterlock tests this verifier and its adapter, [LeanSphincs160Profile](../../src/flat/LeanSphincs160Profile.sol). They are tested, not proved.

| File here | SHA-256 |
|---|---|
| `evm/bytecode/leansphincs.hex` | `9434ff74ad94e5fc7d032da3195fed4b4c0933427c4ab1b11714b29cbefaa006` |
| `evm/bytecode/leansphincs_initcode.hex` | `83e3d3d215042860dd7694187040d07a40801bae0dfd34ef7d47a230577278b0` |
| `evm/asm/main.eas` | `a532e24cab33487869588b2ba2018398fe25775ba11305b2f09e63046ff89d7a` |
| `evm/asm/ctor.eas` | `ecd0814b630fcf3e7f2e721477a37dd4e0a64045b684aa23da3c6b15523aaabe` |
| `evm/src/ILeanSphincs.sol` | `1a4b945cb2694d1dba5a3ae6aeb6cc050ff6c8edeae11bc90b5f352db5fc0c5f` |
| `evm/src/LeanSphincs.sol` | `46a364883b62ac44b331570db27113acca03eff584cf31f26e24892829d09a51` |
| `evm/sphincs.py` | `d6fab46e5a78d1fffe5c4c21644849a7136e82b73b13c361567d2594a171f27e` |
| `evm/README.md` | `a91daad25e033a652b715bc759c4b6d6b09f250f8dbdf54d37c4b6a20744db35` |
| `LICENSE-MIT` | `26e0d1929275b46d985c28ec5b4885f4e6fc207d0ad9277773d58c4c13df3bba` |
| `LICENSE-APACHE` | `965debf943481e06b6b4a2949a18f2f8847062405f667415f762115911412c59` |

Each path is upstream's path, and the files carry no added header. Each of the ten has the same content at tag `v0.1` (commit `8cc0d76`), at tag `v0.2` and at upstream's `main` of 23 December 2026 (commit `f563f22`): their git object names were compared on 25 December 2026. Upstream's earlier Solidity verifier is not copied. Upstream replaced it with this one on 17 December 2026.

The directory is outside `src/`, so the two Solidity files are compiled only where a script or a test imports them. Their pragma, `^0.8.20`, admits this project's compiler.

## The verifier

It is written in [geas](https://github.com/fjl/geas) assembly, not in Solidity. Upstream assembled `asm/main.eas` and `asm/ctor.eas` with geas v0.3.3 into the two files under `bytecode/`, which hold hexadecimal digits without a prefix or a line end. They were not assembled again here: this project deploys upstream's bytes as they are. The target `check` of upstream's Makefile assembles the sources again and compares.

| | Runtime (`leansphincs.hex`) | Creation bytecode (`leansphincs_initcode.hex`) |
|---|---|---|
| Size | 10,362 bytes | 10,380 bytes: an 18-byte constructor, then the runtime |
| keccak256 | `0x7f4f01064748f915da5d2761162d0899c90e50e4071630be24cde7e2200375ba` | `0x9fcb03c933fd8ac29bfe772c8a364251a62022f2e58598d7fc67d029854a058c` |
| SHA-256 of the bytes | `b0374e36ee67b26f2218820bfb1d56850c734e7029ef70c3966b9c8db1c27f3e` | |

The runtime's keccak256 is the constant `RUNTIME_CODEHASH` of `evm/src/LeanSphincs.sol`. `test_pinnedRuntimes` in [LeanSphincs160.t.sol](../../test/flat/LeanSphincs160.t.sol) compares the deployed code with the file, with that constant and with the numbers above.

Its one function is `verify(bytes pk, bytes message, bytes sig) returns (bool)`, selector `0xde8f50a1`. Upstream names the parameter set `leanSPHINCS:160-v1`: hash values are 20 bytes, a public key is 40 bytes (the public seed, then the root), a message is 40 bytes and a signature is 6,772 bytes. The calldata must be the one encoding that `abi.encodeCall` makes: 7,108 bytes, offsets `0x60`, `0xc0` and `0x120`, lengths 40, 40 and 6,772, and zero padding. For a signature that does not fit the key and the message it returns false. For calldata of any other form, and for a call with value, it reverts.

`test_verifierOpcodes` reads every instruction of the runtime. It finds arithmetic, comparison and bit operations, `KECCAK256`, memory operations, jumps, `PC`, pushes, `DUP`, `SWAP`, `RETURN`, `REVERT`, `CALLVALUE` and the three calldata instructions, all of them instructions of the Prague EVM. It finds no instruction that reads or writes storage or transient storage, reads the block, an account or the caller, calls, creates, logs or self-destructs. The first byte is `0x34`, not `0xef`.

## The shared address

[DeployLeanSphincs160](../../script/DeployLeanSphincs160.s.sol) sends the creation bytecode unchanged through the deterministic deployment proxy `0x4e59b44847b379578588920cA78FbF26c0B4956C` with the zero salt. That gives `0x65af858d458f0ddD3191473930570205fA8c065F` on every chain. Two other projects deploy the same bytes through the same proxy. [Safe](https://github.com/safe-fndn/safe-smart-account) at commit `beb51a4d` vendors `leansphincs_initcode.hex` and deploys it for its `LeanSphincsSigner` (`src/deploy/deploy_signers.ts`). [kassandraoftroy/lean-account](https://github.com/kassandraoftroy/lean-account) at commit `c437b9a` does so with the same salt (`script/Deploy.s.sol`, `script/DeterministicDeploy.sol`) and names the same address as `DefaultAuthenticators.LEAN_SPHINCS_EVM`. So a chain needs one instance for all three, and the deployment script keeps an instance that is already there after comparing its code hash. The [deployment notes](../../FLAT-DEPLOYMENT.md#where-the-verifier-is-already-deployed) record where it was found. Upstream itself names no address. [flat-leansphincs-160.json](../../flat-leansphincs-160.json) lists the address and the hashes. The listing approves no deployment.

## Tests and vectors

- Upstream's generated Foundry test, `evm/test/LeanSphincs.t.sol` (about 500 KB), is not copied. Its ten valid vectors are in [leansphincs-160-upstream.json](../../test/fixtures/leansphincs-160-upstream.json), and the tests run them against the deployed runtime. To run upstream's whole test, check upstream out at the commit and run `make test` in its `evm/` directory.
- [sphincs.py](evm/sphincs.py) is upstream's Python reference signer. [leansphincs160-vectors.py](../../script/leansphincs160-vectors.py) uses it to make the other fixtures of signatures, and checks this copy's SHA-256 first.

## A new upstream version

Copy the new files, update the hashes here, in the fixture script and in the tests, and make the fixtures again. Another runtime is another profile: its creation bytecode gives another address, so update the pins in [DeployLeanSphincs160](../../script/DeployLeanSphincs160.s.sol) and the [listing](../../flat-leansphincs-160.json) with it, and compare the new address with the one lean-account names then. A member that admitted the earlier profile keeps it until a manager retires it.
