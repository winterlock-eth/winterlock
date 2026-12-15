# Ethereum's leanSPHINCS reference verifier, 20-byte set

These files are copied unchanged from [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) at commit `27c690a43fef4df2077002ab50bbbd0fd5c79f49`. Upstream licenses them under MIT or Apache-2.0: see [LICENSE-MIT](LICENSE-MIT) and [LICENSE-APACHE](LICENSE-APACHE).

**Experimental.** Upstream's README at that commit says the scheme is under audit, may change for security reasons and must not be used in production. Winterlock tests this verifier and its adapter, [LeanSphincs160Profile](../../src/flat/LeanSphincs160Profile.sol). It has proved neither.

| File here | SHA-256 |
|---|---|
| `evm/src/LeanSphincs.sol` | `756e1eda78267330c10b4312d7d25c98352b8e0292a7e00ce87b10313330e708` |
| `evm/foundry.toml` | `ee81c574b1cf3aafa8f16fab0129e064d2eb013609d78b27803934e82db0eb47` |
| `evm/sphincs.py` | `b80cd4b8a990767db7bfa9fcf3c1fdc6f36070d5d39475e4860624407c115fa6` |
| `LICENSE-MIT` | `26e0d1929275b46d985c28ec5b4885f4e6fc207d0ad9277773d58c4c13df3bba` |
| `LICENSE-APACHE` | `965debf943481e06b6b4a2949a18f2f8847062405f667415f762115911412c59` |

Each path is upstream's path. The files carry no added header, unlike the other vendored code: the verifier's runtime ends in a hash of the compiler's metadata, and that metadata covers the source bytes and the path `src/LeanSphincs.sol`.

## The parameter set

Upstream names it `leanSPHINCS:160-v1`. Hash values are 20 bytes. A public key is 40 bytes, the public seed followed by the root. A message is 40 bytes. A signature is 6,772 bytes. The verifier's one function is `verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig)`. It refuses a key half with any of its 12 low bytes set and a second message word with any of its 24 low bytes set.

## The build and the pinned runtime

[setup.sh](../../setup.sh) runs `forge build --root vendor/lean-sphincs/evm`, which uses upstream's own [foundry.toml](evm/foundry.toml): solc 0.8.39, via-IR, optimizer with 1,000,000 runs, EVM version cancun and the default metadata hash. The directory is outside `src/` because the file's pragma excludes this project's compiler, 0.8.28.

| | |
|---|---|
| Runtime | 11,918 bytes |
| keccak256 | `0x5fa3df472a4ef0f93e961f7171c66cd6d125d10c54b6ab915d5fff524642cb40` |
| SHA-256 | `5f6bd3a62b12f86d64c7fc9f57e8c015666352d575b620b610e84c185a4f7877` |

Forge 1.9.0 gives these bytes here and from upstream's own tree at that commit (compared on 15 December 2026). `test_pinnedRuntimes` in [LeanSphincs160.t.sol](../../test/flat/LeanSphincs160.t.sol) fails when they change. [flat-leansphincs-160.json](../../flat-leansphincs-160.json) lists the verifier's salt and predicted address for a deterministic deployment. The listing approves no deployment.

## Tests and vectors

- Upstream's generated Foundry test, `evm/test/LeanSphincs.t.sol` (525 KB), is not copied. Its ten valid vectors are in [leansphincs-160-upstream.json](../../test/fixtures/leansphincs-160-upstream.json), and the tests run them against the pinned runtime. To run upstream's whole test, check upstream out at the commit and run `forge test` in its `evm/` directory: it builds the same runtime.
- [sphincs.py](evm/sphincs.py) is upstream's Python reference signer. [leansphincs160-vectors.py](../../script/leansphincs160-vectors.py) uses it to make the other two fixtures.

## A new upstream version

Copy the new files, update the hashes here, in the fixture script and in the tests, and make the fixtures again. Another verifier runtime is another profile at another address: update the pins in [DeployLeanSphincs160](../../script/DeployLeanSphincs160.s.sol) and the [listing](../../flat-leansphincs-160.json) with it. A member that admitted the earlier profile keeps it until a manager retires it.
