# Shared EVM lemmas

[Flat owner implementation proofs](../flat-owner/implementation/README.md) use this library and the independent [leanSphincs-f](../lsf-evm/README.md) and [WOTS](../wots-evm/README.md) verifier projects. The [lakefile](lakefile.lean) pins Blanc. This library has no contract model or runtime certificate.

| Module | Use |
| --- | --- |
| [Callee](OwnerEvm/Callee.lean) | Recover a child execution from a successful STATICCALL answer under ordinary dispatch. |
| [FwdCall](OwnerEvm/FwdCall.lean) | Construct a successful call from the child execution with its exact gas cost and memory bounds. |
| [ReturnWord](OwnerEvm/ReturnWord.lean) | Interpret length and equality tests on a verifier reply. |
| [ProxyBase](OwnerEvm/ProxyBase.lean) | Execute individual proxy steps. The [member proof](../flat-owner/proxy/README.md) supplies the target address and runtime. |
| [SafeHash](OwnerEvm/SafeHash.lean) and [WordEncoding](OwnerEvm/WordEncoding.lean) | Form Safe hashes and reason about fixed-width encodings. |

To check this library alone, run the following in this directory with the repository toolchain.

```sh
lake exe cache get
python3 ../patches/blanc.py .   # the repository's Blanc patch (../patches/README.md)
lake build
lake env lean test/axioms.lean
```

The [release record](../../docs/flat-release-evidence.md) identifies the bytecode, checks and assumptions for the candidate. A successful library build on its own makes no claim about a deployment.
