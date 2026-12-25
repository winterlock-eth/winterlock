# Python reference and test vectors

Start with the [local deployment guide](../contracts/FLAT-DEPLOYMENT.md) to build the flat owner. This directory supplies independent test inputs for cryptography, Safe encodings and one-time signing. It has no wallet or deployment command. The fixtures contain public test secrets. Never fund these identities or import their keys into a wallet.

## Check the reference

Run from the repository root with Python 3.12.

```sh
python3 -m venv signer/.venv
signer/.venv/bin/python -m pip install -r signer/requirements.txt
(cd signer && .venv/bin/python -m unittest)
```

[The ERC-8499 version tests](tests/test_erc8499_versions.py) build the member address from [flat-owner.json](../contracts/flat-owner.json) and compare the D6 derivations for both versions with the [shared vectors](../core/tests/vectors/erc8499_versions.json). This checks the encoding for fixed examples. It does not choose a release version or establish that a device can prevent rollback.

## Reproduce the vectors

Run these commands from the repository root. The temporary output directory keeps the reviewed fixtures unchanged. The Solidity reference cases need Foundry and the [contract dependencies](../contracts/FLAT-DEPLOYMENT.md#reproduce-the-candidate). They use disposable Anvil state.

```sh
out=$(mktemp -d)
signer/.venv/bin/python signer/tools/core_vectors.py "$out"
for name in phrase leansphincs wots safe indices keylog board hbkd erc8499
do
  cmp "$out/$name.json" "core/tests/vectors/$name.json" || exit 1
done
signer/.venv/bin/python signer/tools/gen_vectors.py "$out"
cmp "$out/solidity.json" signer/tests/vectors/solidity.json
```

[The Rust tests](../core/tests/python_vectors.rs) use the reference outputs directly. The [Lean key-log checks](../formal/keylog/README.md) reuse the signing scenarios. `indices.json` covers the two allowed key indices per Safe nonce. WOTS test cases supply explicit seeds. ERC-8499 tree derivation takes an explicit context and salt. The [flat signing rules](../formal/flat-owner/SIGNING.md) describe the separate custody requirements.

## Other independent inputs

- [lsfk_vectors.py](tools/lsfk_vectors.py) runs the upstream leanSphincs-f signer on public inputs. Follow its build instructions and pass the path to `lsfk` and an output directory. Compare `leansphincs_f.json` with the [Rust fixture](../core/tests/vectors/leansphincs_f.json).
- [leansphincs160_vectors.py](tools/leansphincs160_vectors.py) runs upstream's Python reference signer for `leanSPHINCS:160-v1` on public inputs: the file [vendored unchanged](../contracts/vendor/lean-sphincs/README.md) from ethereum/lean-sphincs, which is under audit and may change. `python3 -I signer/tools/leansphincs160_vectors.py standard "$out"` takes about a minute with pycryptodome installed. Compare `leansphincs160.json` with the [Rust fixture](../core/tests/vectors/leansphincs160.json) of the experimental signer in the core. With `automated` in place of `standard` it writes `leansphincs160_automated.json`, one key of the automated profile, in about 1 hour 45 minutes.
- [pin_safe_libs.py](tools/pin_safe_libs.py) refreshes [Safe 1.4.1 library pins](winterlock_signer/safe_libs.json) from the release artifacts built by `contracts/setup.sh`. Run it only when reviewing those libraries. [The app tests](../app/test/multisend-check.test.ts) check the corresponding canonical MultiSendCallOnly code.
- [bench.py](tools/bench.py) measures local WOTS and leanSphincs operations. These timings do not predict deployment or transaction costs.
