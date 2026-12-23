# ERC-8499 compatibility and recovery

**Never restore a one-time tree.** A recovery phrase can reproduce a manager key
only if that key was derived from the phrase and the exact derivation is known.
It cannot recover the record of which WOTS leaves have already signed.
The [browser wallet](../app/README.md) derives its manager key from 24 recovery words
(12 if the person chooses), shows them at setup and restores a wallet from them. Restoring
retires the payment key registered on that network and enrolls a fresh one. It never makes a
payment or one-time key from the words, and refuses a wallet whose manager or signers changed
since. The phone pairing and the `/flat` development pages show no words.
If a profile or device was copied, lost or rolled back, retire its registrations on
every affected chain. Enroll a fresh device and tree with independent randomness.
See [signing assumptions](../formal/flat-owner/SIGNING.md) and
[missed changes on another network](production.md#recover-a-network-that-missed-a-change).

## Identify a manager

The reference tests exercise two derivations for comparison. [Issue #129](https://github.com/winterlock-eth/winterlock/issues/129)
tracks version selection. No release choice is implied by these examples.

1. Preserve the full derivation identifier, public manager key, original member address
   and deployment manifest. A phrase alone does not encode the path.
2. Compare the derived public key and predicted member against independently verified
   records. The address commits to the original manager. Verify later changes against
   canonical history and the current live rows on each chain.
3. Stop on an unknown version, conflicting history or ambiguous match. Creating an
   empty profile would discard usage history. A matching address alone cannot establish
   that a manager still has authority or signature budget available.

## Two pinned drafts

| Test name | ERCs revision | Input to key derivation | First published fingerprint |
|---|---|---|---|
| `direct` | [5e3b94f9487900962002d7daa7b3310e799a78e3](https://github.com/ethereum/ERCs/blob/5e3b94f9487900962002d7daa7b3310e799a78e3/ERCS/erc-8499.md) | Root R | `35d10f26` |
| `subroot` | [95080db7ff9030871dd8de2291bcab4810577681](https://github.com/ethereum/ERCs/blob/95080db7ff9030871dd8de2291bcab4810577681/ERCS/erc-8499.md) | EVM sub-root K | `bfa2d783` |

The EVM revision differs from the original fixture at `dc736dbe` only in the author line. Both drafts extract R with the salt `HBKD/v1` from the BIP-39 seed or a device's 32 random bytes. [PR 2370](https://github.com/ethereum/ERCs/pull/2370) inserts a step before deriving any stateless key, stateful key or application secret.

```
K = HKDF-Expand(R, 0x04 || be16(64) || len8(label) || label, 64)
```

The three synthetic EVM examples use the ASCII label `slip44:60`. Chain labels can only appear directly under R. Named children can nest. The test checks label syntax and depth, without checking coin registration. The fingerprints above use the first published 24-word example. The suite derives SLH-DSA seeds, checks the public seed and hashes the published full public key. It does not implement full SLH-DSA key generation.

## Which identities change

The [Rust tests](../core/tests/erc8499_versions.rs) derive the manager and device
keys, compute the member address with the [local manifest](../contracts/flat-owner.json)
and check that changing the factory or salt changes that address. The
[Python test](../signer/tests/test_erc8499_versions.py) independently encodes the
member initialization and placement of a D6 tree. The [browser test](../app/test/flat-manager.test.ts)
checks the same manager identities through WebAssembly.

The [vectors](../core/tests/vectors/erc8499_versions.json) use public, synthetic inputs.
The manager uses 16 zero bytes of entropy. The device input is 32 bytes of `07`.
The two paths produce different member addresses. Each path keeps the member address
fixed while changing the chain ID across 1, 10 and 42161. This changes the issuer
domain, tree context, public seed and secret. These numbers are test inputs.
They do not authorize deployment on any network.

The [restore examples](../formal/flat-owner/Flat/Restore.lean) show why a copied
log breaks both a one-digest signature budget and one-time signing. These results
apply even when each individual signer follows its local decision rule.

## Reproduce the checks

Set up the [Python environment](../signer/README.md) and [browser tools](../app/README.md).
Run from the root with disposable inputs.

```sh
(cd signer && .venv/bin/python -m unittest tests.test_erc8499_versions)
cargo test --locked --release -p winterlock-core --test erc8499_versions
(cd core && WASM_BINDGEN_TEST_ONLY_NODE=1 cargo test --locked --release --target wasm32-unknown-unknown --test erc8499_versions)
(cd app && npm run wasm && npm test -- test/flat-manager.test.ts)
```
