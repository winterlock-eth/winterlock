# winterlock-core

Winterlock's Rust cryptography and signing rules use `no_std` with `alloc`. Native and WebAssembly tests compare the results with [Python reference vectors](../signer/README.md). For the deployable formats and local integration checks, see [Flat owner signing](#flat-owner-signing).

## What's in

| Module | What | Reference |
|---|---|---|
| `keccak` | keccak256: a small sponge over Keccak-f[1600] from `tiny-keccak` (default) or RustCrypto (`sha3` feature: the `keccak` crate that `sha3` is built on). With both features, `set_backend` picks one at run time. `count` counts permutations. | `keccak.py` |
| `phrase` | 24 BIP-39 words ↔ the 32-byte seed (entropy, SHA-256 checksum), the forgiving parser and its named errors | `phrase.py` |
| `leansphincs` | pruned keys (b = 10 for members and devices), leaves over any range, a key from leaves, sign, verify; a signature in parts (randomizer candidates and FORS trees over any split, then `finish`) for a board's two cores | `leansphincs.py` |
| `leansphincs_f` | leanSphincs-f, the second stateless key type (decisions D16): 4,660-byte signatures, about 37K permutations per signature. Pruned keys (b = 13), stored as one level of the kept subtree (1,024 nodes of level 3, 16 KiB); kept nodes over any range, a key from them, sign, verify, a signature in parts. The browser uses the WebAssembly bindings. | none: `lsfk`, the Rust signer of SPHINCs-, is the reference |
| [`leansphincs160`](src/leansphincs160.rs) | **Experimental.** A signer for Ethereum's `leanSPHINCS:160-v1` key type, with 20-byte hash values: a 40-byte public key, 40-byte messages, 6,772-byte signatures, about 86K permutations per signature. Upstream is under audit and may change. The signer is tested against the reference signer, not proved. Keys from the 32-byte seed for both pruning profiles, stored as one level of the kept part of the top tree (for the standard profile 512 nodes of level 1, 10,240 bytes); kept nodes over any range, a key from them, sign, verify, and the member's form (key material, message, proof). It does not count signatures: [the caller does](#leansphincs160-v1). No WebAssembly binding and no device uses it yet. | `evm/sphincs.py` of [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) at tag `v0.2`, [vendored unchanged](../contracts/vendor/lean-sphincs/README.md) |
| `wots` | D6: leaves over any range, trees and paths, the cache format, `verify_root`, signing only from a key log record | `wots.py` |
| `derive` | ERC-8499 keys, application secrets and tree secrets for an explicit signing context | `erc8499.py` |
| `hbkd` | ERC-8499 (Hash-Based Key Derivation from BIP-39): BIP-39's seed, the root, stateless and stateful seeds, application secrets, SLH-DSA seeds (feature `hbkd`, on by default) | `hbkd.py` |
| [`flat_offline`](src/flat_offline.rs) | Offline D6 review, typed reservation and release after readback | [Phone and board storage tests](../formal/flat-owner/SIGNING.md#offline-signer-tests) |
| [`flat_owner`](src/flat_owner.rs) | Management and Safe approval signatures for the flat owner, D6 derivation and reservation | [v1 Solidity format](../formal/flat-owner/SOLIDITY.md#wire-format-v1) and independent viem vectors in [tests](tests/flat_owner.rs) |
| `stateless` | the two stateless key types behind one interface, and a signature checked before it is released | `leansphincs.py` and upstream signing vectors |
| `safe` | SafeTx (fields in, 320-byte words, EIP-712 hash), SafeMessage, EIP-191 | `safe.py`, `messages.py`, `eip712.personal_hash` |
| `keylog` | key indices, the one-time key rules over a storage trait, and `MemoryLog`, a model of it | `keylog.py` |
| `u256`, `hex`, `abi` | amounts shown exactly, EIP-55 addresses, words, the labelled PRF, CREATE2 | `abi.py`, `safe.fmt_eth` |

Nothing inside is random, reads a clock or does I/O: seeds, tree salts and phrase entropy are parameters.

**Out:** RPC, Safe's Transaction Service, WalletConnect, EIP-712 typed data in general, screens, encryption at rest, the rest of the key log (identity, trees, certificates, device records, moves). These differ between the browser and the board.

## The key log's storage contract

The platform implements `keylog::KeyLogStore`: look up the hash that one-time key `k` of a tree (chain, Safe, root) signed, and append a use.

- `append_use` returns `Ok` only once the use is **durable**: written and flushed (an fsync, a committed IndexedDB transaction, a flash write read back).
- `keylog::record` (or `pick_slot`, then `record_sign`) checks the rules and appends. It returns a `Recorded`, and only a `Recorded` signs a one-time key (`wots::sign_recorded`, `flat_owner::Context::sign_tree`). So the record exists before the signature does; a crash can lose a signature, never its record.
- The rules: a key signs one hash only; the same hash again returns the slot that signed it, without appending. Slot 0 first, slot 1 for a second, different hash at the nonce, then refused (`ThirdVersion`). A key that signed another hash is refused (`KeyReused`). A failing store refuses (`Store`).
- Stateless signatures have no one-time key. They count against the key's budget, so a platform records them before signing too, as the Python signer does.

## Flat owner signing

[The WebAssembly bridge](../core-wasm/src/flat_owner.rs) reads the signer context as five standard ABI words, in order `uint64 chain`, `address owner`, `bytes32 planHash`, `uint128 row`, `bytes32 stamp`. Use the live issuer's context for both sides of an edit or reset. The caller must authenticate that context, review the requested operation and ensure the verifier profile matches the key. Checking the ABI shape cannot establish those facts.

- Management uses `flat_operation_digest` and `flat_sign_operation` with the complete static operation body. The signing call returns the raw proof. Possession and reset acceptance check the incoming material against the signing key.
- Reusable Safe votes use `flat_vote_digest` and `flat_sign_vote` with the transaction fields encoded as in `safe::decode_tx`, or the un-hashed contents of a SafeMessage. Signing returns the inner contract signature. Both reusable paths require the per-key budget's durable digest records, as concatenated 32-byte values read back after writing.
- For the original leanSphincs profile, pass 32 fresh random device bytes to `flat_original_key`. It uses the ERC-8499 EVM sub-root, account 0 and `winterlock.eth/leanSPHINCS-keccak/b10`. The `flat_original_operation` and `flat_original_vote` calls rederive and check the expected public key on each call. They use the same typed digests and conservative 20,000-record budget per key across all chains. Only the original profile takes these 5,684-byte proofs.
- For D6, supply a fresh private random 32-byte salt per enrollment to `TreeBuilder.flat`. Pass the same explicit device derivation ID to `TreeBuilder.flat` and `flat_sign_tree`. Retain the issuer context from creation. The placement commits to its domain, row and stamp, the target row, Safe, start and height. The secret comes from `tree_secret_seed_in` with this placement and salt. The public seed takes the first 16 bytes of a separately labeled hash of placement and salt. Enroll the `flat_tree_material` commitment. This implementation builds full trees of height 1 through 20 with starts below 2³².
- Under a single writer lock, pass the live tree context and complete per-tree history to `flat_tree_use`. Its first byte says whether the use already exists. If new, persist the remaining 40 bytes, the 8-byte big-endian index and **exact typed approval digest**, before calling `flat_sign_tree` with the history read back. The two leaves hash different selectors. Using the bare Safe transaction hash here would omit the row, stamp and selector.

The checks rely on one complete append-only log per actual tree instance. They cannot detect a second signer running from an earlier copy. On loss or suspected rollback, retire the affected group on each chain and enroll fresh keys and trees.

### Offline D6 review

The [offline signer](src/flat_offline.rs) accepts direct ETH payments and zero-value cancellations with empty calldata and no refund. The platform authenticates the live D6 registration, scope and Safe nonce. It provisions the journal header once for a fresh tree. The header commits to the chain, owner, verifier plan, row, stamp, Safe, start, height and tree material. No existing journal or secret may be imported.

1. `Device::review` checks the transaction and replays the journal. Display the account, full transaction, whether the approval repeats a previous one and whether it uses the second leaf. Only cancellation can use that leaf.
2. With the sole writer lock held, reload the journal and call `Review::reserve`. Any change since review requires a new review. Durably commit the returned bytes and read them back under the same lock.
3. `Review::sign` checks the complete readback against the reviewed reservation and recomputes the typed vote. Release the proof only after its local verification succeeds.

The [tests](tests/flat_offline.rs) cover stale approvals, changed registration, malformed history, wrong keys and reservation failures. The [phone and board fixtures](tests/common/offline_d6.rs) use public test secrets. Neither device exposes flat signing to a host. A coherent rollback of all state can evade these checks. If custody or continuity is uncertain, retire the group on every chain and provision fresh keys.

## leanSPHINCS:160-v1

[The module](src/leansphincs160.rs) is experimental. It follows [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) at tag `v0.2` (commit `395169fc`), which is under audit and may change. It is tested against upstream's Python reference signer, not proved. [The contracts' notes](../contracts/FLAT-DEPLOYMENT.md#experimental-profile-for-ethereums-leansphincs-verifier) describe the verifier and the adapter that take its proofs.

- **The key takes the 32-byte secret seed as a parameter.** Deriving that seed from recovery words is not part of the module.
- **Two pruning profiles.** A key keeps the first 2^b leaves of its top tree. The standard profile has b = 10. The automated profile has b = 20 and is the same code: its key is 2^20 one-time keys, about 644 million permutations, so it suits a server and not a board. The profile is part of the key: one seed gives two different keys.
- **What a signer keeps** between signatures, next to the seed: one level of the kept part of the top tree, as the leanSphincs-f key does. `Key::new` makes it, `Key::kept_nodes` returns it and `Key::from_nodes` takes it back, so a later start costs 524 permutations instead of 628,748. The nodes are public values.

  | Kept level, standard profile | To store | Heap of the key | Permutations of a signature, mean |
  |---|---:|---:|---:|
  | 0 | 20,480 B | 41,140 B | about 85,500 |
  | 1, the default | 10,240 B | 20,660 B | about 86,100 |
  | 2 | 5,120 B | 10,420 B | about 87,300 |
  | 3 | 2,560 B | 5,300 B | about 89,800 |
  | 10: only the root, the key made again for each signature | 20 B | 220 B | about 713,600 |

- **Signing is deterministic** and searches four times: for a randomizer whose top leaf is a kept one (1,024 tries on average for the standard profile) and for the counter of each layer's one-time signature (2,017 tries on average each). Each try is one permutation. Each search stops after 2^32 tries, as the specification says, and `Key::sign` then returns an error.
- **The caller counts signatures.** Upstream's limit is 130,687 signing requests for a key of the standard profile and 33,981,680 for the automated one (`STANDARD_LIMIT`, `AUTOMATED_LIMIT`). It counts every request, also a repeated one and one that returns no signature. The module keeps no count. Record each request durably before calling `Key::sign` or `Key::member_proof`, and stop at the limit. A key used in two places, for example in a member and in Safe's own signer contract, has one count. A signer that starts again from an earlier copy of its count signs more than it has counted.
- **The member's form:** key material is `keccak256(pk)`, the message is the 32-byte digest followed by eight zero bytes, and the proof is the public key followed by the signature, 6,812 bytes. `Key::member_proof` makes the proof and checks it before it returns it.

## Testing

```sh
./check.sh          # all three targets
cargo test          # native only
```

`check.sh` runs the tests natively with each keccak backend, in WebAssembly under Node (`wasm32-unknown-unknown` and wasm-bindgen-cli 0.2.130 for `wasm-bindgen-test-runner`), and builds the crate for `xtensa-esp32-none-elf` (espup's toolchain, `cargo +esp`).

[The Python tools](../signer/README.md) generate the shared reference vectors. The core also checks the upstream leanSphincs-keccak known answers in `contracts/test/fixtures/leansphincs-keccak-kat.json`. The [version checks](tests/erc8499_versions.rs) use the [flat manifest](../contracts/flat-owner.json) to reconstruct a member address.

`tests/vectors/leansphincs_f.json` comes from `signer/tools/lsfk_vectors.py`, which runs `lsfk` (SPHINCs- at `61b63f1`; the script says how to build it) and takes the ERC-8499 seeds from the Python signer. `tests/lsfk_vectors.rs` matches it byte for byte, and the upstream leanSphincs-f known answers (`contracts/test/fixtures/leansphincs-f-keccak-kat.json`).

`tests/vectors/leansphincs160.json` comes from `signer/tools/leansphincs160_vectors.py`, which runs upstream's Python reference signer for `leanSPHINCS:160-v1` on public inputs: the file [vendored unchanged](../contracts/vendor/lean-sphincs/README.md) from ethereum/lean-sphincs at tag `v0.2`. `tests/leansphincs160_vectors.rs` matches it byte for byte: five keys of the standard profile and four signatures of each. It also checks upstream's ten valid vectors, changed bits and wrong lengths, and it makes the proofs of the contracts' fixtures again from their seeds and digests (`contracts/test/fixtures/leansphincs-160-adapter.json`, `-rehearsal.json` and `-exit.json`). The Forge tests give those same proofs to upstream's verifier. `tests/vectors/leansphincs160_automated.json` is the same tool's file for the automated profile: one key and two signatures. Its test is native only and not run by default, because the key takes about eight minutes of processor time: `cargo test --test leansphincs160_vectors -- --ignored`.

`cargo run --release --example speed` times the operations natively, with the inputs of `signer/tools/bench.py`.

`cargo run --release --example f_counts --features count` counts the permutations of both stateless key types: a key, and the mean over many signatures. `cargo run --release --example l160_counts --features count` does the same for the experimental leanSPHINCS:160-v1 signer, with the spread over the signatures and the heap in use. `cargo run --release --example f_fixture` writes core-made leanSphincs-f signatures for the contracts' test (`contracts/test/fixtures/leansphincs-f-core.json`).

## Differences from Python

- **Fewer permutations, same outputs.** A WOTS randomizer and the leanSphincs WOTS+C counter absorb their constant first blocks once per signature, not once per try: 2 permutations per WOTS try instead of 3, 1 per WOTS+C try instead of 6.
- **leanSPHINCS:160-v1, the same outputs with less memory.** The reference signer keeps every node of the kept part of the top tree and builds each FORS tree as a list of levels. The Rust signer stores one level of the kept part and computes the one-time keys below it anew for each signature, hashes a FORS tree with a stack of one node per height, and reads the secrets of a SHAKE256 call as it uses them. Where the reference returns `None` (a search that ends after 2^32 tries), Rust returns an error.
- **Tree heights.** The Rust builder refuses trees with real leaves above height 20. The Python WOTS reference permits heights up to 40.
- **Chain ids** are u64.
