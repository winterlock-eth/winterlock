# winterlock-core

Winterlock's Rust cryptography and signing rules use `no_std` with `alloc`. Native and WebAssembly tests compare the results with [Python reference vectors](../signer/README.md). For the deployable formats and local integration checks, see [Flat owner signing](#flat-owner-signing).

## What's in

| Module | What | Reference |
|---|---|---|
| `keccak` | keccak256: a small sponge over Keccak-f[1600] from `tiny-keccak` (default) or RustCrypto (`sha3` feature: the `keccak` crate that `sha3` is built on). With both features, `set_backend` picks one at run time. `count` counts permutations. | `keccak.py` |
| `phrase` | 24 BIP-39 words ↔ the 32-byte seed (entropy, SHA-256 checksum), the forgiving parser and its named errors | `phrase.py` |
| `leansphincs` | pruned keys (b = 10 for members and devices), leaves over any range, a key from leaves, sign, verify; a signature in parts (randomizer candidates and FORS trees over any split, then `finish`) for a board's two cores | `leansphincs.py` |
| `leansphincs_f` | leanSphincs-f, the second stateless key type (decisions D16): 4,660-byte signatures, about 37K permutations per signature. Pruned keys (b = 13), stored as one level of the kept subtree (1,024 nodes of level 3, 16 KiB); kept nodes over any range, a key from them, sign, verify, a signature in parts. The browser uses the WebAssembly bindings. | none: `lsfk`, the Rust signer of SPHINCs-, is the reference |
| [`leansphincs160`](src/leansphincs160.rs) | **Experimental.** A signer for Ethereum's `leanSPHINCS:160-v1` key type, with 20-byte hash values: a 40-byte public key, 40-byte messages, 6,772-byte signatures, about 86K permutations per signature. Upstream is under audit and may change. The signer is tested against the reference signer, not proved. Keys from the 32-byte seed for both pruning profiles, stored as one level of the kept part of the top tree (for the standard profile 512 nodes of level 1, 10,240 bytes); kept nodes over any range, a key from them, sign, verify, [a signature in parts](#a-signature-over-two-cores), and the member's form (key material, message, proof). It does not count signatures: `leansphincs160_budget` does, for a caller that keeps the records. `flat_owner` signs a member's statements with it, and the WebAssembly binding has [calls for a device's own key](#flat-owner-signing). No app, phone or board calls them yet. | `evm/sphincs.py` of [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) at tag `v0.2`, [vendored unchanged](../contracts/vendor/lean-sphincs/README.md) |
| [`leansphincs160_budget`](src/leansphincs160_budget.rs) | **Experimental.** A leanSPHINCS:160-v1 key's signatures through the budget machine of `stateless`: a signature only for the digest recorded last, otherwise what the caller writes first, or that the key is spent. One budget for a member's proofs (6,812 bytes) and for the bare signatures that Safe's own signer takes (6,772 bytes). `sign_spread` does the same over [two cores](#a-signature-over-two-cores). `DEVICE_LIMIT` is the limit of a device's own key, half of upstream's. It holds no storage: [the caller keeps the records](#the-signature-budget). | The machine is `device/src/stateless.rs`, with its proofs in `formal/device`. This module and the signer are tested, not proved |
| `wots` | D6: leaves over any range, trees and paths, the cache format, `verify_root`, signing only from a key log record | `wots.py` |
| `derive` | Keys, application secrets and tree secrets under ERC-8499's earlier drafts (`hbkd`), for an explicit signing context | `erc8499.py` |
| `hbkd` | ERC-8499's earlier drafts (Hash-Based Key Derivation from BIP-39, HKDF-SHA512), which the phone and the extension use: BIP-39's seed, the root, stateless and stateful seeds, application secrets, SLH-DSA seeds (feature `hbkd`, on by default) | `hbkd.py` |
| [`slip28`](src/slip28.rs) | ERC-8499's key paths: SLIP-0021 nodes over a recovery phrase's BIP-39 seed, the SLIP-0028 path of a key pair on Ethereum with its label rules, [the seed of the default leanSPHINCS:160-v1 key](#the-default-key-from-recovery-words), and the seed of [a device's own key](#a-devices-own-key) from its 32 random bytes (feature `hbkd`). Another derivation than `hbkd`: the same words give unrelated keys. The WebAssembly binding uses it for a device's own key. No app, phone or board uses it yet. | The ERC's `reference.py` and its vectors, copied unchanged |
| [`flat_offline`](src/flat_offline.rs) | Offline D6 review, typed reservation and release after readback | [Phone and board storage tests](../formal/flat-owner/SIGNING.md#offline-signer-tests) |
| [`flat_owner`](src/flat_owner.rs) | Management and Safe approval signatures for the flat owner, D6 derivation and reservation. Also by a leanSPHINCS:160-v1 key through its budget, which is experimental | [v1 Solidity format](../formal/flat-owner/SOLIDITY.md#wire-format-v1) and independent viem vectors in [tests](tests/flat_owner.rs). For a leanSPHINCS:160-v1 key, [the statements of the contracts' tests](tests/flat_owner_160.rs) |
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
- For a leanSPHINCS:160-v1 device key, which is experimental (tested, not proved), pass 32 fresh random device bytes to `flat_l160_key`. The bytes are the entropy of a 24-word phrase of the key's own, and the key is that phrase's default key by ERC-8499's path ([below](#a-devices-own-key)). The call returns the public key (40 bytes), the key material that a member stores (its keccak256, 32 bytes) and the kept nodes (10,240 bytes). Store the public key and the nodes: they are public values. `flat_l160_operation` and `flat_l160_vote` take the entropy, the expected public key and the nodes. They open the key again on each call and refuse another public key. They sign the same typed digests and return the 6,812-byte proof, or the vote's envelope around it. They sign only the digest that the key's durable records hold last: `flat_l160_step` says whether to record a digest first, with a limit of 65,343 records per key across all chains (`DEVICE_LIMIT`). `flat_l160_verify` checks a proof against a public key. Only a member that has admitted the experimental profile takes these proofs. In the core, `Context::sign_operation_160` and `Context::sign_vote_160` take the key and its budget, and sign only through [`leansphincs160_budget`](#the-signature-budget).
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

- **The key takes the 32-byte secret seed as a parameter.** Deriving that seed from recovery words is not part of the module: [`slip28`](src/slip28.rs) does it for the default key ([below](#the-default-key-from-recovery-words)).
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
- **The caller counts signatures.** Upstream's limit is 130,687 signing requests for a key of the standard profile and 33,981,680 for the automated one (`STANDARD_LIMIT`, `AUTOMATED_LIMIT`). It counts every request, also a repeated one and one that returns no signature. The module keeps no count. Record each request durably before calling `Key::sign` or `Key::member_proof`, and stop at the limit. A key used in two places, for example in a member and in Safe's own signer contract, has one count. A signer that starts again from an earlier copy of its count signs more than it has counted. [`leansphincs160_budget`](src/leansphincs160_budget.rs) signs through the budget machine instead ([below](#the-signature-budget)).
- **The check code** of a key is eight words that two screens show for a person to compare before the key is allowed (`check_code`, from the 32 bytes of key material). It has 88 bits: another key of this type costs about three hashes a try. `tests/key_check_code.rs` checks it against vectors from another program (`tests/vectors/key_check_code.py`).
- **The member's form:** key material is `keccak256(pk)`, the message is the 32-byte digest followed by eight zero bytes, and the proof is the public key followed by the signature, 6,812 bytes. `Key::member_proof` makes the proof and checks it before it returns it.

### A signature over two cores

A caller with two cores signs with `sign_spread` of [`leansphincs160_budget`](src/leansphincs160_budget.rs). It asks the same budget machine as `sign` ([below](#the-signature-budget)) and gives the same answers, the same bytes and the same errors. The caller passes `both`, which runs two pieces of work at the same time and returns when both are done, as the board's `Platform::both` does. `both` is called only when the machine says sign.

| Phase | Permutations, mean | Over two cores |
|---|---:|---|
| Randomizer search | about 1,000 | rounds of 128 candidates for each core; the least hit wins, as on one core |
| 17 FORS trees | 37,366 | the first core, with 3 of the one-time keys |
| 66 one-time keys: two lower trees of 32, and 2 under the kept node | 40,458 | the second core, 63 of them |
| Three one-time signatures, with their counter searches | 7,194 | one core |
| The check of the signature | 920 | one core |

- **What the caller waits for** is about 47,900 permutations on average for a key stored from level 1, against about 87,000 on one core. The longer half of the FORS trees and one-time keys is 39,209 of that, the end on one core about 8,100 and the search about 600. The split is computed from the kept level.
- **Making the key** splits in the same way: `plan`, then `nodes` for each half of the kept nodes, then `Key::from_nodes`. Each half is 314,112 permutations.
- **The parts** are public in [`leansphincs160`](src/leansphincs160.rs): `Key::grind_range` for the randomizer, `Key::fors_part` for any range of the FORS trees, `Key::leaves_part` for any range of the one-time keys, and `Key::finish`. `Key::sign` is these four in order. They count nothing and check nothing, so use `sign_spread`.
- **A half that did not run** gives an error and no signature, in every phase. A half that ran twice changes nothing.
- **What the check at the end does not find.** A wrong one-time key in a lower tree, or a wrong FORS path with a root that fits it, can still give a signature that verifies. In it a one-time key signs another value than in the right signature, which weakens the key. So `Key::finish` must get only what the key's own parts returned. A computing error inside a part can have the same effect, on one core as on two. Nothing here detects that.

### The default key from recovery words

[`slip28`](src/slip28.rs) follows ERC-8499, "Post-Quantum Key Paths for Ethereum Wallets": a SLIP-0021 tree over the phrase's BIP-39 seed, and in it the SLIP-0028 path of a key pair. Each string is one label:

```text
m / "SLIP-0028" / "60" / account / "default" / "leanSPHINCS:160-v1" / key index / "seed"
```

The key of that node, 32 bytes, is the seed of a leanSPHINCS:160-v1 key of the standard profile. Winterlock's default key is account 0, key 0.

- **From a phrase as the core holds it.** `phrase_master` takes the 32 bytes of BIP-39 entropy of 24 words and `phrase_master_12` the 16 bytes of 12 words, both without a passphrase. They make BIP-39's seed (PBKDF2, 2,048 rounds) and its master node. `leansphincs160_seed` and `leansphincs160_key` take that node, the account and the key index.
- **Any path.** `Node` is SLIP-0021 for any label: `master`, `child`, `index` for an integer label, `key`. `key_pair` is the path of any account type and scheme, and `input_key` the 32 bytes of which an input value is the first part. They check what a program can check: an account type and a scheme label are 1 to 110 bytes of ASCII from 0x21 to 0x7e, the scheme label differs from the path's other labels, an input label has at most 110 bytes, and integers are written in their shortest decimal form. The account and the key index are a `u32`: the specifications name no largest one.
- **Not final.** The label `default` and the scheme label `leanSPHINCS:160-v1` are in a change to the ERC made on 25 December 2026 (`44b2516e`), which was not merged when this was written. SLIP-0028 is a draft (pull request 2136 of satoshilabs/slips at `3270eaa6`). If a label changes, the same words give other keys.
- **Another derivation than `hbkd` and `derive`.** Those follow the ERC's earlier drafts and stay as they are: the phone and the extension use them. The same words give unrelated keys there and here.
- **The words give the key, not its count.** A key made again from its words may have signed before, on this device or on another. The ERC says that a wallet must not assume a restored key has never signed.

### A device's own key

A key that a device makes for itself is not a key of the wallet's recovery words. `leansphincs160_device_seed` and `leansphincs160_device_key` in [`slip28`](src/slip28.rs) take the device's 32 random bytes.

- **The rule.** The 32 bytes are the BIP-39 entropy of a 24-word phrase of the key's own, without a passphrase. The key is that phrase's default key: account 0, key 0. The two functions are `leansphincs160_seed` and `leansphincs160_key` of `phrase_master(entropy)`.
- **Why.** Every leanSPHINCS:160-v1 key of the wallet is then a key by the ERC's path, from recovery words or from a device. The 32 bytes can be written as 24 words (`phrase::to_phrase`), and a program that follows the same path makes the key again from them.
- **Another derivation than `derive` and `hbkd`,** which make a device's keys of the older types from its random bytes. The same 32 bytes give unrelated keys there and here.
- **The cost** is one PBKDF2 of 2,048 rounds for each call, also when a key is opened again from its kept nodes.
- **The limit.** A device counts such a key to `DEVICE_LIMIT`, 65,343 records, which is half of upstream's limit ([below](#the-signature-budget)).

### The signature budget

[`leansphincs160_budget`](src/leansphincs160_budget.rs) signs with a key only through the budget machine that counts the other stateless keys' signatures (`stateless::budget`: `Budget`, `decide`, `read`). It adds no rule to the machine and holds no storage.

```text
b = the key's budget from storage: every record read in (replay), or the stored count and last digest
loop:
  match sign(key, &b, digest):
    Spent      -> refuse: the key has given all its signatures
    Write(d)   -> append d to storage, durably (written and read back); read(&mut b, &d)
    Signed(s)  -> s.member_proof() or s.signature(); stop
```

A caller with two cores calls `sign_spread(key, &b, digest, both)` in the place of `sign` ([above](#a-signature-over-two-cores)).

- **What is counted.** A record is one 32-byte digest, and the budget counts records. The digest recorded last signs again without a record, because signing is deterministic: the same key and digest give the same bytes. Any other digest needs a new record, also one that was recorded earlier. A record stays counted when no signature follows it. Upstream's limit counts every request, also a repeated one: not counting the repeat of the last digest rests on that determinism, which is tested and not proved.
- **The limit** is the caller's `Budget::new(limit)`: `STANDARD_LIMIT` (130,687) for a key of the standard profile, or less. `sign` refuses a budget above the profile's limit. `DEVICE_LIMIT` (65,343) is half of upstream's limit, for a key that a device made itself. A device that loses its whole count once, for example to a restored backup, and counts to this limit again has recorded at most 130,686 digests, which is inside upstream's limit. This margin is chosen here, not proved. It covers one such loss, and no second device with the same key.
- **One budget for both uses.** A member's digest and the hash that a Safe passes to Safe's own `LeanSphincsSigner` are both signed as 32 bytes and eight zero bytes. For the same 32 bytes the signature is the same, so one record covers both. `Signed::member_proof` is the public key and the signature (6,812 bytes), `Signed::signature` the signature alone (6,772 bytes). Nothing but the 32 bytes separates the two uses.
- **What the caller persists** for each key: every digest that `Write` names, in order, or the count and the last digest. The record is durable before the caller asks again, so before a signature exists. One list for all uses of the key, on every chain.
- **What it cannot see.** Whether the budget it is given is the one the records give, and whether the records are complete. A second device with the same key, a restored backup and storage set back each sign more than one budget counts.
- **Proved and not proved.** [formal/device](../formal/device/README.md) proves about the machine that, from a key with no signature given and in every run of its model, every digest it says to sign is one of at most `limit` digests. That assumes one history with every record of the key, and a restart that reads every record again: a caller that keeps only the count and the last digest answers for their being what the records would give. Nothing is proved about this module, about the signer or about upstream's limits.

## Testing

```sh
./check.sh          # all three targets
cargo test          # native only
```

`check.sh` runs the tests natively with each keccak backend, in WebAssembly under Node (`wasm32-unknown-unknown` and wasm-bindgen-cli 0.2.130 for `wasm-bindgen-test-runner`), and builds the crate for `xtensa-esp32-none-elf` (espup's toolchain, `cargo +esp`).

[The Python tools](../signer/README.md) generate the shared reference vectors. The core also checks the upstream leanSphincs-keccak known answers in `contracts/test/fixtures/leansphincs-keccak-kat.json`. The [version checks](tests/erc8499_versions.rs) use the [flat manifest](../contracts/flat-owner.json) to reconstruct a member address.

`tests/vectors/leansphincs_f.json` comes from `signer/tools/lsfk_vectors.py`, which runs `lsfk` (SPHINCs- at `61b63f1`; the script says how to build it) and takes the ERC-8499 seeds from the Python signer. `tests/lsfk_vectors.rs` matches it byte for byte, and the upstream leanSphincs-f known answers (`contracts/test/fixtures/leansphincs-f-keccak-kat.json`).

`tests/vectors/leansphincs160.json` comes from `signer/tools/leansphincs160_vectors.py`, which runs upstream's Python reference signer for `leanSPHINCS:160-v1` on public inputs: the file [vendored unchanged](../contracts/vendor/lean-sphincs/README.md) from ethereum/lean-sphincs at tag `v0.2`. `tests/leansphincs160_vectors.rs` matches it byte for byte: five keys of the standard profile and four signatures of each. It makes the same signatures from parts, with different splits, and shows what wrong parts give. It also checks upstream's ten valid vectors, changed bits and wrong lengths, and it makes the proofs of the contracts' fixtures again from their seeds and digests (`contracts/test/fixtures/leansphincs-160-adapter.json`, `-rehearsal.json` and `-exit.json`). The Forge tests give those same proofs to upstream's verifier. `tests/vectors/leansphincs160_automated.json` is the same tool's file for the automated profile: one key and two signatures. Its test is native only and not run by default, because the key takes about eight minutes of processor time: `cargo test --test leansphincs160_vectors -- --ignored`.

`tests/vectors/slip28.json` and `tests/vectors/slip28_leansphincs160.json` are ERC-8499's `assets/erc-8499/vectors.json` and `leansphincs-public-keys.json`, copied unchanged (CC0) from the ERC's change `44b2516e`. `tests/slip28.rs` checks every row of the first: the input values of ML-DSA, SLH-DSA, ML-KEM, leanSPHINCS and LMS key pairs, the wallet identifier and the account secret. It makes the six public keys of the second from their words, and the test case of the ERC's text. For other phrases of 12 and 24 words, accounts and key indices it holds the values of the ERC's `reference.py` and of upstream's reference signer. `tests/leansphincs160_budget.rs` runs the budget's loop to small made-up limits, reads the records again after a restart, and compares both forms of a signature with the fixture of the contracts' exit test. It also compares `sign_spread` with `sign`: the halves in order, in reverse order and on two threads, a `both` that leaves out or repeats a half at any of its calls, and no call of `both` when the budget gives no signature.

`tests/flat_owner_160.rs` signs flat owner statements with a leanSPHINCS:160-v1 key: possession and acceptance, a vote's envelope part by part, and the budget's refusals. Its last test takes the statements of the contracts' tests on local Safes (`contracts/test/flat/LeanSphincs160.t.sol` and `LeanSphincs160Exit.t.sol`). Those tests record in `leansphincs-160-rehearsal.json` and `leansphincs-160-exit.json` what each digest is made of: the signer's context, and the operation with its body or the Safe with its transaction. They give the fixtures' signatures, which upstream's reference signer made, to the member and to the Safe. From the same inputs `Context` must make the same digest, and the key the same proof and the same envelope, byte for byte: 6 management statements and 10 approvals of Safe transactions. No approval of a Safe message is among them.

`cargo run --release --example speed` times the operations natively, with the inputs of `signer/tools/bench.py`.

`cargo run --release --example f_counts --features count` counts the permutations of both stateless key types: a key, and the mean over many signatures. `cargo run --release --example l160_counts --features count` does the same for the experimental leanSPHINCS:160-v1 signer, with the spread over the signatures and the heap in use, and for each half of a signature over two cores. `cargo run --release --example f_fixture` writes core-made leanSphincs-f signatures for the contracts' test (`contracts/test/fixtures/leansphincs-f-core.json`).

## Differences from Python

- **Fewer permutations, same outputs.** A WOTS randomizer and the leanSphincs WOTS+C counter absorb their constant first blocks once per signature, not once per try: 2 permutations per WOTS try instead of 3, 1 per WOTS+C try instead of 6.
- **leanSPHINCS:160-v1, the same outputs with less memory.** The reference signer keeps every node of the kept part of the top tree and builds each FORS tree as a list of levels. The Rust signer stores one level of the kept part and computes the one-time keys below it anew for each signature, hashes a FORS tree with a stack of one node per height, and reads the secrets of a SHAKE256 call as it uses them. Where the reference returns `None` (a search that ends after 2^32 tries), Rust returns an error.
- **Tree heights.** The Rust builder refuses trees with real leaves above height 20. The Python WOTS reference permits heights up to 40.
- **Chain ids** are u64.
