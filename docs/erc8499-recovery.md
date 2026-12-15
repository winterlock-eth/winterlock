# ERC-8499 compatibility and recovery

[Issue #129](https://github.com/winterlock-eth/winterlock/issues/129) tracks recovery across versions. The browser, Android signer and board share both derivations in the Rust core. New admin and payment keys use the [EVM sub-root in PR #2370 at 95080db](https://github.com/ethereum/ERCs/blob/95080db7ff9030871dd8de2291bcab4810577681/ERCS/erc-8499.md). This is a draft. The contract, verifier, key type and account index are unchanged.

The backup examples below cover earlier test clients. For the flat candidate, follow
the [one-time signing rules](../formal/flat-owner/SIGNING.md). Recovering a permanent
identity never authorizes reuse of a one-time tree. Choose the recovery version and
verify the predicted member address before relying on any derivation.

## Browser backups

Keep the 12 words, the derivation shown after the word check and the full Winterlock signer address. The personal Winterlock Wallet address also works for recovery. A team Safe address can belong to many signers.

- **Existing installation.** Opening database version 5 leaves the records untouched and prevents version 4 clients from opening the upgraded database. The browser authenticates each new key’s derivation identifier with its encrypted seed and each tree’s identifier with its salt. Missing identifiers on earlier records mean direct derivation. Unknown identifiers stop signing. Tree renewal uses the device’s recorded path.
- **After a password reset.** When Winterlock knows the previous signer, it checks both key versions locally for browser recovery. A phone or board must also return the original signer before it can pair. If you moved the admin key, verify the move for that signer. The extension remembers the signer across panel closes within the browser session. To create a different wallet, explicitly end recovery and return to setup.
- **With a saved address.** Enter the full signer or personal wallet address to match the key version locally. This works even before the first payment and keeps the unused addresses out of the network search.
- **With only the words.** Leave the address blank to see the signer and personal wallet addresses for both versions. The browser checks signer contracts and personal wallet balances for ETH and common tokens on enabled networks. RPC providers may link all four addresses. A deployed signer must have the expected proxy code and admin key.
- **Before your first payment.** Your personal wallet can already hold funds while both contracts are undeployed. If just one version has a balance or a verified signer, compare the wallet address with a past transfer, select “I recognize this wallet” and confirm the signer. Anyone can send funds to either address. A balance alone cannot identify your wallet.
- **If unsure.** Expand “Which balances did Winterlock check?” to see the assets checked on each network. Use the receiving address on your original transfer for other tokens. Winterlock requires a full address from your records if the search is incomplete or fails to identify a single wallet. Stop if you cannot verify it.
- **Pairing.** The browser checks the current admin key using the chain and the relayer’s history. If the admin has moved, use the current admin device. Restoring words pairs a fresh device with a new signing tree. It never reconstructs spent one-time keys. A restored direct admin can authorize an EVM-derived browser device.

## Offline backups

Keep the words on the offline device. Record the key version and the full address shown during setup alongside the paper backup. A move to new admin words keeps the original signer address. Preserve that address separately from the address derived from the new words and key version. Avoid running two devices with the same admin words and separate signing histories.

- **Android.** Typed words and both SeedQR formats contain no path information. With a signing history, the phone checks both derived public keys against the current and pending admin keys. Exactly one must match. A fresh installation shows both candidate addresses and public keys for comparison with your records. Stop if you cannot identify the key. The app does not save the admin words.
- **Testnet companion.** The encrypted transaction state binds the derivation to the payment seed, salts and usage history. Version 1 stays direct. Version 2 uses EVM even when the admin is legacy. Replacing a lost phone requires a fresh payment key and retiring the old slot.
- **Board.** Existing flash records retain their original path and signing history. During recovery choose the recorded path and check the full address made by the words before setting a PIN. Go back to try the other path if needed. If the key took over another signer, use the existing procedure to recover that association. A fresh recovery cannot reconstruct the old board’s log.

Earlier apps and firmware cannot recover new EVM words. Use a compatible build and keep existing records in place. The QR and USB formats still convey the public key and owner. No derivation setting is inferred from a connected peer.

All three platforms use account zero with Winterlock’s key types. The SLH-DSA fingerprints below are reference examples for the published test phrases.

## Two pinned drafts

| Test name | ERCs revision | Input to key derivation | First published fingerprint |
|---|---|---|---|
| `direct` | [5e3b94f9487900962002d7daa7b3310e799a78e3](https://github.com/ethereum/ERCs/blob/5e3b94f9487900962002d7daa7b3310e799a78e3/ERCS/erc-8499.md) | Root R | `35d10f26` |
| `subroot` | [95080db7ff9030871dd8de2291bcab4810577681](https://github.com/ethereum/ERCs/blob/95080db7ff9030871dd8de2291bcab4810577681/ERCS/erc-8499.md) | EVM sub-root K | `bfa2d783` |

The EVM revision differs from the original fixture at `dc736dbe` only in the author line. Both drafts extract R with the salt `HBKD/v1` from the BIP-39 seed or a device's 32 random bytes. [PR 2370](https://github.com/ethereum/ERCs/pull/2370) inserts a step before deriving any stateless key, stateful key or application secret.

```
K = HKDF-Expand(R, 0x04 || be16(64) || len8(label) || label, 64)
```

All three launch networks use the ASCII label `slip44:60`. Chain labels can only appear directly under R. Named children can nest. The test checks label syntax and depth, without checking coin registration. The fingerprints above use the first published 24-word example. The suite derives SLH-DSA seeds, checks the public seed and hashes the published full public key. It does not implement full SLH-DSA key generation.

## Which identities change

The [core derivations](../core/src/derive.rs) use account zero. The test keeps all parameter sets and labels constant.

| Path | Effect of inserting K |
|---|---|
| [Admin](../core/src/admin.rs), [WASM](../core-wasm/src/lib.rs), [Android](../android/rust/src/lib.rs), [board](../hardware/board-signer/logic/src/keys.rs) | The same 12 words via `phrase_root_12` yield a different `winterlock.eth/leanSPHINCS-f-keccak/b13` key. A first admin key determines the original owner through CREATE2. |
| WASM device and [Android companion](../android/rust/src/companion.rs) | The same saved random input via `device_root` yields a different device key. The existing owner's slot still names the previous key. |
| WASM and Android trees | `tree_secret_seed_in` changes even with the same tree height, salt and place. The place digest binds chain ID, owner, Safe, slot, setting and start. Keep per-chain logs separate. |
| [Python reference](../signer/winterlock_signer/erc8499.py) and the older core paths | The 24-word member and device derivations use the b10 key type. The gas application secret changes too. Compare generic HBKD outputs across implementations. The older Keccak-only CLI has its own recovery rules. |

The Winterlock example uses 16 zero bytes of entropy (11 repetitions of `abandon` followed by `about`), empty passphrase, device input `07` repeated 32 times, Safe `22` repeated 20 times, slot and setting 1, start 0, height 10 and salt `a5` repeated 32 times. The exact same first admin identity applies on chains 1, 10 and 42161 for identical creation inputs. Tree contexts and seeds differ across those chains.

| Single change from the direct example | Predicted original owner |
|---|---|
| Baseline | `0xbbffcbbc0164edec8cc55717bf13bff83b5438a5` |
| EVM sub-root | `0x08a3608fc925f5ade09b9d81acb56037418cd495` |
| First verifier address set to 20 bytes of `33` | `0xbbb7eb22d9784a90540a515f407ec70dd7fe5ab5` |
| Owner implementation address set to 20 bytes of `44` | `0xded200bbc57722dd480305510b7c990aed823a25` |

These are synthetic predictions. Rotating a key in an existing owner preserves its address.

## Release review and future backup formats

1. Give each reviewed derivation an immutable identifier covering the exact draft and label path. The short names above are fixture names. Store the identifier per admin and per device, key type, account, original owner address, first key and verifier, creation manifest including deployer, salt and implementation, and authenticated update history. Bind each Safe, chain and slot to that identity. Preserve existing records through upgrades.
2. Include those identifiers, public keys and original owner in the authenticated pairing transcript. Require agreement before enrollment. An older peer can use its known legacy format only for an explicitly compatible legacy profile. Stop on unknown identifiers or conflicting data.
3. On restore, check saved creation inputs and independently trusted owner evidence, then verify the recovered key against the owner's history, including rotations. Collapse duplicate chain evidence for the same identity. For unversioned backups check supported historical paths without writing. Require a unique verified match, show the original owner for confirmation and stop on zero or multiple matches. A phrase checksum or short fingerprint cannot select an owner. Creation is a separate explicit action.
4. Keep local device seed, consumed leaves, tree salts, signed operation log, counters and signature budgets intact. Restoring words alone cannot reconstruct device state. If current, exclusive signing state cannot be established, block signing and use explicit device replacement with fresh trees. Never resume from a stale log or initialize one over an existing identity.

The [Rust tests](../core/tests/erc8499_versions.rs) exercise both derivations. [Browser tests](../app/test/derivation.test.ts) cover restore selection, vault upgrades, enrollment and WOTS retries. The [Chromium test](../app/e2e/extension-recovery.spec.ts) restores a wallet into a fresh profile and makes a second payment. Review any future cross-device backup format, authenticated version negotiation and deployment changes separately. Coordinate Android persistence with [#107](https://github.com/winterlock-eth/winterlock/issues/107) and verifier changes with [#46](https://github.com/winterlock-eth/winterlock/issues/46).

## Repeat the comparison

Use the [signer environment](../signer/README.md) for the Python comparison. It checks published seed examples and recomputes all six device tree seeds using the core’s AdminOwner contexts.

```sh
(cd signer && .venv/bin/python -m unittest tests.test_erc8499_versions)
cargo test --locked --release -p winterlock-core --test erc8499_versions
(cd core && WASM_BINDGEN_TEST_ONLY_NODE=1 cargo test --locked --release --target wasm32-unknown-unknown --test erc8499_versions)
cargo test --locked --release -p winterlock-admin -p winterlock-board -p winterlock-admin-tool
(cd app && npm run wasm && npm test -- test/derivation.test.ts test/browser-admin.test.ts)
```

These run core on native Rust and WASM under Node, plus the Android Rust and board logic on the host. The Android and board tests compare both admin paths against the same vectors. The [fixtures](../core/tests/vectors/erc8499_versions.json) record the SHA-256 of each original Markdown file, the four published test cases in document order, SLH-DSA vectors and separate Winterlock predictions. When the proposal changes, retain the original fixtures, check the exact new document bytes and reference outputs, and repeat the comparison before [release review](production.md).
