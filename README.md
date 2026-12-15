<h1><img src="docs/brand/plate.svg" alt="winterlock.eth" width="340"></h1>

**Winterlock lets you change your keys while keeping your place in every Safe.** Each Safe lists a signer contract as your owner address. You decide which devices can sign for it. A new device generates fresh keys, and the Safe keeps its address, balances and approval threshold.

**Unaudited research prototype.** Use disposable accounts and test keys. The new contracts run locally. No public chain, including Sepolia, is approved for the new deployment. [Report a vulnerability privately](SECURITY.md).

## Start here for deployment

Use [Flat owner v1 local deployment](contracts/FLAT-DEPLOYMENT.md) and its [candidate manifest](contracts/flat-owner.json). The published wallet and previous testnet addresses belong to an earlier release. Start fresh for this rehearsal.

1. [Reproduce the candidate](contracts/FLAT-DEPLOYMENT.md#reproduce-the-candidate) from a clean checkout. Compare compiled bytecode, profile descriptors and the predicted member address.
2. [Rehearse deployment and a signing scheme change](contracts/FLAT-DEPLOYMENT.md#rehearse-deployment-and-migration) in Forge. Start with the offline test. Use pinned local forks for chain-specific evidence.
3. [Create a test Safe on Anvil](app/README.md#flat-owner-on-local-anvil) to exercise the wallet. Use a fresh device tree on each network.
4. Review the [production checklist](docs/production.md), [verification record](docs/flat-release-evidence.md) and [open work in #168](https://github.com/winterlock-eth/winterlock/issues/168) before planning any public deployment.

## How it works

The Safe lists a [FlatMember](contracts/src/flat/FlatMember.sol) proxy as one owner. The proxy keeps the member’s state and delegates execution to [FlatSafeOwner](contracts/src/flat/FlatSafeOwner.sol). The Safe sets the approval threshold.

- A member has a [table of credentials](formal/flat-owner/FREEZE.md). Rights and account scope determine what each key can do. A manager can admit verifier profiles, replace devices and retire compromised groups.
- A reusable key can approve messages if granted that right. A one-time WOTS tree can approve transactions for a single account and nonce range. Its signer needs [exclusive use and a continuous signing log](formal/flat-owner/SIGNING.md). Never restore a one-time tree from backup.
- To [change signing schemes](docs/overview.md#cryptographic-agility), admit the new profile, rotate the manager and retire the old profile on each chain. The member address stays the same.

## Files

| Path | What it is |
|---|---|
| [`contracts/`](contracts/FLAT-DEPLOYMENT.md) | FlatMember, FlatSafeOwner, verifier profiles, optional transaction guard and Foundry fixtures |
| `app/` | The browser extension (Chromium, Manifest V3) on the core in WebAssembly; `app/README.md`, `app/extension/README.md` |
| `android/` | [Winterlock Signer](android/README.md) for an offline Android phone and a [Winterlock Wallet placeholder](android/wallet/README.md) |
| `hardware/board-signer/` | The board: ESP32 firmware, its logic as a library, and a virtual board in WebAssembly; its README |
| `core/`, `core-wasm/` | The keys' cryptography and rules in `no_std` Rust, for the browser, the board and the phone, and its WebAssembly bindings |
| [`formal/`](formal/flat-owner/implementation/README.md) | Flat owner model and bytecode proofs, verifier proofs, device and signing history checks |
| `exposure/` | The exposure check: a TypeScript library on viem and the page at winterlock.eth/check; `exposure/README.md` |
| `signer/` | The Python reference and the tools that write the shared test vectors; `signer/README.md` |
| [`docs/`](docs/README.md) | Design, release evidence, assumptions, measurements and decision history |
| `index.html`, `fonts/`, `design/`, `wallet/`, `security/`, `compare/`, `how-it-works/`, `docs-site/`, `freeze/`, `freeze-or-fork/`, `proof/`, `board/`, `extension/` | The site at winterlock.eth: the home page, its fonts, the design system's copy the pages load, the wallet, security and comparison pages, how it works, the docs overview and glossary (served at `/docs/`), the freeze scenario, freeze or fork, the proofs, the board's flash page and the extension's page |
| `build-site.sh` | Assembles the site to publish |
| `Cargo.toml` | The Rust workspace: `core/`, `core-wasm/`, the board's `logic/` and `wasm/`, and `android/`'s crates, with one `Cargo.lock` and `target/` |

## Build and test

```sh
(cd contracts && ./setup.sh && forge test)        # setup once: submodules, and Safe v1.4.1 and v1.5.0 built with their release settings
cargo test -p winterlock-core                     # the core; core/check.sh builds it for all three targets
(cd app && npm ci && npm run wasm && npm test)    # the extension; npm run extension:zip packs it
(cd exposure && npm install && npm test && npm run build)
(cd hardware/board-signer/logic && cargo test)    # the board's flows; firmware/build-release.sh builds the release images
(cd android && ./gradlew assembleDebug testDebugUnitTest)
python3 formal/flat-owner/check.py
./check-proofs.py proofs bytes spec
python3 formal/flat-owner/check-storage.py
python3 formal/flat-owner/check-proxy.py --implementation
python3 docs/check-claims.py
(cd signer && python3 -m venv .venv && .venv/bin/pip install -r requirements.txt && .venv/bin/python -m unittest discover -s tests -t .)
```

Use the pinned toolchains in the [test](.github/workflows/tests.yml) and [proof](.github/workflows/check-proofs.yml) workflows. Relayer integration requires the separate private relayer repository.

## The site

`build-site.sh` assembles the site in an empty folder, so nothing else in the repository is published: the home page with its fonts, `design/`, `wallet/`, `security/`, `compare/`, `how-it-works/`, `docs-site/` (as `docs/`), `freeze/`, `freeze-or-fork/`, `proof/`, `board/` with the firmware images that `board/release.json` names (from `BOARD_IMAGES`, or else from the GitHub release, checked against their SHA-256), `extension/`, and the exposure check, built, in `check/`. The extension's zip stays on its GitHub release, because eth.limo serves no `.zip` files; the build checks it there.

```sh
./build-site.sh && (cd site-dist && python3 -m http.server 8000)   # then open http://localhost:8000
```

The pages make no requests to other servers, so the site works from any IPFS gateway, or from `ipfs://` in Brave. The check reads a wallet or Safe from an RPC endpoint and Safe's Transaction Service, and from nowhere else.

**Publishing to winterlock.eth:**
1. Pin the built folder to IPFS, with a pinning service or a local node (`ipfs add -r --cid-version 1 site-dist`), and note its CID (`bafy…`). Two pinning services keep it up if one drops it.
2. Set the name's content hash to `ipfs://<CID>` with the manager wallet, on [app.ens.domains](https://app.ens.domains) or with the resolver's `setContenthash`. This needs a little mainnet ETH for gas.
3. Check it at <https://winterlock.eth.limo>.

Every change gives a new CID, so each update repeats steps 1 and 2.

## Licenses

Winterlock's own code and documentation: MIT, see [`LICENSE`](LICENSE). The contracts also carry SPDX headers. Vendored code keeps its own licence files (`contracts/src/vendor/`, `contracts/test/vendor/`).

Fonts, each licensed under the SIL Open Font License 1.1 (see `fonts/OFL-*.txt`): Atkinson Hyperlegible Next and Atkinson Hyperlegible Mono, © The Atkinson Hyperlegible Next Project Authors; Bricolage Grotesque, © 2022 The Bricolage Grotesque Project Authors; DM Mono, © 2020 The DM Mono Project Authors, and Alpenglow Mask, DM Mono's "#" alone, under DM Mono's licence.

The signer app and its extension carry the licences of what they bundle in the package's `third-party/` folder: the fonts' OFL files, the token logos' `NOTICE`, PhishDestroy's licence, each npm package's in `npm-packages.md`, and in `rust-crates.md` those of the Rust crates compiled into the WebAssembly. `third-party/README.txt` there names each third-party file and its licence, and each WebAssembly file's crates. The build writes them (`app/scripts/third-party.ts`) and fails for a font, a logo, an npm package or a WebAssembly file without one. The crates and their licence texts are committed in `app/third-party/rust-crates.json`, which `app/scripts/rust-crates.ts` writes from `Cargo.lock` with `cargo tree`, offline; `app/scripts/build-wasm.sh` and the tests fail when it isn't the crates compiled in, or a crate has no licence.
