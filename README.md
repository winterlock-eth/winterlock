<h1><img src="docs/brand/plate.svg" alt="winterlock.eth" width="340"></h1>

**Winterlock lets you change your keys while keeping your place in every Safe.** Each Safe lists a signer contract as your owner address. You decide which devices can sign for it. A new device generates fresh keys, and the Safe keeps its address, balances and approval threshold.

Start with [how a signer works across Safes](docs/overview.md), [offline approvals with Android](docs/companion.md) or [what Lean checks](docs/claims.md). See the [mainnet release checklist](docs/production.md) for network availability and audit status. [Report a vulnerability privately](SECURITY.md).

## Start here for deployment

Winterlock targets Ethereum, Arbitrum One and Base. Use the [Flat owner v1 deployment guide](contracts/FLAT-DEPLOYMENT.md) and [manifest](contracts/flat-owner.json) to check the code for each chain. Earlier addresses belong to a different signer.

1. [Reproduce the candidate](contracts/FLAT-DEPLOYMENT.md#reproduce-the-candidate) from a clean checkout. Compare compiled bytecode, profile descriptors and the predicted member address.
2. [Rehearse deployment and a signing scheme change](contracts/FLAT-DEPLOYMENT.md#rehearse-deployment-and-migration) in Forge. Start with the offline test. Use pinned local forks for chain-specific evidence.
3. [Check Safe creation and payment approval](app/README.md#flat-owner-on-local-anvil) to exercise the wallet. Use a fresh device tree on each network.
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
| [`app/`](app/README.md) | Browser wallet, extension and integration tests |
| [`android/`](android/README.md) | [Android Signer](android/README.md), offline storage tests and [QR and audio pairing](docs/companion.md) |
| [`hardware/board-signer/`](hardware/board-signer/README.md) | ESP32 platform and flash simulations. No hardware signer is approved. |
| `core/`, `core-wasm/` | The keys' cryptography and rules in `no_std` Rust, for the browser, the board and the phone, and its WebAssembly bindings |
| `request/` | The signer's [requests and replies](docs/signer-protocol.md) in `no_std` Rust, for the phone and the board: parsing, what is refused, and every digest rebuilt from the contents |
| [`exit/`](exit/README.md) | A command-line tool for the case that Winterlock's relayer and extension are not available: recovery words in, a signed Safe transaction out, which any account can send. Unaudited, for the test networks |
| [`formal/`](formal/flat-owner/implementation/README.md) | Flat owner model and bytecode proofs, verifier proofs, device and signing history checks |
| `exposure/` | The exposure check: a TypeScript library on viem and the page at winterlock.eth/check; `exposure/README.md` |
| `signer/` | The Python reference and the tools that write the shared test vectors; `signer/README.md` |
| [`docs/`](docs/README.md) | Design, release evidence, assumptions, measurements and decision history |
| `index.html`, `fonts/`, `design/`, `wallet/`, `security/`, `compare/`, `how-it-works/`, `docs-site/`, `freeze/`, `freeze-or-fork/`, `proof/`, `canary/`, `board/`, `extension/` | The site at winterlock.eth: the home page, its fonts, the design system's copy the pages load, the wallet, security and comparison pages, how it works, the docs overview and glossary (served at `/docs/`), the freeze scenario, freeze or fork, the proofs, the dormant wallet canary (a page that reads the canary's public files), and the board and extension status pages |
| `send/` | The sending page of the site: an ordinary account sends a transaction that a Winterlock wallet signed, through another wallet in the browser, in place of a relayer. It reads the transaction from the link's fragment or from pasted text, shows what it does, checks the target through that wallet and sends only a Safe's signed transaction or a signer contract's management call. For now it sends only on the three test networks, and to a Safe of Safe's releases 1.4.1 or 1.5.0. Before it sends it asks the network whether the transaction would go through and, for a Safe, whether the call inside the Safe would succeed and whether the Safe holds the ETH for what it sends and a fee it signed; afterwards it reads the Safe's own event for how it ended. A classic script with no build (`send.js`); its test data (`fixtures.json`) is made and checked by `app/test/send-page.test.ts`. `build-site.sh` leaves the page out of the site unless it is run with `SEND_PAGE=1`: the page has not been tried with a real wallet, and the extension links to it only in a build that names it (`VITE_SEND_PAGE`). Known limits of its checks: a wallet that leaves the network and returns between the page's reads of the chain id is not noticed; the same link sent twice before the first transaction is in a block passes the checks twice, and the second then fails at the sender's cost; the balance check for a signed ETH fee counts the fee's fixed part only; a fee is never drawn as a warning. Open: the page sets no Content-Security-Policy. A strict one would also enforce that it loads and asks for nothing, but it can keep a wallet extension from putting its provider into the page, which is untested |
| `build-site.sh` | Assembles the site to publish |
| `Cargo.toml` | The Rust workspace: `core/`, `core-wasm/`, `request/`, `exit/`, the board's `logic/` and `wasm/`, and `android/`'s crates, with one `Cargo.lock` and `target/` |

## Build and test

For deployment work, use the [short rehearsal](contracts/FLAT-DEPLOYMENT.md#reproduce-the-candidate).
The commands below cover the wider repository. Use the pinned toolchains in
the [test](.github/workflows/tests.yml) and [proof](.github/workflows/check-proofs.yml) workflows.
Relayer integration requires the separate private relayer repository.

```sh
contracts/setup.sh
(cd contracts && forge build)
(cd signer && python3 -m venv .venv && .venv/bin/pip install -r requirements.txt)
```

Generate the verifier cases before running all tests. The first build downloads the compiler.

```sh
(cd formal/lsf/gen && cargo +1.98.1 run --locked --release -- 8 32 > ../../../contracts/test/fixtures/lsf-cases.txt)
(cd contracts && LSF_CASES_REQUIRED=true forge test --offline)
(cd signer && .venv/bin/python -m unittest)
cargo test --locked --workspace
(cd app && npm ci && npm run wasm && npm test)
(cd exposure && npm ci && npm test && npm run build)
python3 docs/check-claims.py
```

For the independent verifier and owner proofs, first run the setup block above.
It fetches the pinned Safe sources, builds the contracts and installs the Python signer dependencies.
The shared package setting builds the pinned Lean dependencies once.
Before building, the scripts apply the repository's [Blanc patch](formal/patches/README.md) to the Blanc that Lake fetches. The patch adds the `EXTCODECOPY` instruction to Blanc's lifter and checker.

```sh
SHARE_LAKE_PACKAGES=1 ./check-proofs.py proofs bytes spec
python3 formal/flat-owner/check.py
python3 formal/flat-owner/check-storage.py
python3 formal/flat-owner/check-proxy.py --implementation
```

## The site

Use Node 24, npm and Python 3.11 or later. Review and publish the same directory. The wallet page lives in [wallet/index.html](wallet/index.html). Its browser buttons go to the extension page. Store packages, firmware and APKs have their own release processes.

```sh
./build-site.sh
python3 -m http.server --bind 127.0.0.1 --directory site-dist 8000
```

Open <http://127.0.0.1:8000/>. The static pages use bundled assets. The exposure check can query an RPC endpoint and Safe’s Transaction Service for an address. Follow the [product writing guide](docs/README.md#writing-about-winterlock) when editing the site.

## Publishing to winterlock.eth

1. Pin the built folder to IPFS, with a pinning service or a local node (`ipfs add -r --cid-version 1 site-dist`), and note its CID (`bafy…`). Two pinning services keep it up if one drops it.
2. Set the name's content hash to `ipfs://<CID>` with the manager wallet, on [app.ens.domains](https://app.ens.domains) or with the resolver's `setContenthash`. This needs a little mainnet ETH for gas.
3. Check it at <https://winterlock.eth.limo>.

Every change gives a new CID, so each update repeats steps 1 and 2.

## Licenses

Winterlock's own code and documentation: MIT, see [`LICENSE`](LICENSE). The contracts also carry SPDX headers. Vendored code keeps its own licence files (`contracts/src/vendor/`, `contracts/test/vendor/`, `contracts/vendor/`).

Fonts, each licensed under the SIL Open Font License 1.1 (see `fonts/OFL-*.txt`): Atkinson Hyperlegible Next and Atkinson Hyperlegible Mono, © The Atkinson Hyperlegible Next Project Authors; Bricolage Grotesque, © 2022 The Bricolage Grotesque Project Authors; DM Mono, © 2020 The DM Mono Project Authors, and Alpenglow Mask, DM Mono's "#" alone, under DM Mono's licence.

The signer app and its extension carry the licences of what they bundle in the package's `third-party/` folder: the fonts' OFL files, the token logos' `NOTICE`, PhishDestroy's licence, each npm package's in `npm-packages.md`, and in `rust-crates.md` those of the Rust crates compiled into the WebAssembly. `third-party/README.txt` there names each third-party file and its licence, and each WebAssembly file's crates. The build writes them (`app/scripts/third-party.ts`) and fails for a font, a logo, an npm package or a WebAssembly file without one. The crates and their licence texts are committed in `app/third-party/rust-crates.json`, which `app/scripts/rust-crates.ts` writes from `Cargo.lock` with `cargo tree`, offline; `app/scripts/build-wasm.sh` and the tests fail when it isn't the crates compiled in, or a crate has no licence.
