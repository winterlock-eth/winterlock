# Gas measurements

The [December 11 comparison](results.md) used the retired signer. The Winterlock rows
cannot be used to set fees, signing limits or gas allowances for FlatOwner. See the
[local deployment rehearsal](../../contracts/FLAT-DEPLOYMENT.md) for the current candidate.
Release measurements need to include the selected profile, account configuration,
guard, transaction calldata and refund path.

[Original methods and reproduction scripts](https://github.com/winterlock-eth/winterlock/tree/5c3d8d3aa21ece16e911000be6109b2fa0f26a08/docs/gas)
are preserved at the measured revision of the comparison tooling. The original
receipts and inputs are in `raw/`. Run `python3 -I summarize.py raw` to check the table.

## Reference accounts

The scripts here can still compare the other accounts on a local fork. They compile
only the Safe test harness and comparison scripts. Run them in a development
environment with disposable keys and no secrets. They write new measurements under
`$GAS_WORK/raw` and the report to `$GAS_WORK/results.md`. The checked-in December
evidence remains unchanged.

```sh
./run.sh eoa safe_ecdsa
```

Running without arguments selects all six reference accounts, including `safu`,
`ethlabs`, `zknox` and `pq1`.

**Needs:**

- Foundry 1.10.1 in `~/.foundry/bin`: the linux_amd64 release tarball, sha256
  `577ba5548f74748c7e75bd324a98084b8812b1a34001b5c9527c832975ad06bc`, as published with the release;
- git, Node 22.6 or later (24 was used), and Python 3.12 with venv;
- a clone of winterlock-eth/winterlock that has the pinned commit (`WINTERLOCK_REPO`, default: the clone this folder
  is in); `run.sh` only reads it, with `git archive`.

**Network:** reads only.

- An Ethereum mainnet RPC that serves state at old blocks (`GAS_FORK_RPC`; default Tenderly's public gateway). The
  publicnode endpoint refuses blocks more than about 128 behind its head.
- GitHub (clones), solc binaries (forge), the npm registry (safu's SDK dependencies) and PyPI (the pycryptodome
  wheel).

**Settings:** `GAS_WORK` sets where sources and builds go (default `$TMPDIR/winterlock-gas-work`, outside any
repository); `GAS_PORT` sets the fork's port (default 18545).

## How other people's code was handled

- **Clones.** Each repository is cloned into its own new folder under `$GAS_WORK/repos/`, at the commit above, with
  its submodules at the commits its tree pins. This folder's own scripts live here, apart from them.
- **Solidity.** Ethlabs and ZKNox are compiled with forge under their own `foundry.toml`. safu and PQ1 are used as
  deployed on mainnet, after their codehashes are checked against their repositories' records. No project's install or
  build script runs, and no project's tests run.
- **JavaScript.** safu's SDK dependencies only: `npm ci --ignore-scripts -w sdk`.
- **Python.** Run with `python3 -I`. Their signers are loaded by path from their clones. Nothing of theirs is
  installed: pycryptodome is a pinned wheel, and ZKNox's NTT is read in place rather than installed from git.
- **Keys.** No project gets a key or token. The keys are test keys made from labels, and the signers run with forge's
  `--ffi` from this folder's scripts.

## Dollars on the Compare page

The Compare page can show these figures in dollars. A dollar figure is the gas above times a gas price times ETH's
price, and it is gas only: a relayer's fee comes on top when a relayer sends the transaction, and a bundler's margin
for the ERC-4337 accounts.

**The prices are a snapshot**, `compare/price.json`, made by `./price.sh` and committed with the page. Run it by hand
before publishing. It reads Ethereum mainnet at one block through a public RPC (`PRICE_RPC`; default
`https://ethereum-rpc.publicnode.com`, the node the check page uses), with Foundry's `cast`:

- **ETH's price:** `latestRoundData()` of Chainlink's ETH / USD feed, 0x5f4eC3Df9cbd43714FE2740f5E3616155c5b8419
  (8 decimals), at that block. The round ID is kept, so anyone can check it with `getRoundData`.
- **The gas price:** `eth_feeHistory` over the 1,024 blocks up to it (about 3.4 hours): for each block, its base fee
  plus its median priority fee; the snapshot keeps the median of those, with the first and last block.

The page reads only that file: a reader's browser asks no other server for a price.
