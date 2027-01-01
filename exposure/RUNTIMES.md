# How the checker identifies Safe code

The [deployment table](src/lib/deployments.ts) comes from [safe-global/safe-deployments at 908626e](https://github.com/safe-global/safe-deployments/tree/908626e65ba37ef518a37a9dcd73c8f3dc3624da/src/assets). Each entry records its asset path, deployment variant, chains, checksummed address, release, role and Keccak-256 hash of the full deployed code. The upstream [license](src/lib/SAFE-LICENSE) ships with the browser build.

## What a match means

- A Safe proxy has its own address. The checker hashes the code at the address under review and matches it against [proxy runtimes](src/lib/known.ts) from known factory versions. The reference factory supplies the expected bytes. A match does not establish who deployed this account.
- The proxy's current implementation can change. Read slot zero and match the singleton by chain, role, address and full code hash. Use the singleton release for version-specific checks, even when it differs from the proxy release. A missing match on either side withholds the owner verdict.
- Check the fallback handler independently. Only a matching deployment gets a name and version. A handler mismatch leaves the owner count available. See [action results](ACTIONS.md) for supported ERC-1271 handlers and Safe4337Module runtime checks. Custom policies remain unassessed.
- All code and storage reads for a scan use the same block number. The block hash is not recorded or checked. The evidence depends on the selected RPC provider.

The browser retains its legacy owner check for recognized versions. The authorization inventory supports Safe 1.3.0, 1.4.1 and 1.5.0. Other versions keep their observations with a null owner threshold and unknown guard support.

| Evidence status | Interpretation |
|---|---|
| `matched` | Runtime matches the reference for this role on the selected network. |
| `unlisted` | No applicable reference for this address or proxy hash. |
| `mismatch` | A deployment is listed but the observed code hash differs. |
| `no-code` | The provider returned empty code at a nonzero address. |
| `unread` | The code request failed or returned invalid bytes. |

A zero handler slot gives a null entry. An unreadable storage slot fails the scan. The library returns the observations as `report.runtimes`, and again as `authorizationInventory(report).runtimes`, with the registry revision, source references and hashes. A failed code read is recorded as `unread`, without the provider's error text.

## Reproduce the checks

From the checker directory, with a local clone of the deployment registry containing the pinned revision, run

```sh
python3 scripts/safe-pins.py /path/to/safe-deployments | diff -u src/lib/deployments.ts -
npm ci
npm test
npm run test:runtimes
```

The last command uses read-only public RPCs for Ethereum and Gnosis. It verifies all ten pilot deployments per network and derives both proxy runtimes by calling each verified factory's `proxyCreationCode()`, appending the ABI-encoded singleton address and running a creation `eth_call`. No transaction is submitted. See the [live test](test/runtime.live.test.ts).

The default test uses a newly finalized block. For the recorded blocks below, use `EXPOSURE_REPLAY=1 npm run test:runtimes` with archive-capable endpoints supplied via `EXPOSURE_RPC_1` and `EXPOSURE_RPC_100`. Use endpoints suitable for test output. RPC libraries can print URLs on failure.

| Chain | Recorded block | Hash |
|---|---:|---|
| Ethereum | [26665163](https://etherscan.io/block/26665163) | `0xccde33f8e0b775d518c9aa6b00ac588fad51fbe010905aad31a548c14f9603b7` |
| Gnosis | [49871379](https://gnosisscan.io/block/49871379) | `0x54547ceed49957c17b54b76db54815106b3eca32f97ba3875b36c9f5078c8bc1` |

Both networks matched the [1.4.1 deployments](https://github.com/safe-global/safe-deployments/tree/908626e65ba37ef518a37a9dcd73c8f3dc3624da/src/assets/v1.4.1) and [1.5.0 deployments](https://github.com/safe-global/safe-deployments/tree/908626e65ba37ef518a37a9dcd73c8f3dc3624da/src/assets/v1.5.0) at those blocks. Each release includes Safe, SafeL2, SafeProxyFactory and CompatibilityFallbackHandler. The 1.5.0 set also includes ExtensibleFallbackHandler and TokenCallbackHandler.

The [offline fixtures](test/vectors/safe-runtime.json) include unmodified Ethereum runtime bytes from that block for the 1.0.0 singleton, 1.4.1 L2 singleton and compatibility handler, and 1.5.0 singleton, compatibility handler and factory-derived proxy. See the Safe contract sources for [1.0.0](https://github.com/safe-fndn/safe-smart-account/tree/v1.0.0), [1.4.1](https://github.com/safe-fndn/safe-smart-account/tree/v1.4.1) and [1.5.0](https://github.com/safe-fndn/safe-smart-account/tree/v1.5.0). The fixtures are test data and are excluded from the checker page bundle.

The 1.3.0 proxy, Safe and SafeL2 singletons and compatibility handler use `deployedBytecode` from [@gnosis.pm/safe-contracts 1.3.0](https://www.npmjs.com/package/@gnosis.pm/safe-contracts/v/1.3.0). The default callback handler comes from [1.1.1](https://www.npmjs.com/package/@gnosis.pm/safe-contracts/v/1.1.1). The [runtime tests](test/runtime.test.ts) exercise both pilot networks offline, including 1.3.0 pagination, code substitutions and transaction guard support. The [action tests](test/actions.test.ts) check callback-only and unverified handlers.

## Legacy Gnosis finding

At block 49871379, both Gnosis Chain RPC and PublicNode returned the following hashes, different from the registry's [1.1.1 entries](https://github.com/safe-global/safe-deployments/tree/908626e65ba37ef518a37a9dcd73c8f3dc3624da/src/assets/v1.1.1).

| Contract | Observed Gnosis runtime hash |
|---|---|
| GnosisSafe | `0xad85b77e6f0b7891ed4f9586010c99049924d7cdd21081990670c4becb4eb16d` |
| DefaultCallbackHandler | `0x259714151ae23d87ee7b51aadadfe8934e298b1123339bd22cf41139608c6d36` |
| ProxyFactory | `0xa55c4a22a6cba50eac1e8938900535c6d1899d040c5e9ceef03f7bdee130ab53` |

The singleton and handler bytes agree with Ethereum outside the Solidity metadata trailer. The factory differs in three metadata records, including embedded code. This observation alone does not establish compromise or authorize a new pin. The checker compares full runtime bytes and leaves these differences visible.
