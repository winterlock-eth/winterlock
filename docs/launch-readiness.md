# Extension launch review · 12 December 2026

**Proceed with a testnet candidate. Hold mainnet distribution.** This review compares [main at 6197409](https://github.com/winterlock-eth/winterlock/commit/6197409) with [redesign PR #102](https://github.com/winterlock-eth/winterlock/pull/102) at [39e60dc](https://github.com/winterlock-eth/winterlock/commit/39e60dc66beb41ec7a944171275f6030d03c7117). It records release recommendations and existing evidence. The integrated package needs its own results. In particular, the redesign and main baseline conflict in seven files, including setup, signing and storage.

## Before distributing the redesigned candidate

1. **Test both installed packages.** On clean Chromium and Firefox profiles, create a wallet, move funds in and join an existing Safe. Check the three-word backup challenge, restore an existing wallet and verify the address. Lock during a pending send, close the panel, restart and retry. Confirm one receipt. Review a site request, reject it and check that switching Safes preserves the intended account. Test any advertised [WalletConnect](../app/e2e/extension-walletconnect.spec.ts) integration separately against the live relay. Record package hashes, app and relayer revisions, flags, and results.
2. **Run the trusted regression suite on the same commit.** Compare expected and executed web and installed cases. Account for skips and retries separately. The [browser CI on the baseline](https://github.com/winterlock-eth/winterlock/blob/6197409/app/e2e/ci.ts) excludes installed and live cases. For [#95](https://github.com/winterlock-eth/winterlock/issues/95), repeat the outstanding Anvil startup, unlock and checked-queue cases ten times at two workers in isolation. Record first failures before retrying.
3. **Separate device claims.** Test hot/hot with browser keys and hot/cold with a real offline admin device, including refusal and reconnection. Keep cold/cold in the experimental testnet build. [Companion tests](../app/e2e/companion.spec.ts) cover combined and separate pairing with a Rust stand-in. Verify QR review, restart, cancellation and lost-phone replacement on a physical handset before advertising device support. The [admin words](companion.md#lost-phone) restore the admin identity only. Coordinate APK versions and upgrade results with the Android team handling #103–108.

## Before enabling production

- **Lock the derivation and signature specifications.** [ERC-8499](https://eips.ethereum.org/EIPS/eip-8499) is a draft and [upstream leanSPHINCS](https://github.com/ethereum/lean-sphincs) is under audit. Compare frozen vectors with every signer, verifier and recovery path. Rebuild proofs and verify addresses if bytes change. The [candidate manifest](https://github.com/winterlock-eth/winterlock/blob/14d860146fea4ce7801a825ca98b74fbdabfb8bc/contracts/production.json) has neither specification digest approved and zero of three networks verified.
- **Verify each chain independently.** For Ethereum, OP Mainnet and Arbitrum One, record fork coverage, deployed bytecode, relayer fee estimates versus receipts and recovery after interruption. For [#17](https://github.com/winterlock-eth/winterlock/issues/17), [chainProblem](../app/src/lib/admin-flows.ts) refuses signing on a lagging chain. Before offering multiple networks, demonstrate ordered catch-up on two forks and successful signing afterwards.
- **Confirm independent audit scope and disposition of findings.** [Claims](claims.md) describe an unaudited build. Confirm an engagement before publishing “Under way” on [the comparison page](https://github.com/winterlock-eth/winterlock/blob/f12daa0f6dfeae625a25e67120055f16b8899fb9/compare/index.html#L181). Match installation, privacy and network claims to the shipped ZIP.

## Open issues and release decisions

| Issue | Evidence and remaining decision |
| --- | --- |
| [#67](https://github.com/winterlock-eth/winterlock/issues/67) · repeated device key | [Slot warnings](../app/src/screens/slots.tsx) and [removal tests](../app/e2e/admin-ops.spec.ts) cover visibility and separate removals. Signer-side prevention remains open. Before production, verify removal from every affected slot and document the residual risk or implement prevention. |
| [#51](https://github.com/winterlock-eth/winterlock/issues/51) · copied profile | Keep [relayer-first recording](../app/src/lib/queues.ts) and [stale-copy refusal](../app/test/stale.test.ts). This issue blocks [relayer-independent signing](https://github.com/winterlock-eth/winterlock/issues/11). Test interruption and retry on the existing route. |
| [#42](https://github.com/winterlock-eth/winterlock/issues/42) · device key and [#16](https://github.com/winterlock-eth/winterlock/issues/16) · one-time tree | [Tests](../app/test/stateless-budget.test.ts) cover the 20,000-record cap shared by enrolments and messages. A [transaction tree](../app/src/lib/admin-flows.ts) covers a separate range of Safe nonces. Demonstrate replacement and continued access at each limit before production. Track advance warnings and guided renewal separately. |
| [#55](https://github.com/winterlock-eth/winterlock/issues/55) · Safe interoperability | The [client](../app/src/lib/service.ts) uses Transaction Service endpoints. [Safe’s migration guide](https://docs.safe.global/core-api/safe-queue-service-migration) limits each Queue Service signature entry to 2,048 bytes. A [leanSphincs-f message signature](../core/src/leansphincs_f.rs) alone is 4,660 bytes. Before promising shared queues, verify proposal and confirmation in Safe’s app and document unsupported message flows. Direct wallet signing and posting to Safe’s queue are separate checks. |
| [#49](https://github.com/winterlock-eth/winterlock/issues/49) and [#48](https://github.com/winterlock-eth/winterlock/issues/48) · proofs | [Proxy creation and forwarding](../formal/owner-evm/README.md#the-signer-proxy-and-its-creation-code) passed [CI](https://github.com/winterlock-eth/winterlock/actions/runs/49004796630). The 8/8 count covers the signing core. [Claims 1, 5 and 7](claims.md) still rely on reachable states for key history and verifier replies for successful execution. Keep multi-call reachability and joined liveness open. The owner and proxy proofs cover Prague through BPO2. Amsterdam remains outside scope. |

## Reproduce the baseline

At `6197409`, 121 tests passed across seven files. These are local unit checks. Physical devices, production endpoints and package behaviour require the separate checks above.

```sh
cd app
npm ci --no-audit --no-fund
npm run wasm
npm test -- --maxWorkers=2 test/admin-ops.test.ts test/admin-flows.test.ts \
  test/queues.test.ts test/keylog.test.ts test/stale.test.ts \
  test/stateless-budget.test.ts test/companion-messages.test.ts
```
