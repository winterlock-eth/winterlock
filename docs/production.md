# Production release checklist

**Blocked.** The [release manifest](../contracts/production.json) contains candidate contract addresses and runtime hashes. No production chain has deployment approval or a verified deployment. The existing public releases are for test networks. An RPC URL or a test build flag cannot approve a mainnet.

**The first release is planned to be unaudited.** Say so in the release notes, in the extension and before anyone funds a Safe or adds an owner. Link to the [claims, assumptions and gaps](claims.md). The [flat owner manifest](../contracts/flat-owner.json) is local only. Existing AdminOwner proofs and addresses do not cover the replacement.

| Network | Chain ID | Relayer fee model |
|---|---:|---|
| Ethereum | 1 | Ethereum gas |
| OP Mainnet | 10 | OP Stack including L1 data fees |
| Arbitrum One | 42161 | Arbitrum including L1 data units |

## Before approving any deployment

The [manifest](../contracts/production.json) records two SHA-256 digests as 32-byte hexadecimal strings starting with `0x`. Zero means pending. The gates check that the digests are present. Reviewers must check what the digests identify. Keep the source URLs, immutable revisions, exact documents and proof scope with the release record. Record the SHA-256 of each document's bytes, without reformatting.

1. For `erc8499Sha256`, review the settled [ERC-8499 proposal](https://eips.ethereum.org/EIPS/eip-8499) for hash-based key derivation from BIP-39. Compare [HBKD](../core/src/hbkd.rs), [key derivation](../core/src/derive.rs), labels, encodings and vectors across the browser, phone, board and reference implementation. A final version that derives different keys needs a [versioned recovery plan](erc8499-recovery.md).
2. For `leanSphincsSha256`, record the EF's frozen specification ([upstream work](https://github.com/ethereum/lean-sphincs)), including the parameters, public key and signature encodings, domains and test vectors. The [current signer](../core/src/leansphincs_f.rs) follows the [SPHINCs- candidate](https://github.com/nconsigny/SPHINCs-/tree/61b63f1) with Keccak, one height-26 layer, 20 FORS trees of height 9, WOTS+C target 122, kept height 13 and 4,660-byte signatures. Compare the specification with the signer, contracts and proofs before accepting this candidate. If anything differs, update all affected components, remeasure gas and sizes, and regenerate vectors and proofs.
3. Complete the [cryptographic agility checks](#cryptographic-agility) below. Keep deployment blocked where the candidate lacks evidence. Review the [proof assumptions and exclusions](claims.md) against each target's actual fork and execution rules.
4. Rebuild from a clean checkout. Run the [repository checks](../README.md#build-and-test), including `./check-proofs.py proofs bytes spec`, and the local deployment tests below. Check the predicted addresses against every client and the relayer. Changes to compiler settings, creation code or verifier addresses can change the addresses of owners derived from the same words. Use the Ethereum Keccak-256 of **runtime bytes** for each `runtimeKeccak256`. For the flat owner transition, recreate disposable test accounts with fresh keys.
5. Check native [Circle USDC](https://developers.circle.com/stablecoins/usdc-contract-addresses) and the 8-decimal Chainlink ETH/USD feeds in the [Ethereum](https://reference-data-directory.vercel.app/feeds.json), [OP](https://reference-data-directory.vercel.app/feeds-ethereum-mainnet-optimism-1.json) and [Arbitrum](https://reference-data-directory.vercel.app/feeds-ethereum-mainnet-arbitrum-1.json) directories. Recheck heartbeat, stale-price limits, sequencer downtime handling, [Safe deployments](https://github.com/safe-global/safe-deployments), Safe's service and the actual fee model on each chain. Rehearse on isolated local forks with the relayer, including first setup, signature size limits, queue fallback and L1 data charges. Testnets alone cannot validate the economics.

## Cryptographic agility

Record each theorem, revision, assumptions and runtime hashes for the release candidate. Use the [flat owner verification record](flat-release-evidence.md) to identify the existing bytecode proofs and the assumptions that still require evidence for the selected deployment.

- Verify that only authorized credentials can change keys and profiles. Check scope, group retirement, permanent profile bans, survivor rules and successor consent.
- Demonstrate a switch to an independently implemented verifier, retirement of the old one and rejection of stale approvals. Keep the member address, Safe owner list and threshold unchanged. Exercise each chain independently.
- Verify that one-time trees can authorize only scoped transactions. Document what the signing log assumes about exclusive access and rollback. Replace trees after loss of history.
- Reconcile the compiled proxy, owner, verifier adapters and any required guard with the proof inputs. Record exclusions explicitly. Rehearse the [replacement checklist](../formal/flat-owner/FREEZE.md#replacement-checklist) with the actual clients.

## Rehearse offline

With the Foundry dependencies installed, run from `contracts/`.

```sh
forge test --offline --match-path test/Production.t.sol
```

The tests install the [deterministic deployment proxy](https://github.com/Arachnid/deterministic-deployment-proxy) in local EVM state. They check chain identity, blocked deployment, partial deployment, wrong bytecode and the three compiled contracts against their proof inputs.

### Recover a network that missed an admin operation

In `app/`, with its dependencies, Wasm, Chromium, Anvil and a reviewed relayer build installed, run the browser regression for [#17](https://github.com/winterlock-eth/winterlock/issues/17).

```sh
E2E_FORK_URL=state RELAYER_BUILD=/path/to/dist/relayer.js \
  npx playwright test e2e/admin-catchup.spec.ts --project=local --workers=1
```

The test loads two independent copies of the saved Sepolia state under chain IDs 11155111 and 421614. It drops one delivery, checks that signing is refused without spending a signature, replays the missing operations in order and verifies a message and a payment. The second ID provides a separate signing domain. This exercise cannot validate rollup fees or finality.

An operation takes effect on each chain separately. On a network where the signer already has the Safe’s key tree, open **Review pending admin operations**, choose **Send them now** for that network, and verify the applied counter and slots. A first setup includes the missing operations with the new tree. Keep the original signed operations if a number is missing. Never sign a replacement under the same number. Until the removal lands on a chain, that chain may still accept the old key.

## Rehearse on an isolated fork

For the local flat candidate, follow the [flat deployment and migration rehearsal](../contracts/FLAT-DEPLOYMENT.md#rehearse-deployment-and-migration) on each isolated fork. The procedure below exercises the legacy AdminOwner release.

From `contracts/`, select the intended chain ID from the table and a matching RPC. Record the block number with each run. The RPC supplies chain state. Forge runs the deployment calls, a second attempt and a sample signer creation entirely in its local test state. The test verifies the three runtimes, the proxy and both initial storage words. It uses no signer or release approval.

```sh
BLOCK=$(cast block-number --rpc-url "$RPC")
PRODUCTION_FORK_CHAIN="${CHAIN_ID:?set the target chain ID}" forge test \
  --match-contract ProductionRehearsalTest --fork-url "$RPC" --fork-block-number "$BLOCK"
```

This checks the deployment sequence against the chain's existing CREATE2 proxy. Check L2 data fees and sequencer status against the real read endpoints separately. Forge's local gas measurements do not capture those chain-specific costs.

## Deploy and verify one chain at a time

1. Set `CHAIN_ID` to the intended numeric ID and `CHAIN_NAME` to its exact name from the table. Use a node for that chain and an independent verifier node. From `contracts/`, run this read-only preflight. It compares the proxy, CREATE2 addresses, compiler output, proof bytes and any existing runtime. A missing Winterlock contract is allowed at this stage.

   ```sh
   forge script script/Production.s.sol:Production --sig 'preflight(uint256)' "$CHAIN_ID" --rpc-url "$RPC"
   ```

2. After the above review, commit the document digests and set only the intended chain's `deploy` to true. Leave `verified` false. Review the resulting release commit and simulate the [deployment script](../contracts/script/Production.s.sol) from that commit.

   ```sh
   forge script script/Production.s.sol:Production --sig 'run(uint256)' "$CHAIN_ID" --rpc-url "$RPC"
   ```

3. Review the simulation, expected sender, fee estimates and target chain. A separately authorized deployment uses the reviewed command with a signer and Forge's explicit broadcast option. It deploys the two verifiers and AdminOwner, skipping existing matches. It does not initialize users' wallets. After interruption, check receipts and repeat preflight before continuing.
4. Once finalized, independently verify all three contracts. A missing or mismatched runtime now fails. Record chain ID, block, receipts, addresses, hashes, compiler version and source revisions. Confirm the extension's live-code checks against the same chain, including Safe and its dependencies.

   ```sh
   forge script script/Production.s.sol:Production --sig 'verify(uint256)' "$CHAIN_ID" --rpc-url "$INDEPENDENT_RPC"
   (cd ../app && LIVE_CODE=1 LIVE_MAINNET_CODE=1 npm test -- test/live-code.test.ts -t "$CHAIN_NAME")
   ```

5. Only after independent verification, commit `verified: true` alongside `deploy: true` for that chain. Pin the relayer's `winterlock` submodule to that commit, rebuild it, and use a separate production instance with its own database, sender and fee account. Follow the relayer's README for endpoint checks and setup budgets. Check its advertised chain IDs and charges before distributing client builds.
6. Build the extension from the verified release with `MAINNETS_ON` listing only reviewed chain IDs and an HTTPS `RELAYER_URL` pointing to the production instance. Leave `CHAINS_ON` and `VIRTUAL_BOARD` unset. Use a fresh profile and check recovery, hardware compatibility, transfers, dapp requests, network switching and refusal of unapproved chains. Review the [packaging instructions](../app/extension/README.md) and update release descriptions, warnings, privacy disclosures and support procedures before publishing.

If verification fails, stop release for that chain. Remove it from new builds, stop serving it, preserve pending transactions and recovery records, and investigate against the recorded block and code. Changing the manifest does not undo a deployment, revoke signatures or change already distributed builds.
