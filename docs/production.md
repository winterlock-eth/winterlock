# Production release checklist

**Mainnet deployment is pending.** The [manifest](../contracts/flat-owner.json) does not authorize deployment or verification on any public chain. The candidate is deployed on Sepolia, Arbitrum Sepolia and Base Sepolia for staging, by the owner's decision of 2026-12-15 ([record](../contracts/flat-testnets.json)). Mainnet stays blocked. Use the [deployment guide](../contracts/FLAT-DEPLOYMENT.md) to reproduce the artifacts and collect evidence for each target below.

**Independent security review.** Winterlock has not had an independent audit. Disclose that in the release notes, in the extension and before anyone funds a Safe or adds an owner. Link to the [verification record](flat-release-evidence.md) and its explicit assumptions. Track the release decision in [#168](https://github.com/winterlock-eth/winterlock/issues/168).

Collect fork evidence and verify the fee calculation separately for each network.

| Network | Chain ID | Relayer fee model |
|---|---:|---|
| Ethereum | 1 | Ethereum gas |
| Arbitrum One | 42161 | Arbitrum including L1 data units |
| Base | 8453 | OP Stack including L1 data fees |

## Before approving any deployment

Record the SHA-256 digests of both reviewed specifications as 32-byte hexadecimal strings starting with `0x`. Keep source URLs, immutable revisions, exact documents and proof scopes with the release record. Hash the original bytes without reformatting. Missing or zero values mean pending. The local manifest has no approval mechanism for these documents. Reconcile the chosen inputs and enforce their presence before enabling release tooling ([#212](https://github.com/winterlock-eth/winterlock/issues/212), [#213](https://github.com/winterlock-eth/winterlock/issues/213)).

1. For `erc8499Sha256`, review the settled [ERC-8499 proposal](https://eips.ethereum.org/EIPS/eip-8499) for hash-based key derivation from BIP-39. Compare [HBKD](../core/src/hbkd.rs), [key derivation](../core/src/derive.rs), labels, encodings and vectors across the browser, phone, board and reference implementation. A final version that derives different keys needs a [versioned recovery plan](erc8499-recovery.md).
2. For `leanSphincsSha256`, record the EF's frozen specification ([upstream work](https://github.com/ethereum/lean-sphincs)), including the parameters, public key and signature encodings, domains and test vectors. The [current signer](../core/src/leansphincs_f.rs) follows the [SPHINCs- candidate](https://github.com/nconsigny/SPHINCs-/tree/61b63f1) with Keccak, one height-26 layer, 20 FORS trees of height 9, WOTS+C target 122, kept height 13 and 4,660-byte signatures. Compare the specification with the signer, contracts and proofs before accepting this candidate. If anything differs, update all affected components, remeasure gas and sizes, and regenerate vectors and proofs.
3. Complete the [cryptographic agility checks](#cryptographic-agility) below. Keep deployment blocked where the candidate lacks evidence. Review the [proof assumptions and exclusions](flat-release-evidence.md) against each target's actual fork and execution rules.
4. Rebuild from a clean checkout. Run the [repository checks](../README.md#build-and-test), including `SHARE_LAKE_PACKAGES=1 ./check-proofs.py proofs bytes spec`, and the local deployment tests below. Check the predicted addresses against every client and the relayer. Changes to compiler settings, creation code or verifier addresses can change the addresses of owners derived from the same words. Use the Ethereum Keccak-256 of **runtime bytes** for each `runtimeKeccak256`. For the flat owner transition, recreate disposable test accounts with fresh keys.
5. Check native [Circle USDC](https://developers.circle.com/stablecoins/usdc-contract-addresses) and the 8-decimal Chainlink ETH/USD feeds in the [Ethereum](https://reference-data-directory.vercel.app/feeds.json), [Arbitrum](https://reference-data-directory.vercel.app/feeds-ethereum-mainnet-arbitrum-1.json) and [Base](https://reference-data-directory.vercel.app/feeds-ethereum-mainnet-base-1.json) directories. The Base directory lists ETH/USD only as SVR feeds, two of them with 8 decimals, so record which proxy the relayer reads. Recheck heartbeat, stale-price limits, sequencer downtime handling, [Safe deployments](https://github.com/safe-global/safe-deployments), Safe's service and the actual fee model on each chain. Rehearse on isolated local forks with the relayer, including first setup, signature size limits, queue fallback and L1 data charges. Testnets alone cannot validate the economics.

## Cryptographic agility

**The owner changed on 29 December 2026 (decision D18) and its proofs are not adapted yet.** The proof checks build the proved sources in `formal/flat-owner/proved`, not the owner in `contracts/src/flat`. No mainnet deployment before the proofs cover the deployed runtime.

Record each theorem, revision, assumptions and runtime hashes for the release candidate. Use the [flat owner verification record](flat-release-evidence.md) to identify the existing bytecode proofs and the assumptions that still require evidence for the selected deployment.

- Verify that only authorized credentials can change keys and profiles. Check scope, group retirement, permanent profile bans, survivor rules and successor consent.
- Demonstrate a switch to an independently implemented verifier, retirement of the old one and rejection of stale approvals. Keep the member address, Safe owner list and threshold unchanged. Exercise each chain independently.
- Verify that one-time trees can authorize only scoped transactions. Document what the signing log assumes about exclusive access and rollback. Replace trees after loss of history.
- Reconcile the compiled proxy, owner, verifier adapters and any required guard with the proof inputs. Record exclusions explicitly. Rehearse the [replacement checklist](../formal/flat-owner/FREEZE.md#replacement-checklist) with the actual clients.

## Rehearse offline

[Reproduce the candidate](../contracts/FLAT-DEPLOYMENT.md#reproduce-the-candidate) first. Run the [offline matrix](../contracts/FLAT-DEPLOYMENT.md#rehearse-deployment-and-migration) with both fork variables unset. Check all seven shared runtimes, the predicted member, both Safe versions, preflight on partial deployments, repeat deployment, verifier replacement, stale signature refusal and a payment with a fresh credential. Save the commit, tool versions, manifest digest and test output.

### Recover a network that missed a change

Exercise a missed delivery on two independent chains. Compare the live member, active profiles, credentials, group state and pending approvals on each. Until retirement lands on a chain it may still accept the old key.

1. Pause signing on the lagging chain. Identify exactly which change is missing and which credential still has authority there.
2. Authorize the required change against that chain’s current state and signing domain. A signature made for another chain cannot bring it up to date. If control is lost, follow the account’s configured recovery procedure.
3. Check inclusion and finality, verify the expected authority, and confirm that stale approvals fail before resuming. After loss or rollback of signing history, [retire the affected group](../formal/flat-owner/SIGNING.md) on every chain and issue fresh keys and trees.

## Rehearse on an isolated fork

Run [preflight](../contracts/FLAT-DEPLOYMENT.md#check-the-candidate-on-an-isolated-fork) and the [pinned fork rehearsal](../contracts/FLAT-DEPLOYMENT.md#rehearse-deployment-and-migration) for each target chain. Record the independently checked block hash, Safe dependencies, contract addresses and runtime hashes. Collect separate evidence for client and relayer flows, cross-chain interruption, fees and finality in [#214](https://github.com/winterlock-eth/winterlock/issues/214).

## Deploy and verify one chain at a time

**Future release procedure.** No mainnet deployment command is available for this candidate. The deployment script accepts only disposable Anvil chain IDs and the [staging testnets](../contracts/FLAT-DEPLOYMENT.md#deploy-on-the-testnets). Keep all flags disabled during rehearsal.

1. After the preceding checks, obtain separate approval for one chain and the exact reviewed manifest. Check the target chain, deterministic deployer, sender, fee estimates and simulation. Verify every existing runtime. Stop on any mismatch.
2. Use the reviewed deployment tool for that release. Retain all transaction receipts. After interruption, check receipts and repeat preflight before continuing.
3. Once finalized, independently verify all selected runtimes and Safe dependencies through a second node. Record chain ID, block, addresses, hashes, compiler settings and source revisions. Confirm the extension and relayer check the same code and reject missing or mismatched contracts.
4. Only after independent verification, commit `verified: true` alongside `deploy: true` for that chain. Pin the relayer's `winterlock` submodule to that commit, rebuild it, and use a separate production instance with its own database, sender and fee account. Follow the relayer's README for endpoint checks and setup budgets. Check its advertised chain IDs and charges before distributing client builds.
5. Qualify the extension separately. The [current package](../app/extension/README.md) disables signing and public networks. Environment variables cannot turn it into a release. For a future reviewed build, allow only independently verified chain IDs and the approved HTTPS relayer. With a fresh profile, check manager recovery, fresh device enrollment, transfers, dapp requests, network switching and refusal of unapproved chains. Only advertise hardware paths that have passed device qualification. Verify the unaudited warning, release descriptions, privacy disclosures and support procedures before publishing.

If verification fails, stop release for that chain. Remove it from new builds, stop serving it, preserve pending transactions and recovery records, and investigate against the recorded block and code. Changing the manifest does not undo a deployment, revoke signatures or change already distributed builds.
