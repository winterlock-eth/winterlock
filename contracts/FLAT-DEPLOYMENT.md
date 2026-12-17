# Flat owner v1 deployment checks

[flat-owner.json](flat-owner.json) records the deployment pins that preflight and the isolated proof builds check against compiled artifacts. The manifest grants no public deployment or verification approval.

**Proofs for this candidate.** Since 15 December 2026 the implementation signs deadlines into management statements, dates history by block timestamp, serves three profiles from code, computes a member's genesis state from the key in the member's code and is named by a constant hash in FlatMember ([D17](../docs/decisions.md)). A member's runtime is 77 bytes, the 45-byte proxy and the key. The bytecode proofs cover this runtime: FlatSafeOwner at contract commit `05870c16`, 19,629 bytes, Keccak-256 `0xb521fdbe…546c`. The [proof summary](../formal/flat-owner/README.md#what-is-proved-for-runtime-05870c16) lists the proof folders, their result counts and the main premises. The optional transaction guard is not covered for this runtime.

The [FlatMember forwarding proof](../formal/flat-owner/proxy/README.md) covers the 45-byte proxy and takes the delegated execution as a premise. The [implementation proof](../formal/flat-owner/implementation/README.md) checks the exact runtime's control flow, external call instructions and the dispatch of its 25 selectors. [Operations](../formal/flat-owner/implementation/operations/README.md) proves that the 21 selectors other than the four mutations keep storage. The [group retirement proof](../formal/flat-owner/implementation/retire/README.md) checks storage effects, manager checks and the verifier input. The [edit](../formal/flat-owner/implementation/edit/README.md), [configure](../formal/flat-owner/implementation/configure/README.md) and [reset](../formal/flat-owner/implementation/reset/README.md) proofs do the same for the other mutations. The [constructor proof](../formal/flat-owner/implementation/construction/README.md) shows that 57,287 gas at creation frame entry installs the member on Prague, Osaka, BPO1 and BPO2. It does not cover Glamsterdam. For the built-in leanSphincs-f verifier and the pinned adapter pairs, the [adapter proofs](../formal/flat-owner/implementation/adapters/README.md) derive the verifier's answer from reference acceptance under explicit code and gas premises. The [verification record](../docs/flat-release-evidence.md) lists assumptions and release gaps.

## Start a new local fixture

The [dated-history candidate](../formal/flat-owner/HISTORY.md) changes the owner, member and guard pins. Recreate disposable members and guard fixtures together. Update any external sponsor allowlist before pairing. The predictable registration stamp remains available for setup and receipt recovery. For strict Safe policy, rebuild the history from the new four-word `Installed` payloads and use the live root from the same chain and snapshot as the row. Check cutoff boundaries in that chain’s EVM block units.

A reset must advance the era by 1 through `2^32` inclusive. Display the signed era and compare it with the current era on each chain. A common successor must meet the bound on every member.

## Reproduce the candidate

Use the repository's pinned Foundry, app dependencies and WASM build tools. From the repository root, run these checks.

```sh
contracts/setup.sh
(cd contracts && forge build && forge test --offline --match-path 'test/{FlatDeployment,FlatPreflight,FlatRehearsal,flat/FlatSafe}.t.sol')
(cd app && npm ci && npm run wasm)
node contracts/script/flat-manifest.mjs
node formal/flat-owner/d6.mjs
```

[The manifest check](script/flat-manifest.mjs) recomputes every field from the compiled artifacts and a public test vector. Pass `--write` only when intentionally regenerating the checked-in candidate. The generator always disables release. A change to this file can change every predicted member address. Review the compiler and code changes and reconcile the clients before accepting new values.

[The deployment tests](test/FlatDeployment.t.sol) independently reconstruct the same inputs in Solidity. [The WASM test](../formal/flat-owner/d6.mjs) starts a loopback Anvil and deploys a real member and a Safe 1.4.1 proxy. The manager admits D6 and grants a scoped device the TX and ISSUE rights. The device enrolls a fresh tree. The test checks the typed approval against the owner and the Safe, records uses in a temporary file, exercises competing payments and rejects an outstanding payment after group retirement. It assumes one writer and an uninterrupted, complete log. The temporary file is a fixture and supplies no evidence about resistance to copying or rollback on a real device.

## Check the candidate on an isolated fork

[FlatPreflight](script/FlatPreflight.s.sol) has two read-only entry points. Both require the expected chain ID (1, 42161 or 8453, or a [staging testnet](#deploy-on-the-testnets)), the correct CREATE2 deployer and a local-only candidate with deployment and verification disabled on all three chains. Both check the [shared verifier salts and predictions](script/VerifierDeployment.sol) against [flat-owner.json](flat-owner.json). [DeploymentChecks](script/DeploymentChecks.sol) also compares the leanSphincs-f and WOTS D6 runtime hashes with the verifier bytes used by Lean. The flat implementation and adapter proofs have a [separate build check](../formal/flat-owner/implementation/README.md).

From `contracts/`, set `FORK_RPC` to an isolated local fork and `CHAIN_ID` to its expected chain ID.

```sh
forge script script/FlatPreflight.s.sol:FlatPreflight --offline \
  --rpc-url "$FORK_RPC" --sig 'preflight(uint256)' "$CHAIN_ID"
```

- `preflight` checks the salts, predicted addresses, runtime hashes, profile descriptors, member prefix and example address against the build. It accepts a missing shared contract only at an address with zero nonce. Conflicting code fails.
- `verifyShared` also requires all seven shared runtimes in the manifest, including the optional original leanSphincs pair. Run the same command with `--sig 'verifyShared(uint256)'` on a populated fork. The member address is a prediction. No member needs to exist.

The [offline tests](test/FlatPreflight.t.sol) simulate empty, partial and populated deployments and reject altered pins and approval flags. Passing these checks leaves the [production release gates](../docs/production.md) in place. The supported profiles, client and relayer checks, and per-chain release evidence still need review.

## Rehearse deployment and migration

[FlatRehearsal](test/FlatRehearsal.t.sol) runs entirely in Forge’s disposable test state. The offline run starts from an empty deployment under each of chain IDs 1, 8453 and 42161. It inserts the test CREATE2 deployer and checks that the same public fixture key yields distinct registration stamps across the three signing domains. This is a synthetic regression. Real network evidence remains pending.

From `contracts/`, run the synthetic matrix with `FLAT_FORK_CHAIN` and `FLAT_FORK_BLOCK` unset.

```sh
forge test --offline --match-path test/FlatRehearsal.t.sol -vv
```

For each isolated fork, set `FORK_RPC` to the local endpoint, `CHAIN_ID` to the target chain ID and `BLOCK` to a reviewed positive block number. Use the same block for both Safe versions. The fork mode checks the active chain, the block height and the deployer bytes directly at the source block. Forge can add a default deployer to its test state even when the source has none. Supplying fork settings without an active fork fails.

```sh
FLAT_FORK_CHAIN="$CHAIN_ID" FLAT_FORK_BLOCK="$BLOCK" \
  forge test --offline --match-path test/FlatRehearsal.t.sol -vv \
  --fork-url "$FORK_RPC" --fork-block-number "$BLOCK" --no-storage-caching
```

Each run preflights the existing contracts, fills missing shared deployments and checks all seven runtimes. The fixture member must be fresh. It checks the proxy, plan and initial manager, then repeats the deployment and checks the CREATE2 deployer nonce. The [migration fixture](test/flat/FlatSafe.t.sol) uses locally built Safe 1.4.1 and 1.5.0 contracts and public test keys. It exercises a payment in a snapshot, then restores that snapshot and switches the sole manager from leanSphincs-f to the original leanSphincs profile. After retiring the old profile, it rejects the same payment approval at the same nonce, pays using a fresh credential, and checks the unchanged owner and threshold. The rehearsal retires the device group and retries deployment again, checking that the retired profile stays retired. A separate Safe test exercises a D6-authorized owner swap to a fresh FlatMember. It rejects the removed owner’s next approval and accepts a payment from the successor.

Save the verbose results with the commit, compiler and execution settings, block number and independently checked block hash. Output includes the manifest SHA-256, implementation and member addresses and runtime hashes, registration stamps and Safe fixture address. The fixtures use simulated funding and gas for test signing. The [release record](../docs/flat-release-evidence.md) still needs verification of actual Safe deployments, client and relayer flows, cross-chain interruption, fees and finality. These tests grant no deployment approval.

## Deploy shared code on a disposable Anvil

Start a fresh local node with `anvil --host 127.0.0.1 --chain-id 31337`. In another shell run the following from the repository root. The command uses an unlocked local test account and submits transactions only to that node.

```sh
cd contracts
RPC=http://127.0.0.1:8545
SENDER=$(cast rpc --rpc-url "$RPC" eth_accounts | jq -r '.[0]')
forge script script/DeployFlatOwner.s.sol:DeployFlatOwner \
  --rpc-url "$RPC" --unlocked --sender "$SENDER" --broadcast --offline
```

[DeployFlatOwner](script/DeployFlatOwner.s.sol) accepts chain IDs 31337 and 31338 and the [staging testnets](#deploy-on-the-testnets). It refuses every other chain, including 1, 42161 and 8453. It requires the exact deterministic deployment proxy runtime, keeps the existing leanSPHINCS-f and D6 verifier addresses, and deploys the original leanSphincs verifier, three adapters and one FlatSafeOwner implementation. It checks every runtime hash even when contracts already exist. Repeating the command on a complete deployment sends no transactions. The implementation takes no constructor arguments and has no genesis and no manager. Never enroll the shared implementation as a member.

The optional `profiles.leanSphincsOriginal` entry pairs `LeanSphincsOriginalProfile` with the vendored `LeanSphincsAsm` built via IR. It accepts a 5,684-byte proof and uses the same root-then-public-seed key layout as leanSPHINCS-f. The deployment test checks this pair against an upstream known answer. It is built into the owner like leanSPHINCS-f and D6, so the owner serves its descriptor from code. For all three built-ins the owner does the adapter's checks itself and calls the verifier directly; the adapters stay deployed for other callers and tools. Each member’s manager must still explicitly admit the profile on each chain before installing a key for it.

## Deploy on the testnets

On 2026-12-15 the owner approved the shared contracts for staging on Sepolia (11155111), Arbitrum Sepolia (421614) and Base Sepolia (84532). This grants no mainnet approval. The flags in [flat-owner.json](flat-owner.json) stay off.

[flat-testnets.json](flat-testnets.json) is the deployment record. For each testnet it lists the chain ID, name, sender and the seven shared addresses. Fill in each transaction hash and block from the receipts. A [deployment test](test/FlatDeployment.t.sol) checks that the record's addresses equal the manifest's.

Check the deterministic deployment proxy on the live chain with `cast code` before sending. Do not rely on the scripts' own check alone: in Forge's test state on a fork, Forge can insert its own copy of the proxy. The hash must equal `deployerRuntimeKeccak256` in the manifest.

```sh
cast keccak "$(cast code 0x4e59b44847b379578588920cA78FbF26c0B4956C --rpc-url "$RPC")"
```

From `contracts/`, set `RPC` to the testnet's endpoint and `CHAIN_ID` to its chain ID. Run `preflight` before sending and `verifyShared` after the receipts.

```sh
forge script script/FlatPreflight.s.sol:FlatPreflight --offline \
  --rpc-url "$RPC" --sig 'preflight(uint256)' "$CHAIN_ID"
forge script script/FlatPreflight.s.sol:FlatPreflight --offline \
  --rpc-url "$RPC" --sig 'verifyShared(uint256)' "$CHAIN_ID"
```

Rehearse the deployment on a local fork first. Start `anvil --fork-url "$RPC" --auto-impersonate` and run DeployFlatOwner against it with `--unlocked --sender` set to the deployer. Then run `verifyShared` against the fork. A second run of DeployFlatOwner sends nothing. The [fork rehearsal](#rehearse-deployment-and-migration) also takes the testnet chain IDs.

Sepolia runs Glamsterdam, where contract creation costs much more than on Prague. EIP-7825 caps a transaction's execution gas at 16,777,216. Under EIP-8037 that cap does not apply to state gas, such as the code deposit, which is paid from the part of the gas limit above it. The current FlatSafeOwner's creation was estimated at 31,044,356 gas on Sepolia and used 30,556,988 (the earlier implementation used 24,778,795). Send it with an explicit gas limit above the estimate, for example `cast send --gas-limit 33600000`. A tool that rejects or clamps gas limits above 2^24 cannot send it. Anvil picks its hardfork from the forked chain, so check each estimate against the live chain before sending.

On 2026-12-15 all seven contracts went to Sepolia, Arbitrum Sepolia and Base Sepolia. Each runtime hash was read back through a second node, and `verifyShared` passes on all three. FlatSafeOwner's creation used 24,778,795 gas on Sepolia and 3,651,163 gas on the two L2s. That FlatSafeOwner, 0xC6393a0DE4E17f77093C0C8f45762589235a6F64, is the implementation before signed deadlines, and it stays on chain. The current one went to all three on 2026-12-17 from the same deployer, after the same fork rehearsal. Its creation used 30,556,988 gas on Sepolia (gas limit 33,527,904) and 4,289,134 gas on the two L2s. Each runtime hash was read back through a second node, and `verifyShared` passes on all three again.

## Predict a member

1. Obtain the initial manager's 32-byte leanSPHINCS-f material, the 16-byte public root followed by the 16-byte public seed. A nonzero value is mandatory. The constructor cannot establish possession. Never use the example key for a real account.
2. Concatenate `member.initCodePrefix` and that 32-byte material without any length word. The prefix contains the exact FlatMember creation code and the implementation address. The first profile is always the built-in leanSPHINCS-f.
3. Compute the low 20 bytes of `keccak256(0xff || deployer || member.salt || keccak256(initCode))`. The inputs have lengths 1, 20, 32 and 32 bytes respectively. The manifest's `member.example` pins one public test vector.
4. Send `member.salt || initCode` to `deployer` on the local node. The resulting runtime must equal `member.runtimePrefix || material` (77 bytes). Verify the shared code pins. Read the resulting proxy using the FlatSafeOwner ABI. At creation only the leanSPHINCS-f profile is active and row zero holds the manager with MANAGE and ROTATE. Creation stores only the creation time; the owner computes this genesis state from the key at the end of the member's code until a write changes it.

Equal inputs produce the same member address on independent networks. Registration stamps and authorizations remain chain-specific. A previously deployed member can rotate or revoke the initial manager. Check live authority separately on each network before signing.
