# Flat owner v1 deployment checks

[flat-owner.json](flat-owner.json) records the deployment pins that preflight and the isolated proof builds check against compiled artifacts. The manifest grants no public deployment or verification approval.

The [FlatMember forwarding proof](../formal/flat-owner/proxy/README.md) covers the candidate’s 45-byte runtime and takes the delegated execution as a premise. The [implementation proof](../formal/flat-owner/implementation/README.md) checks the exact runtime’s control flow, external call instructions and selector dispatch. The [group retirement proof](../formal/flat-owner/implementation/retire/README.md) checks storage effects, manager checks and the verifier response. It derives allocator bounds and proves the exact verifier target and ABI input for a represented reusable issuer and matching target epoch. Lean checks the profile code hashes and proves storage preservation for the 21 read-only methods. For the pinned leanSphincs-f pair, the [adapter proof](../formal/flat-owner/implementation/retire/README.md#what-the-reusable-verifier-proves) derives reference acceptance under explicit code and dispatch premises. The [constructor proof](../formal/flat-owner/implementation/construction/README.md) establishes initialization and the [edit proof](../formal/flat-owner/implementation/edit/README.md) covers enrollment writes. The [verification record](../docs/flat-release-evidence.md) lists assumptions and release gaps.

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

[DeployFlatOwner](script/DeployFlatOwner.s.sol) accepts chain IDs 31337 and 31338 and the [staging testnets](#deploy-on-the-testnets). It refuses every other chain, including 1, 42161 and 8453. It requires the exact deterministic deployment proxy runtime, keeps the existing leanSPHINCS-f and D6 verifier addresses, and deploys the original leanSphincs verifier, three adapters and one FlatSafeOwner implementation. It checks every runtime hash even when contracts already exist. Repeating the command on a complete deployment sends no transactions. The implementation uses the constant `implementationMaterial` only to initialize its own unrelated storage. Never enroll the shared implementation as a member.

The optional `profiles.leanSphincsOriginal` entry pairs `LeanSphincsOriginalProfile` with the vendored `LeanSphincsAsm` built via IR. It accepts a 5,684-byte proof and uses the same root-then-public-seed key layout as leanSPHINCS-f. The deployment test checks this pair against an upstream known answer. Deploying the pair leaves all existing address predictions intact. Each member’s manager must explicitly admit the profile on each chain before installing a key for it.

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

Sepolia runs Glamsterdam, where contract creation costs much more than on Prague. EIP-7825 caps a transaction's execution gas at 16,777,216. Under EIP-8037 that cap does not apply to state gas, such as the code deposit, which is paid from the part of the gas limit above it. FlatSafeOwner's creation needs 25,174,445 gas on Sepolia, of which about 0.92 million is execution. Send it with an explicit gas limit above the estimate, for example `cast send --gas-limit 27200000`. A tool that rejects or clamps gas limits above 2^24 cannot send it. Anvil picks its hardfork from the forked chain, so check each estimate against the live chain before sending.

On 2026-12-15 all seven contracts went to Sepolia, Arbitrum Sepolia and Base Sepolia. Each runtime hash was read back through a second node, and `verifyShared` passes on all three. FlatSafeOwner's creation used 24,778,795 gas on Sepolia and 3,651,163 gas on the two L2s.

## Predict a member

1. Obtain the initial manager's 32-byte leanSPHINCS-f material, the 16-byte public root followed by the 16-byte public seed. A nonzero value is mandatory. The constructor cannot establish possession. Never use the example key for a real account.
2. Concatenate `member.initCodePrefix` and that 32-byte material without any length word. The prefix contains the exact FlatMember creation code, implementation address and first verifier profile.
3. Compute the low 20 bytes of `keccak256(0xff || deployer || member.salt || keccak256(initCode))`. The inputs have lengths 1, 20, 32 and 32 bytes respectively. The manifest's `member.example` pins one public test vector.
4. Send `member.salt || initCode` to `deployer` on the local node. Compare the resulting 45-byte runtime hash with `member.runtimeKeccak256` and verify the shared code pins. Read the resulting proxy using the FlatSafeOwner ABI. At creation only the leanSPHINCS-f profile is active and row zero holds the manager with MANAGE and ROTATE.

Equal inputs produce the same member address on independent networks. Registration stamps and authorizations remain chain-specific. A previously deployed member can rotate or revoke the initial manager. Check live authority separately on each network before signing.

## Experimental profile for Ethereum's leanSPHINCS verifier

[LeanSphincs160Profile](src/flat/LeanSphincs160Profile.sol) adapts Ethereum's reference verifier for the 20-byte parameter set, [vendored unchanged](vendor/lean-sphincs/README.md) from ethereum/lean-sphincs at commit `27c690a`. Upstream is under audit and may change. The verifier and the adapter are tested, not proved. The profile is not part of the candidate. [flat-owner.json](flat-owner.json) lists neither contract, and DeployFlatOwner and FlatPreflight do not deploy or check them. The two contracts are [listed in a file of their own](#the-listing-of-the-experimental-profile), which approves no deployment. FlatOwner, FlatMember, FlatSafeOwner and the three existing profiles are unchanged.

A manager admits it with `configure`, like any stored profile: the two addresses, the two runtime hashes below, zero parameters and reusable keys.

| Part | Built with | Runtime | keccak256 |
|---|---|---:|---|
| Adapter | This project's settings: solc 0.8.28, optimizer with 1,000,000 runs, EVM version prague, no metadata hash | 557 bytes | `0x538cb7e4aa48f48cb373203ebcae69c795afd1abf04e216f642280bba532462e` |
| Verifier | Upstream's settings, by `setup.sh`: solc 0.8.39, via-IR, optimizer with 1,000,000 runs, EVM version cancun, metadata hash included | 11,918 bytes | `0x5fa3df472a4ef0f93e961f7171c66cd6d125d10c54b6ab915d5fff524642cb40` |

Key material is `keccak256(pk)`, where `pk` is the 20-byte public seed followed by the 20-byte root. A proof is `pk` followed by the 6,772-byte signature: exactly 6,812 bytes. The adapter checks the commitment and calls `verify(seed, root, digest, 0, signature)` with each key half alone in its word. The key therefore signs the 32-byte digest followed by eight zero bytes. EIP-8141 defines no padding for this set yet. Check this message form again when its pin moves.

```sh
forge test --offline --match-path test/flat/LeanSphincs160.t.sol -vv
```

[The tests](test/flat/LeanSphincs160.t.sol) pin both runtimes. They run upstream's ten valid vectors against the verifier, and signatures of the adapter's message form by upstream's Python reference signer through `Profiles.check`. They reject altered keys, digests and every part of a signature, other lengths, a message with a tail that is not zero and a valid proof of the older 18-byte set. In Forge's disposable state a member of the manifest's shared implementation admits the profile, installs a fresh credential with its proof of possession and pays from a Safe 1.4.1 and a Safe 1.5.0. [The fixture script](script/leansphincs160-vectors.py) makes the signatures. The possession and approval digests depend on the test's addresses, so the test prints the new digests when they change and the script signs them.

Measured locally on 15 December 2026 over six signatures:

| | Gas |
|---|---:|
| `Profiles.check`, adapter and verifier cold | 100,184 to 100,366 |
| `Profiles.check`, both warm | 95,378 to 95,560 |
| The verifier alone, warm (upstream's ceiling is 91,330) | 90,917 to 91,052 |
| Calldata of the 6,812 proof bytes at 4 and 16 gas per byte | 108,536 to 108,728 |
| The same bytes at EIP-7623's floor of 10 and 40 gas per byte | 271,340 to 271,820 |

The first three rows are execution only, measured inside a contract frame. A payment's `execTransaction` carried 7,716 bytes of calldata and used about 380,000 gas as one transaction: 21,000, about 113,000 for calldata and about 246,000 for execution. These are local numbers for the Prague rules. They say nothing about fees on a public network.

### The listing of the experimental profile

[flat-leansphincs-160.json](flat-leansphincs-160.json) lists the two contracts and the profile. **The listing approves no deployment on any chain, and it records none.** Its status is `experimental`, and it has no entry for a chain, a deployment flag or a verification flag. On 15 December 2026 both addresses were empty on Sepolia, Arbitrum Sepolia and Base Sepolia, read through public nodes.

| | Salt label | Predicted address |
|---|---|---|
| Verifier, `LeanSphincs` | `Winterlock.leansphincs-160-verifier.v1` | `0xc66bc395F5a5c7Eb1273791b1A7d4B4a0924A9f0` |
| Adapter, `LeanSphincs160Profile` | `Winterlock.flat.lean-sphincs-160.v1` | `0x3F15d8B989536941F7F955e107bFA9E9aACAe376` |

The profile id is `0x972fdc0ed1cf9563fbcd6de52b611f255ac45b2f60a535f4e50906fcc3bc13bf`.

Each salt is the keccak256 of its label. Each address follows from the candidate's deterministic deployment proxy, the salt and the creation code alone. The profile id is `Profiles.id` of the two addresses, the two runtime hashes, zero parameters and `oneTime = false`. None of these values depends on FlatOwner, on its deployment script or on flat-owner.json. For each contract the listing also gives the creation code hash, the runtime hash, the source, the artifact and the compiler settings. The verifier's creation code ends in a hash of its compiler record, so its hash fixes the source bytes and the settings. To reproduce the two creation code hashes from `contracts/` after `./setup.sh` and `forge build`:

```sh
cast keccak "$(jq -r .bytecode.object vendor/lean-sphincs/evm/out/LeanSphincs.sol/LeanSphincs.json)"
cast keccak "$(jq -r .bytecode.object out/LeanSphincs160Profile.sol/LeanSphincs160Profile.json)"
```

The listing is a file of its own because the candidate's readers take every entry of `contracts` in flat-owner.json as a pin that a chain must hold, and the manifest generator compares that file as a whole. A [test](test/LeanSphincs160Deployment.t.sol) fails if either contract appears there.

[DeployLeanSphincs160](script/DeployLeanSphincs160.s.sol) is the only script that deploys the two contracts. DeployFlatOwner never does. The script accepts chain IDs 31337 and 31338 and the three [staging testnets](#deploy-on-the-testnets). It refuses every other chain, including 1, 42161 and 8453. That it accepts a testnet is no approval to deploy there. It requires the exact deterministic deployment proxy runtime, refuses a build whose creation code differs from the listing, sends only what is missing and checks both runtime hashes either way. Repeating it on a complete deployment sends no transactions.

`LeanSphincs160Preflight`, in the same file, is read-only. Both entry points require the expected chain ID, the listing's `experimental` status with exactly its seven entries, and salts, addresses, code hashes and profile descriptor equal to the build. `preflight` allows a missing contract, but no other code and no occupied address. `verifyDeployed` requires both runtimes.

```sh
forge test --offline --match-path test/LeanSphincs160Deployment.t.sol
```

The tests compare the listing with the compiler output and the predictions. They deploy in Forge's own state on the five accepted chain IDs, repeat the run and count the proxy's creations. They show that DeployFlatOwner leaves both addresses empty, that other code at either address fails the script and both checks, that the mainnets are refused, that the listing cannot carry an approval, and that the listed profile checks a signature of the reference signer.

To rehearse on a disposable Anvil, start `anvil` and run from `contracts/` with one of its accounts as `SENDER`:

```sh
RPC=http://127.0.0.1:8545
CHAIN_ID=31337
forge script script/DeployLeanSphincs160.s.sol:LeanSphincs160Preflight --offline \
  --rpc-url "$RPC" --sig 'preflight(uint256)' "$CHAIN_ID"
forge script script/DeployLeanSphincs160.s.sol:DeployLeanSphincs160 --offline \
  --rpc-url "$RPC" --unlocked --sender "$SENDER" --broadcast
forge script script/DeployLeanSphincs160.s.sol:LeanSphincs160Preflight --offline \
  --rpc-url "$RPC" --sig 'verifyDeployed(uint256)' "$CHAIN_ID"
```

A testnet takes the same three commands after a decision to deploy there, with the testnet's endpoint and chain ID and the sender's own signing option in place of `--unlocked`. Check the proxy with `cast code` first and rehearse on a local fork, as for the [candidate's contracts](#deploy-on-the-testnets).

Under Sepolia's Glamsterdam rules the verifier's creation is estimated at 18,862,961 gas (a public node, 15 December 2026), above 2^24. On a local Anvil fork of Sepolia the script sent it. If a tool rejects or clamps that gas limit, send the verifier as a plain transaction to the proxy, salt first, and let the script send the adapter:

```sh
L=flat-leansphincs-160.json
DATA=$(cast concat-hex "$(jq -r .contracts.LeanSphincs.salt $L)" \
  "$(jq -r .bytecode.object vendor/lean-sphincs/evm/out/LeanSphincs.sol/LeanSphincs.json)")
cast estimate "$(jq -r .deployer $L)" "$DATA" --rpc-url "$RPC"
cast send "$(jq -r .deployer $L)" "$DATA" --gas-limit 20500000 --rpc-url "$RPC"
```

Add the sender's signing option to `cast send`. Run `preflight` before that transaction: it is what compares the build with the listing. On a plain Anvil the verifier's creation used 2,554,142 gas and the adapter's 174,488. On the local Sepolia fork the verifier's creation used 18,564,920 gas. The public nodes of Arbitrum Sepolia and Base Sepolia each estimated 2,597,020 gas for the verifier and 177,040 for the adapter.

Record a later testnet deployment in a file of its own, `flat-leansphincs-160-testnets.json`, in the form of [flat-testnets.json](flat-testnets.json): for each chain the chain ID, name, sender and, for each of the two contracts, the address, transaction hash and block. Do not add the two contracts to flat-testnets.json or to `contracts` in flat-owner.json: a test requires each chain of that record to list exactly the candidate's contracts.
