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

## Experimental profile for Ethereum's leanSPHINCS verifier

[LeanSphincs160Profile](src/flat/LeanSphincs160Profile.sol) adapts Ethereum's standalone leanSPHINCS verifier for the 20-byte parameter set, `leanSPHINCS:160-v1`. The verifier is upstream's assembled runtime, [vendored unchanged](vendor/lean-sphincs/README.md) from ethereum/lean-sphincs at tag `v0.2`, commit `395169fc`. Upstream is under audit and may change. The verifier and the adapter are experimental: they are tested, not proved. The profile is not part of the candidate. [flat-owner.json](flat-owner.json) lists neither contract, and DeployFlatOwner and FlatPreflight do not deploy or check them. The two contracts are [listed in a file of their own](#the-listing-of-the-experimental-profile), which approves no deployment. FlatOwner, FlatSafeOwner, FlatMember, Profiles, Registration, FlatTransactionGuard and the three built-in profiles are unchanged, and so are the candidate's pinned runtime hashes.

A manager admits it with `configure`, like any stored profile: the two addresses, the two runtime hashes below, zero parameters and reusable keys. FlatOwner does not build it in ([D17](../docs/decisions.md)).

| Part | Made by | Runtime | keccak256 |
|---|---|---:|---|
| Adapter | This project's build: solc 0.8.28, optimizer with 1,000,000 runs, EVM version prague, no metadata hash | 565 bytes | `0x5f38a21cf53f059716b1062ae3fbc018ee860399deeb6a78e76ca0fc7aa059fe` |
| Verifier | Upstream, with geas v0.3.3. The bytes are deployed as upstream assembled them | 10,362 bytes | `0x7f4f01064748f915da5d2761162d0899c90e50e4071630be24cde7e2200375ba` |

The verifier's hash is the constant `RUNTIME_CODEHASH` of upstream's `LeanSphincs.sol`. Its one function is `verify(bytes pk, bytes message, bytes sig) returns (bool)`. It takes one calldata form, the 7,108 bytes that `abi.encodeCall` makes for a 40-byte key, a 40-byte message and a 6,772-byte signature. For a wrong signature it returns false. For any other calldata it reverts.

**Key and proof.** Key material is `keccak256(pk)`, where `pk` is the 20-byte public seed followed by the 20-byte root. A proof is `pk` followed by the 6,772-byte signature: exactly 6,812 bytes.

**Message.** The verifier takes a 40-byte message. The adapter gives it the 32-byte Winterlock digest followed by eight zero bytes. Two other projects give this verifier a 32-byte hash in the same form: [Safe](https://github.com/safe-fndn/safe-smart-account)'s `LeanSphincsSigner` (commit `beb51a4d`, a constant `MESSAGE_SUFFIX` of eight zero bytes) and [kassandraoftroy/lean-account](https://github.com/kassandraoftroy/lean-account) (`FrameLeanSphincsAuthenticator`, commit `c437b9a`). The digest already names the chain, the member and the row, and either the Safe nonce or a deadline. Upstream notes that one message can have more than one valid signature, so nothing here treats the signature bytes as an identifier.

**What the adapter refuses.** It returns false, with no revert, for parameters, an index or a height that is not zero, for any proof length other than 6,812, for a `pk` whose hash is not the key material, for a missing dependency, for a call to the verifier that reverts, and for an answer that is not exactly the 32-byte word 1. It makes one `STATICCALL`, to the dependency it is given, and has no instruction that reads or writes storage. `Profiles.check` compares both code hashes before every call and gives the adapter at most 3,000,000 gas. A call to the adapter that is not a well-formed encoding of its function reverts in the compiler's decoder. `Profiles.check` always sends a well-formed call and reads a revert as false.

**Relation to EIP-8141.** The [draft](https://eips.ethereum.org/EIPS/eip-8141#protocol-verifiers), read on 25 December 2026, names the same sizes for its protocol verifier (40-byte key, 40-byte message, 6,772-byte signature) and pins the scheme to upstream commit `27c690a`, an ancestor of `v0.2` from before this verifier existed. The draft says that the parameters may change before activation. This profile checks a signature in a contract. It makes no claim under that draft ([frame analysis](../formal/flat-owner/FRAMES.md)).

**The same key in Safe's signer.** A `LeanSphincsSigner` from Safe's factory uses the same verifier instance, the same 40-byte public key and the same message form. Its signatures are over the hash the Safe passes to it. A member's signatures are over the member's own digest, which is another hash of another preimage, so a signature made for one counts for the other only if the two hashes are equal. The rehearsal signs a Safe transaction hash with the member's key, shows that the verifier accepts it for that hash, and shows that the member refuses it with `InvalidProof`. Nothing but the signed hash separates the two uses, and both count against the key's one signing limit.

**Size.** The proof alone is 6,812 bytes. Safe's Transaction Service caps a confirmation and a message signature at 5,000 bytes, counting the whole signature entry ([decision log](../docs/decisions.md), "Size limits"). So an approval of this profile cannot be queued there as a confirmation.

**Signing limit.** Upstream gives 130,687 signing requests for a key of its standard signing profile. Neither the verifier nor the adapter counts signatures. The tests here use upstream's Python reference signer. The core has an experimental signer for this set ([leansphincs160](../core/README.md#leansphincs160-v1)), tested against that reference signer, not proved. Its tests make the proofs of the three fixtures again from their seeds and digests. It does not count signatures either, and no app, phone or board uses it yet.

```sh
forge test --offline --match-path 'test/flat/LeanSphincs160*.t.sol' -vv
```

[The tests](test/flat/LeanSphincs160.t.sol) deploy the verifier from upstream's creation bytecode and compare the result with the pins.

- **Upstream's ten valid vectors** pass the deployed verifier. They sign 40-byte messages whose last eight bytes are not zero, so they do not have the adapter's message form: through `Profiles.check` each is refused. For each the test also shows that the adapter's call is byte for byte `abi.encodeCall(verify, (pk, digest || 8 zero bytes, sig))`.
- **Fresh signatures** of the adapter's message form, made by the vendored `sphincs.py`, pass `Profiles.check`.
- **Refused through `Profiles.check`:** every bit of the key material and of the digest, another key, every byte of the public key in the proof, every part of a signature and every byte of one signature, a signature of another digest, every proof length from 0 to 8,192 other than 6,812 and some longer ones, trailing bytes, a message with a tail that is not zero, a valid proof of the older 18-byte set (5,646-byte signature), parameters, an index or a height that is not zero, another code hash in the profile, and other code at the verifier's or the adapter's address.
- **The adapter alone:** a missing dependency, a precompile as dependency, and a dependency that reverts or answers 0, 2, or a reply of 0, 31, 33, 64 or 65,536 bytes.
- **The two runtimes:** every instruction of each is read and compared with a set that has no storage, block, account, call (other than the adapter's one `STATICCALL`), create or log instruction.
- **On real Safes** in Forge's disposable state, for Safe 1.4.1 and Safe 1.5.0: a member of the manifest's shared implementation admits the profile with a signed `configure`, installs a fresh credential with its proof of possession and pays from the Safe. A statement after its deadline is refused with `Expired`, and one with another deadline than the signed one with `InvalidProof`. A signature of the Safe transaction hash itself, the message Safe's own signer takes, is refused with `InvalidProof`. A second test makes a key of this profile the member's manager, which then retires leanSPHINCS-f with a signed deadline, and the Safe pays again.
- **The exit to Safe's signer**, in [a test file of its own](test/flat/LeanSphincs160Exit.t.sol), for Safe 1.4.1 and Safe 1.5.0 in Forge's disposable state. Safe's `LeanSphincsSignerFactory` is deployed from [its creation code](test/fixtures/safe-leansphincs-signer/README.md), which is Safe's code under LGPL-3.0, through the same proxy with the zero salt: the address and the runtime hash are the ones Sepolia holds. A Safe whose only owner is a member pays through the member. `createSigner` then makes Safe's signer for the same 40-byte public key, one `swapOwner` transaction approved through the member puts that signer in the member's place, and the Safe pays again with the same key's signature of the Safe transaction hash. After the swap a valid approval through the member fails with Safe's `GS026`, a signature made for the member fails at Safe's signer with `GS024`, and the signature for Safe's signer inside a member's envelope fails with `InvalidProof`. The test sets no `FlatTransactionGuard` on the Safe.

[The fixture script](script/leansphincs160-vectors.py) makes the signatures with the vendored reference signer. The possession, approval and retirement digests, and the Safe transaction hashes of the exit test, depend on the test's addresses and deadline, so the test prints the new digests when they change and the script signs them.

Measured locally on 25 December 2026 with Forge 1.9.0 under the Prague rules:

| | Gas |
|---|---:|
| `Profiles.check`, adapter and verifier cold | 91,318 to 91,365 |
| `Profiles.check`, both warm | 86,512 to 86,559 |
| The verifier alone, warm (the bound in upstream's test is 81,200) | 80,832 to 80,865 |
| Calldata of the 6,812 proof bytes at 4 and 16 gas per byte | 108,500 to 108,728 |
| The same bytes at EIP-7623's floor of 10 and 40 gas per byte | 271,250 to 271,820 |
| A Safe 1.5.0 payment, `execTransaction` as one transaction | 366,351 |
| A Safe 1.4.1 payment, `execTransaction` as one transaction | 369,078 |
| `configure` that admits the profile, signed by a leanSPHINCS-f manager | 364,087 |
| `edit` that installs the credential, with the manager's grant and the proof of possession | 661,796 and 661,864 |

The first three rows are execution only, measured inside a contract frame: the first two over six signatures, the third over four. The Safe 1.5.0 payment carried 7,716 bytes of calldata: 21,000, then 113,136 for calldata and 232,215 for execution. For Safe 1.4.1 the parts are 112,992 and 235,086. The payment sends 1 wei to an address that has no balance, and the member reads the stored profile. These are local numbers. They say nothing about fees on a public network, and Glamsterdam prices calldata and state differently: upstream's README gives a calldata floor of 469,912 gas after Glamsterdam, which takes in the execution gas.

### The listing of the experimental profile

[flat-leansphincs-160.json](flat-leansphincs-160.json) lists the two contracts and the profile. **The listing approves no deployment on any chain, and it records none.** Its status is `experimental`, and it has no entry for a chain, a deployment flag or a verification flag. A testnet deployment is recorded in [a file of its own](#the-testnet-record-of-the-experimental-profile): on 25 December 2026 this project sent the adapter to Sepolia for a test run, and on 26 December 2026 the verifier and the adapter to Arbitrum Sepolia and Base Sepolia. The verifier's address is shared with other projects, and some chains hold it already ([below](#where-the-verifier-is-already-deployed)).

| | Salt | Predicted address |
|---|---|---|
| Verifier, `LeanSphincs` | zero | `0x65af858d458f0ddD3191473930570205fA8c065F` |
| Adapter, `LeanSphincs160Profile` | keccak256 of `Winterlock.flat.lean-sphincs-160.v1` | `0x323E94759a3bf4ae981d370Fab63D6C50631B116` |

The profile id is `0x74243644039c4ae8ac0830a06dc0536f66f8ea3da79889af76133e445ec30eba`.

Each address follows from the candidate's deterministic deployment proxy, the salt and the creation code alone. The profile id is `Profiles.id` of the two addresses, the two runtime hashes, zero parameters and `oneTime = false`. None of these values depends on FlatOwner, on its deployment script or on flat-owner.json.

**One verifier instance for three projects.** The verifier's creation code is upstream's file `leansphincs_initcode.hex`, sent unchanged: keccak256 `0x9fcb03c933fd8ac29bfe772c8a364251a62022f2e58598d7fc67d029854a058c`. Safe at commit `beb51a4d` vendors the same file and deploys it through the same proxy for its `LeanSphincsSigner` (`src/deploy/deploy_signers.ts`, with `deterministicDeployment: true`), and its test pins the same two code hashes. lean-account at commit `c437b9a` sends the same file through the same proxy with the zero salt (`script/Deploy.s.sol`) and names the resulting address as `DefaultAuthenticators.LEAN_SPHINCS_EVM`. The address computed here from the proxy, the zero salt and that hash is the same. So where one project has deployed the verifier, the others find it: the script compares the code hash of an existing verifier before it sends anything, keeps it and sends the adapter alone. Where the verifier is missing, anyone can create it with the same call. Upstream itself names no address. To reproduce the two creation code hashes from `contracts/` after `./setup.sh` and `forge build`:

```sh
cast keccak "0x$(cat vendor/lean-sphincs/evm/bytecode/leansphincs_initcode.hex)"
cast keccak "$(jq -r .bytecode.object out/LeanSphincs160Profile.sol/LeanSphincs160Profile.json)"
```

The listing is a file of its own because the candidate's readers take every entry of `contracts` in flat-owner.json as a pin that a chain must hold, and the manifest generator compares that file as a whole. A [test](test/LeanSphincs160Deployment.t.sol) fails if either contract appears there or in flat-testnets.json.

[DeployLeanSphincs160](script/DeployLeanSphincs160.s.sol) is the only script that deploys the two contracts. DeployFlatOwner never does. The script accepts chain IDs 31337 and 31338 and the three [staging testnets](#deploy-on-the-testnets). It refuses every other chain, including 1, 42161 and 8453. That it accepts a testnet is no approval to deploy there. It requires the exact deterministic deployment proxy runtime, refuses creation code that differs from the pins, sends only what is missing and checks both runtime hashes either way. Repeating it on a complete deployment sends no transactions.

`LeanSphincs160Preflight`, in the same file, is read-only. Both entry points require the expected chain ID, the listing's `experimental` status with exactly its seven entries, and salts, addresses, code hashes, upstream's tag and commit, and a profile descriptor equal to the build and to upstream's two files. `preflight` allows a missing contract, but no other code and no occupied address. `verifyDeployed` requires both runtimes.

```sh
forge test --offline --match-path test/LeanSphincs160Deployment.t.sol
```

The tests compare the listing with upstream's files, the compiler output and the predictions. They deploy in Forge's own state on the five accepted chain IDs, repeat the run and count the proxy's creations. They show that an existing verifier or adapter is kept, that DeployFlatOwner leaves both addresses empty, that other code at either address fails the script and both checks, that the mainnets are refused, that the listing cannot carry an approval, and that the listed profile checks a signature of the reference signer.

To rehearse on a disposable Anvil, start `anvil --host 127.0.0.1 --chain-id 31337 --hardfork prague` and run from `contracts/`:

```sh
RPC=http://127.0.0.1:8545
CHAIN_ID=31337
SENDER=$(cast rpc --rpc-url "$RPC" eth_accounts | jq -r '.[0]')
forge script script/DeployLeanSphincs160.s.sol:LeanSphincs160Preflight --offline \
  --rpc-url "$RPC" --sig 'preflight(uint256)' "$CHAIN_ID"
forge script script/DeployLeanSphincs160.s.sol:DeployLeanSphincs160 --offline \
  --rpc-url "$RPC" --unlocked --sender "$SENDER" --broadcast
forge script script/DeployLeanSphincs160.s.sol:LeanSphincs160Preflight --offline \
  --rpc-url "$RPC" --sig 'verifyDeployed(uint256)' "$CHAIN_ID"
```

On 25 December 2026 this ran against a local Anvil 1.9.0. `verifyDeployed` failed before the deployment and passed after it. The verifier's creation used 2,286,781 gas and the adapter's 176,228. Both addresses then held the pinned runtimes, the deployed adapter accepted a fixture signature through `eth_call`, and a second run of the script sent nothing. In a second rehearsal another account first created the verifier with the plain call, the proxy with the zero salt and upstream's creation bytecode. The script then sent one transaction, the adapter's. With other code put at the verifier's address the script stopped with `wrong verifier or adapter` and sent nothing.

A testnet takes the same three commands after a decision to deploy there, with the testnet's endpoint and chain ID and the sender's own signing option in place of `--unlocked`. Check the proxy with `cast code` first and rehearse on a local fork, as for the [candidate's contracts](#deploy-on-the-testnets). Read the verifier's address first as well: if it already holds code, compare its hash with the pin above.

```sh
cast keccak "$(cast code 0x65af858d458f0ddD3191473930570205fA8c065F --rpc-url "$RPC")"
```

Sepolia runs Glamsterdam, where contract creation costs much more than on Prague. No creation was estimated there for this version. Take an estimate from the live chain before sending, as the [notes on the candidate](#deploy-on-the-testnets) describe.

#### Where the verifier is already deployed

Read on 25 December 2026 through public nodes, in a separate check that is not part of the tests or scripts here:

| Chain | Code at `0x65af858d458f0ddD3191473930570205fA8c065F` | Block and date the check names |
|---|---|---|
| Ethereum mainnet | The pinned runtime | 26707699, 25 December 2026 |
| Sepolia | The pinned runtime | 12389269, 22 December 2026 |
| Arbitrum Sepolia | None. This project created it on 26 December 2026 ([below](#the-testnet-record-of-the-experimental-profile)) | |
| Base Sepolia | None. This project created it on 26 December 2026 ([below](#the-testnet-record-of-the-experimental-profile)) | |

Repeat the reading with the `cast code` command above before relying on it. On a chain that holds the verifier the script sends the adapter alone. The script still refuses every mainnet, and this record approves nothing.

#### The testnet record of the experimental profile

[flat-leansphincs-160-testnets.json](flat-leansphincs-160-testnets.json) records testnet deployments in the form of [flat-testnets.json](flat-testnets.json): for each chain the chain ID, name, sender and, for each of the two contracts, the address, transaction hash and block. Do not add the two contracts to flat-testnets.json or to `contracts` in flat-owner.json: a test requires each chain of that record to list exactly the candidate's contracts. The record approves nothing.

On 25 December 2026 the script ran on Sepolia with `--skip-simulation --gas-estimate-multiplier 120`, so that Forge took the node's gas estimate. It kept the verifier it found and sent one transaction, the adapter's, which used 1,085,386 gas in block 12410668. `verifyDeployed(11155111)` passed afterwards.

On 26 December 2026 the script ran on Arbitrum Sepolia and on Base Sepolia, after a rehearsal on a local fork of each. Neither chain held the verifier, so the script sent two transactions on each: the verifier's creation, which used 2,286,781 gas, and the adapter's, which used 176,228. Arbitrum Sepolia holds them from blocks 341157057 and 341157059, Base Sepolia from blocks 76755291 and 76755293. On both chains a second endpoint returned the two pinned runtime hashes, `verifyDeployed` passed, the verifier answered true for a fixture signature and false for the same signature over another message, both through `eth_call`, and a second run of the script sent nothing. Neither chain held Safe's `LeanSphincsSignerFactory` at the address it has on Sepolia when read that day, so the exit to Safe's signer was not run there.

On 25 December 2026 [the exit to Safe's signer](test/flat/LeanSphincs160Exit.t.sol) ran there with real transactions, once with a Safe 1.4.1 and once with a Safe 1.5.0, both created for the test with throwaway keys. The reference signer made the signatures. Each Safe paid through the member `0xD9D6e721191443FF15e76E4E8919a94bc47eaD95`, replaced the member by Safe's signer for the same public key with one `swapOwner` transaction, and paid again through that signer.

| | Safe 1.4.1 `0xFedA50cB64B5001346AD9301A987bD1434a614F8` | Safe 1.5.0 `0x13521a6c218778f35117cFB0E8a3a82d7195fee3` |
|---|---|---|
| Payment through the member | block 12410678, 511,638 gas | block 12410700, 508,824 gas |
| `createSigner` | block 12410681, 2,830,802 gas | block 12410703, 2,830,802 gas |
| `swapOwner` through the member | block 12410684, 532,211 gas | block 12410706, 529,358 gas |
| Payment through Safe's signer | block 12410687, 480,152 gas | block 12410709, 480,152 gas |

Afterwards each Safe's only owner was Safe's signer. An `eth_call` of a further payment with a valid approval through the member reverted with `GS026`. Safe's signer and its factory are code from Safe's main branch, not a release.
