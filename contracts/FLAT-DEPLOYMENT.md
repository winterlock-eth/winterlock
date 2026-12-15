# Flat owner v1 local deployment

[flat-owner.json](flat-owner.json) is a reproducible **local candidate**. No public chain has a deployment or verification approval. The existing [release manifest](production.json) and AdminOwner proof inputs remain separate. The [FlatMember forwarding proof](../formal/flat-owner/proxy/README.md) covers the candidate’s 45-byte runtime and takes the delegated execution as a premise. The [implementation proof](../formal/flat-owner/implementation/README.md) checks the exact runtime’s control flow, external call instructions and selector dispatch. The [group retirement proof](../formal/flat-owner/implementation/retire/README.md) checks storage effects, manager checks and the verifier response. It derives allocator bounds and proves the exact verifier target and ABI input for a represented reusable issuer and matching target epoch. Lean checks the profile code hashes and proves storage preservation for the 20 read-only methods. For the pinned leanSphincs-f pair, the [adapter proof](../formal/flat-owner/implementation/retire/README.md#what-the-reusable-verifier-proves) derives reference acceptance under explicit code and dispatch premises. The [constructor proof](../formal/flat-owner/implementation/construction/README.md) establishes initialization and the [edit proof](../formal/flat-owner/implementation/edit/README.md) covers enrollment writes. The [verification record](../docs/flat-release-evidence.md) lists assumptions and release gaps.

## Reproduce the candidate

Use the repository's pinned Foundry, app dependencies and WASM build tools. From the repository root, run these checks.

```sh
contracts/setup.sh
(cd contracts && forge build && forge test --offline --match-path 'test/{FlatDeployment,FlatPreflight,Production}.t.sol')
(cd app && npm ci && npm run wasm)
node contracts/script/flat-manifest.mjs
node formal/flat-owner/d6.mjs
```

[The manifest check](script/flat-manifest.mjs) recomputes every field from the compiled artifacts and a public test vector. Pass `--write` only when intentionally regenerating the checked-in candidate. The generator always disables release. A change to this file can change every predicted member address. Review the compiler and code changes and reconcile the clients before accepting new values.

[The deployment tests](test/FlatDeployment.t.sol) independently reconstruct the same inputs in Solidity. [The WASM test](../formal/flat-owner/d6.mjs) starts a loopback Anvil and deploys a real member and a Safe 1.4.1 proxy. The manager admits D6 and grants a scoped device the TX and ISSUE rights. The device enrolls a fresh tree. The test checks the typed approval against the owner and the Safe, records uses in a temporary file, exercises competing payments and rejects an outstanding payment after group retirement. It assumes one writer and an uninterrupted, complete log. The temporary file is a fixture and supplies no evidence about resistance to copying or rollback on a real device.

## Check the candidate on an isolated fork

[FlatPreflight](script/FlatPreflight.s.sol) has two read-only entry points. Both require the expected chain ID (1, 10 or 42161), the correct CREATE2 deployer and a local-only candidate with deployment and verification disabled on all three chains. Both compare the two shared verifier builds with the [existing production pins](production.json) and the verifier runtime files used by Lean. The flat implementation and adapter proofs have a [separate build check](../formal/flat-owner/implementation/README.md).

From `contracts/`, set `FORK_RPC` to an isolated local fork and `CHAIN_ID` to its expected chain ID.

```sh
forge script script/FlatPreflight.s.sol:FlatPreflight --offline \
  --rpc-url "$FORK_RPC" --sig 'preflight(uint256)' "$CHAIN_ID"
```

- `preflight` checks the salts, predicted addresses, runtime hashes, profile descriptors, member prefix and example address against the build. It accepts a missing shared contract only at an address with zero nonce. Conflicting code fails.
- `verifyShared` also requires all seven shared runtimes of the local candidate, including the optional original leanSphincs pair. Run the same command with `--sig 'verifyShared(uint256)'` on a populated fork. The member address is a prediction. No member needs to exist.

The [offline tests](test/FlatPreflight.t.sol) simulate empty, partial and populated deployments and reject altered pins and approval flags. Passing these checks leaves the [production release gates](../docs/production.md) in place. The supported profiles, client and relayer checks, and per-chain release evidence still need review.

## Deploy shared code on a disposable Anvil

Start a fresh local node with `anvil --host 127.0.0.1 --chain-id 31337`. In another shell run the following from the repository root. The command uses an unlocked local test account and submits transactions only to that node.

```sh
cd contracts
RPC=http://127.0.0.1:8545
SENDER=$(cast rpc --rpc-url "$RPC" eth_accounts | jq -r '.[0]')
forge script script/DeployFlatOwner.s.sol:DeployFlatOwner \
  --rpc-url "$RPC" --unlocked --sender "$SENDER" --broadcast --offline
```

[DeployFlatOwner](script/DeployFlatOwner.s.sol) accepts chain IDs 31337 and 31338. It requires the exact deterministic deployment proxy runtime, keeps the existing leanSPHINCS-f and D6 verifier addresses, and deploys the original leanSphincs verifier, three adapters and one FlatSafeOwner implementation. It checks every runtime hash even when contracts already exist. Repeating the command on a complete deployment sends no transactions. The implementation uses the constant `implementationMaterial` only to initialize its own unrelated storage. Never enroll the shared implementation as a member.

The optional `profiles.leanSphincsOriginal` entry pairs `LeanSphincsOriginalProfile` with the vendored `LeanSphincsAsm` built via IR. It accepts a 5,684-byte proof and uses the same root-then-public-seed key layout as leanSPHINCS-f. The deployment test checks this pair against an upstream known answer. Deploying the pair leaves all existing address predictions intact. Each member’s manager must explicitly admit the profile on each chain before installing a key for it.

## Predict a member

1. Obtain the initial manager's 32-byte leanSPHINCS-f material, the 16-byte public root followed by the 16-byte public seed. A nonzero value is mandatory. The constructor cannot establish possession. Never use the example key for a real account.
2. Concatenate `member.initCodePrefix` and that 32-byte material without any length word. The prefix contains the exact FlatMember creation code, implementation address and first verifier profile.
3. Compute the low 20 bytes of `keccak256(0xff || deployer || member.salt || keccak256(initCode))`. The inputs have lengths 1, 20, 32 and 32 bytes respectively. The manifest's `member.example` pins one public test vector.
4. Send `member.salt || initCode` to `deployer` on the local node. Compare the resulting 45-byte runtime hash with `member.runtimeKeccak256` and verify the shared code pins. Read the resulting proxy using the FlatSafeOwner ABI. At creation only the leanSPHINCS-f profile is active and row zero holds the manager with MANAGE and ROTATE.

Equal inputs produce the same member address on independent networks. Registration stamps and authorizations remain chain-specific. A previously deployed member can rotate or revoke the initial manager. Check live authority separately on each network before signing.
