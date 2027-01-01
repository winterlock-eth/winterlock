# Claims and their evidence

Use the [verification record](flat-release-evidence.md) to match each claim to the exact code, proof and assumptions. For a deployment on Ethereum, compare the code at each address with the [reproducible build](../contracts/FLAT-DEPLOYMENT.md) and check the [release record](production.md) for that chain.

The [previous evidence record](https://github.com/winterlock-eth/winterlock/blob/1e34ae447647ae3039ff40348254b25f5e452d49/docs/claims.md) applies to earlier software. Use the source and proofs at the matching revision when investigating a previous release.

## What counts as evidence

- A bytecode theorem is about particular bytes in Jaune’s EVM semantics, on the forks and under the assumptions in its statement. A proof of what follows from success does not establish that the call succeeds.
- A model theorem concerns the rules in that model. A connection to executable code needs its own argument. Aeneas proofs of translated Rust functions stop at the translated interface.
- A fixture demonstrates the selected cases. A bounded search tests a model within the chosen bounds. Neither establishes an invariant for arbitrary executions.
- The bytecode proofs use Blanc with one [patch](../formal/patches/README.md). It adds the EXTCODECOPY opcode to Blanc's lifter and checker with one stack rule, which Lean's kernel checks against Blanc's EVM semantics. The patch adds no sorry and no axiom. The flat proofs are the first here to rely on Jaune's existing EXTCODECOPY semantics.
- The forks are Ethereum's: Prague, Osaka, BPO1 and BPO2. On Arbitrum One and Base the bytecode results apply only as far as those chains run the EVM rules of a covered fork, with the same instructions, gas costs, precompiles and block.timestamp semantics. Nothing here proves that they do.
- The member's constructor accepts the implementation by its code hash. No Lean theorem computes that hash from the proved bytes. Scripts link them: [check-proxy.py](../formal/flat-owner/check-proxy.py) compares the hash in the creation code with the Keccak-256 of the compiled runtime, and the runtime with the proved bytes.

## The member and its implementation

### Creation and forwarding

**The contract changed on 29 December 2026 ([D18](decisions.md)), and the proofs do not cover that version yet.** The bytecode proofs concern FlatSafeOwner at contract commit `05870c16`: 19,629 runtime bytes with Keccak-256 `0xb521fdbe7201a7e1dea455e3d255cec0d525a1d7a237cf6484cb1baa2e4f546c`. The [proof summary](../formal/flat-owner/README.md#what-is-proved-for-runtime-05870c16) lists the folders and their result counts. The [constructor proof](../formal/flat-owner/implementation/construction/README.md) checks installation from a valid creation image. A member's runtime is 77 bytes: the 45-byte proxy followed by the initial key. The [proxy proof](../formal/flat-owner/proxy/README.md) follows the proxy through delegation and a normal return or explicit revert. It preserves member context. Check the actual implementation target, code, available gas, depth and storage separation on each network.

The [refinement theorem](../formal/flat-owner/implementation/refinement/README.md) ties successful implementation calls to represented changes, counted approvals or storage-preserving reads. `All.refines` and `All.member_refines` cover implementation and proxy entry. They assume calldata shorter than 2^256 bytes, which every real frame satisfies. The relation covers selected lookups. A new observation can require additional premises. [Getter results](../formal/flat-owner/implementation/views/README.md) distinguish returned values from the existence of successful calls.

### Authorization and changing schemes

A manager can change other credentials and verifier profiles. The [authority table](../formal/flat-owner/FREEZE.md) gives the rights and their combinations. `Agile.retired` rules out restoring a retired profile. A remaining manager is a structural property. The contract cannot establish that its secret remains available.

- [Edits](../formal/flat-owner/implementation/edit/README.md), [configuration](../formal/flat-owner/implementation/configure/README.md), [group retirement](../formal/flat-owner/implementation/retire/README.md) and [reset](../formal/flat-owner/implementation/reset/README.md) identify authorization and storage conditions for each operation.
- [Signed history](../formal/flat-owner/implementation/history/README.md) traces a live key back to the initial trust anchor. `Signed.initial`, `Signed.advance` and `keys_valid` require consistent represented history across calls. Concrete historical management signatures use the pinned leanSphincs-f profile. `Signed.advance` takes `Signed.Management` as a premise: at each management check (grant, possession, release and acceptance) the code that answers is the leanSphincs-f verifier. The proof does not derive this from storage. So the signed-history results do not cover a history with a management step by an original leanSPHINCS (code 2) or D6 key. That includes every member migrated to another scheme.
- [Manager migration](../formal/flat-owner/implementation/migration/README.md) composes admission, self-rotation with successor acceptance and retirement of the original profile. `member_migrate` constructs the three proxy executions with signed frames, consistent storage, available code, verifier answers and sufficient gas. These premises must be established separately on each chain.

### Safe approvals

[Signature checks](../formal/flat-owner/implementation/signature/README.md) bind the approval to the account, chain, live registration and requested digest. A reusable key can approve a message only with the corresponding right. A one-time tree can approve only transactions in its account and nonce range.

`Sign.tx_valid_d6` connects a counted D6 signature to the enrolled tree and reference root. `Sign.valid_lsf` covers the reusable voter. The [reference proof](../formal/flat-owner/implementation/reference/README.md) requires the correct code and ordinary dispatch. It does not make an arbitrary caller a Safe. Check the actual account implementation and nonce behavior.

An optional [transaction guard](../formal/flat-owner/SOLIDITY.md#optional-transaction-guard) can constrain which registrations the account accepts. The guard is not part of the first launch. Its proofs were made for the previous runtime and are not checked for `05870c16`. The [event proofs](../formal/flat-owner/implementation/creation/README.md#replay-across-member-calls) connect creation and successful member calls to the selected journal. The consumer must still establish receipt completeness, ordering, finality and the binding conditions in `Flat/External/Stamp.lean`.

For the previous runtime, the [local guard fixtures](../formal/flat-owner/guard/README.md) showed that a successful hook checks the live row and evidence of each counted contract signature, under the [Safe assumptions](../formal/flat-owner/implementation/guard/BUNDLE.md): dispatch and call order, the shared signature bytes, threshold, nonce, code and state continuity. Those proofs covered the ordinary transaction path only. They must be redone before the guard is used with this owner.

### Execution and gas

[Forward execution](../formal/flat-owner/implementation/liveness/README.md) constructs successful runs from valid inputs, explicit gas bounds and external answers. It covers the four mutations, both signature methods, all 19 getters and the member constructor. Each run is the only possible result from its entry. The bounds apply at frame entry: the implementation's for the methods, the creation frame's for the constructor. [Calls through the member](../formal/flat-owner/implementation/member/README.md) relays all four mutations, both signature methods and all 19 getters through the member's 77-byte code (45 bytes that forward to the implementation, then the key): `Live.Member.retire_succeeds`, `catalog_succeeds`, `update_succeeds`, `recover_succeeds`, `succeedsVoting` and the getters under `Live.Member`. It adds a clean exit and states the proxy's overhead (`memberGas`: the calldata copy, access to the implementation, the EIP-150 withholding and the copy of the answer back). A mutation's member run ends in the implementation run's world state and appends its logs. The verifier and caller answers, and the mutations' readiness premises and effects, are stated on the delegated frame. Transaction inclusion and fees are separate.

- The constructor needs 57,287 gas at creation frame entry (`Member.build_install`). The bound holds on Prague, Osaka, BPO1 and BPO2, the forks Blanc's semantics cover. It says nothing about Glamsterdam, whose state pricing makes creation far more expensive.
- `retire_succeeds`, `Catalog.succeeds`, `Update.succeeds` and `Recover.succeeds` take each signer's walk of `_verify` (`VerifyWalk`) as a premise. `VerifyWalk.lsf`, `VerifyWalk.original`, `VerifyWalk.d6` and `VerifyWalk.table` supply it for the built-in leanSPHINCS-f, the original leanSPHINCS, the built-in D6 and a configured table profile, each with the verifier's or adapter's answer as a premise.
- `Vote.succeedsVoting` covers a signer whose key's `_verify` returns: a built-in leanSPHINCS-f or D6 key, an original leanSPHINCS key, or a key in a configured table profile, with the verifier's or adapter's answer as a premise. `Vote.succeeds` covers the built-in leanSPHINCS-f. `Vote.succeedsD6` covers a transaction signed with the built-in D6 key in its nonce window, with the pinned D6 verifier's answer (`RootAnswer`) as a premise. `Vote.d6_succeeds` derives that answer from the WOTS verifier proofs. It needs the reference D6 verifier's acceptance of the signature and the verified runtime at the pinned address. A transaction needs the Safe's `nonce()` answer. The legacy `isValidSignature(bytes,bytes)` also needs the caller's `VERSION()` answer (`VersionAnswer`): within 100,000 gas, one ABI-encoded string of at most 32 bytes that does not start with `0.`, `1.0.`, `1.1.`, `1.2.` or `1.3.`. An empty string passes.
- A reset to a successor whose profile is configured, not built in, is not proved to succeed. `Recover.Prepared` requires the successor's profile to be built in, because the final manager check after the install is proved for built-in profiles only.
- `Update.succeeds` takes `SurvivorAfter`: after the writes of either branch, the named survivor is still a manager. `Rotation.prepare` discharges it for a self-rotation. `SurvivorAfter.other` discharges it for a survivor other than the target row: one that is a manager at entry and whose reads (`SurvivorReads`) lie apart from the edit's writes. For a survivor that is the target row of an edit signed by another row, the caller must show it.

`WotsEvm.returns` and `LsfEvm.returns` relate successful verifier calls to the reference functions. `WotsEvm.succeeds` and `LsfEvm.succeeds` prove the forward direction under their own input and gas conditions. For the [built-in leanSphincs-f verifier and the two pinned adapter and verifier pairs](../formal/flat-owner/implementation/adapters/README.md), reference acceptance supplies the positive answers under the stated input, code, call depth and gas conditions. In this version that covers retirement, configure, edit (with a reusable new key's possession proof) and reset with a leanSphincs-f key on either path (built in, or a configured profile with the `LeanSphincsProfile` adapter whose presence is a premise; a reset's successor accepts on the built-in path), both Safe approval methods with a leanSphincs-f key on either path (`lsf_vote_succeeds`, `lsf_table_vote_succeeds`), and Safe transactions signed with a built-in D6 key (`Vote.d6_succeeds`) or a D6 key in a configured profile with the `D6Profile` adapter (`d6_table_vote_succeeds`). For the other methods, `d6_verifies` supplies a built-in D6 key's verify facts (`D6Verifies`, the verifier's answer included) from the reference acceptance in the same way, but no corollary states it yet. The [callee theorem](../formal/owner-evm/OwnerEvm/Callee.lean) connects a STATICCALL answer to its child execution. Additional profiles need their own arguments.

## Signing and recovery

The [one-time signing analysis](../formal/flat-owner/SIGNING.md) separates two questions. The [reviewed Safe versions](../formal/flat-owner/implementation/guard/BUNDLE.md#reviewed-safe-releases) use the old nonce in the transaction digest and advance it before checking signatures. Reverting the outer call rolls that change back. A device can already have disclosed a signature during simulation, before any execution or public queue entry.

- `Built.oneHash` and `Built.twoVersions` describe one signing log. `Vectors.vectors_pass` checks the shared cases in `core/tests/vectors/keylog.json`.
- `OneTime.decide_spec`, `OneTime.read_spec` and `OneTime.new_spec` check the translated Rust rules in `device/src/onetime.rs`. `OneTime.safe` and `OneTime.two_per_nonce` give the limits in a run of one tree. `KeylogRule.pickSlot_eq` connects the abstract picker to these rules on the same log.
- `Coverage.no_reuse` requires visibility of all relevant disclosures. `Coverage.missed` identifies what must be missing if two different digests use one leaf. These results cannot establish exclusive storage on a physical device.
- The [nonce recovery model](../formal/recovery/README.md) requires enough distinct owners prepared to approve the same cancellation, fair delivery and execution. Another payment can advance the nonce first.

Persist and read back a reservation before releasing a signature. Never restore one-time trees. After suspected copying or loss of history, retire the group on every chain and issue fresh keys. The same address on another network may have different active credentials.

## Security levels

No theorem here establishes a security level. These are the sizes the current candidate is built with.

| Part | Built with | Bits |
|---|---|---:|
| One-time WOTS trees (D6 profile) | Keccak-256 truncated to 24 bytes | 192 |
| Reusable keys (leanSphincs-f profile) | Keccak-256 truncated to 16 bytes | 128 |
| A manager key derived from recovery words | 12 words of entropy | 128 |

A manager can replace every other credential, so its key and its recovery words bound the member. Treat the current candidate as built for 128 bits.

Ethereum's proposed long-term level is 160 bits ([proposal of 14 December 2026](https://ethereum-magicians.org/t/why-160-bits-should-be-ethereums-long-term-security-level/30775)). [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) moved to 20-byte hashes that day and is still under audit. The one-time trees are above that level. The reusable keys and a 12-word phrase are below it. Reaching it needs a reusable profile with 20-byte hashes ([#179](https://github.com/winterlock-eth/winterlock/issues/179)) and recovery words with at least 160 bits of entropy ([#212](https://github.com/winterlock-eth/winterlock/issues/212)). `LeanSphincs160Profile` is an [experimental adapter](../contracts/FLAT-DEPLOYMENT.md#experimental-profile-for-ethereums-leansphincs-verifier) for that repository's standalone verifier. It is tested, not proved, and outside the candidate: a manager would admit it as a stored profile. Its two contracts are [listed](../contracts/FLAT-DEPLOYMENT.md#the-listing-of-the-experimental-profile) with salts and predicted addresses in a file of their own. The listing approves no deployment. On Sepolia this project deployed the adapter for a test run ([record](../contracts/FLAT-DEPLOYMENT.md#the-testnet-record-of-the-experimental-profile)); the verifier there was created by another sender.

## Tests and deployment

`test_manifest_matches_compiler_and_predictions` and `test_candidate_cannot_claim_approval` check the deployment manifest. `test_rehearseDeployment` covers deployment, repeat execution, a scheme change, stale approvals and payments in disposable state. Record separate results for pinned forks. A fixture cannot verify public code, fees, client or relayer configuration, or finality.

Follow the [production checklist](production.md) and [repository checks](../README.md#build-and-test). Check the manifest’s runtime hashes against independent nodes before claiming a deployed match. The existing testnet checks for the two shared verifiers say nothing about a deployment of the new owner.

## What nothing covers yet

The bytecode proofs leave these items open for runtime `05870c16`:

- A reset to a successor whose profile is configured, not built in, is not proved to succeed.
- An edit whose survivor is the target row itself, signed by another row, needs the caller to show that the survivor is still a manager after the writes (`SurvivorAfter`). `Rotation.prepare` covers a self-rotation and `SurvivorAfter.other` a survivor that is another manager.
- `Reset.reset_lsf` is still stated in model terms: the issuer's key material and the model digest, not the stored key and the compiled digest as `Config.configure_lsf` is.
- The genesis row's dated root includes the creation time. Its nonzero fact is a premise for each member (see the hash assumptions below).
- The constructor bound of 57,287 gas at creation frame entry covers Prague, Osaka, BPO1 and BPO2. It does not cover Glamsterdam. No gas bound covers Glamsterdam.
- The transaction guard is not checked for this runtime.
- `Reach.member` follows a member from one call to the next. It takes these as premises, and no theorem proves them: `Signed.Management` (at each management check the leanSphincs-f verifier's code answers, so no management step by a code-2 or D6 key); generations' `FutureLayout`, `Protect` and `Reset.Layout` (the slots a call writes lie apart from the rows, profiles and future group heads it reads); and calldata shorter than 2^256 bytes.
- The signed-history results do not cover a member migrated to another scheme.
- On the legacy `isValidSignature(bytes,bytes)`, the caller must answer `VERSION()` as `VersionAnswer` states.
- The Arbitrum One and Base EVMs are not modelled. The results hold there only if those chains follow the covered Ethereum fork rules.

Hash assumptions. The forward results assume that some Keccak outputs are nonzero. Each is the negation of a `require(result != 0)` in Registration, so a call whose value is zero reverts; for one value the chance is about 2^-256. No safety result uses them.

- `GenesisHashes` is proved, not assumed, at every later call on a created member that runs in the member's own domain with its code unchanged (`Installed.genesisHashes`): the genesis fact hash is a nonzero constant (`fact_nonzero`), and the genesis stamp is the one the creation checked. `Installed.genesisOf` gives `GenesisOf` under the same premises.
- The genesis row's dated root includes the creation time. Its nonzero fact stays a premise of edit, reset, migration and the `historyRoot` getter (`history`, `HistoryHashes`).
- Per call: an edit's grant and possession facts, new stamp and dated root (`Update.Enrollment`, `Update.Possession`); a reset's release and acceptance facts, new stamp and dated root (`Recover.Common`); the same for each migration step (`Rotation`); the constructor's stamp (`Ready.root`).

Other hash assumptions:

- `BuiltinNamed` (configure, and through it the refinement): a proposed descriptor for a built-in ID is that built-in profile. `Config.builtin_collision` shows that a call violating it exhibits a Keccak-256 collision between two different full descriptor encodings.
- `BlankUnique`: no second preimage of the blank key's hash, which ruling out self-deletion needs.
- Where code is identified by its hash, results conclude the verified code or an explicit `KeccakCollision`.

A proof of correct verifier execution assumes its specification and hash primitives. No theorem here establishes cryptographic hardness, equivalence of the EVM semantics to every client, trustworthy device displays or reliable flash storage. Review the selected builds, firmware, signer budgets, network assumptions, relayer availability, recovery credentials and each account’s actual guards. Check what happens if a key is registered more than once, the RPC is wrong or one network misses a revocation.

## Security history

The [failed-write advisories for the previous signer](https://github.com/winterlock-eth/winterlock/security/advisories/GHSA-vj3m-6qrh-548w) and [board flash log](https://github.com/winterlock-eth/winterlock/security/advisories/GHSA-hjvr-3764-ppgv) motivate interruption tests. Keep the [verifier limitations](../formal/wots/README.md) in view when selecting parameters. [Report problems privately](../SECURITY.md).
