# Flat owner implementation

A Safe can swap its old owner for a new Winterlock member, then keep the member address through key and algorithm rotation. A strict transaction guard can authenticate the actual grant path with one hash per installation. The same owner can serve another Safe that requires no historical evidence.

Use the [deployment checks](../../contracts/FLAT-DEPLOYMENT.md) to reproduce the implementation and the [browser wallet](../../app/README.md#flat-owner-on-local-anvil) to check a payment. See the [release checklist](../../docs/production.md) for network and audit status.

[Frame transaction compatibility](FRAMES.md) covers future HASCLAIM verification for Safe approvals, the native key format and the separate frame sender role.

**Changed on 29 December 2026 ([D18](../../docs/decisions.md)).** The owner emits the two signer events of the draft EIP-8571, answers signature checks that do not come from the Safe, and builds in leanSPHINCS:160-v1. This page describes that code. **The bytecode proofs do not cover it yet:** they cover the runtime named in the next paragraph.

**Changed on 15 December 2026.** Management statements now carry a signed deadline, dated history commits the block timestamp, the three shipped profiles are served from code, FlatMember checks the implementation against a constant hash, and a member's genesis state is computed rather than stored. The bytecode proofs in this folder cover that version: FlatSafeOwner at contract commit `05870c16`, 19,629 runtime bytes ([what is proved](README.md#what-is-proved-for-runtime-05870c16)). The [local measurements](#local-measurements) below still describe the previous runtime (14,772 bytes, main `b1ff21be`). See [decisions](../../docs/decisions.md).

[Social recovery](SOCIAL.md) is optional. The owner exposes one exclusive reset permission. An external verifier can represent multiple guardians. The owner keeps no guardian list, timer or veto state.

## Files and responsibilities

| File | Responsibility |
|---|---|
| [FlatOwner](../../contracts/src/flat/FlatOwner.sol) | Credentials, limited delegation, group retirement, atomic reset, admission and permanent retirement of verifier profiles |
| [Registration](../../contracts/src/flat/Registration.sol) | Role and profile facts, linked registration stamp and dated history commitment |
| [Profiles](../../contracts/src/flat/Profiles.sol) | Fixed verifier interface, code checks, leanSPHINCS-f, original leanSPHINCS and WOTS D6 |
| [LeanSphincs160Profile](../../contracts/src/flat/LeanSphincs160Profile.sol) | Experimental adapter for [Ethereum's standalone leanSPHINCS verifier](../../contracts/FLAT-DEPLOYMENT.md#experimental-profile-for-ethereums-leansphincs-verifier), 20-byte set. Tested, not proved: no result in this folder covers it. Outside the candidate manifest, [listed in a file of its own](../../contracts/FLAT-DEPLOYMENT.md#the-listing-of-the-experimental-profile) that approves no deployment |
| [FlatSafeOwner](../../contracts/src/flat/FlatSafeOwner.sol) | Safe transaction and message preimages, caller binding and both validation selectors |
| [FlatMember](../../contracts/src/flat/FlatMember.sol) | Optional shared code with a separate address and storage per member |
| [FlatTransactionGuard](../../contracts/src/flat/FlatTransactionGuard.sol) | Optional Safe transaction policy with a role and profile allowlist and a bounded history check |

## Deployment and identity

Deploy the stateless verifiers and their adapters at their pinned addresses, then one FlatSafeOwner per network as the shared implementation. It takes no constructor arguments, has no genesis and no manager, and its own storage has no authority over members. Choose the initial manager's public material with care. Creation checks structure and code presence. It assumes possession of the bootstrap key. A bad choice could permanently strand the identity.

A member is created by FlatMember with the implementation's address and the manager's 32-byte public key. FlatMember verifies the implementation's code hash against the constant `FLAT_SAFE_OWNER_RUNTIME` (a test checks it equals the hash of the compiled FlatSafeOwner runtime), checks that the built-in leanSPHINCS-f profile is present, stores one word (the creation time and a count of one row) and emits the bootstrap events. It returns 77 bytes: a fixed [ERC-1167 proxy](https://eips.ethereum.org/EIPS/eip-1167) followed by the manager's key. There is no public initialization step or upgrade function. Interact with a deployed member using the FlatSafeOwner ABI. The generic Solidity compiler size report for FlatMember does not reflect that assembly return.

**Genesis is computed, not stored.** Until a write changes them, era 1's plan hash, group 0's head, row 0 and row 0's history root are computed from the key at the end of the member's code and the stored creation time, with the same formulas creation used to store them. The first write that needs one of them stores it: a write in group 0 stores the group head, a write or deletion of row 0 stores row 0 (a flag then stops the genesis row from coming back), and a reset stores the new plan. Code that is not 77 bytes long, including the implementation's own, has no genesis key. Storage whose creation time is zero has no genesis.

With [CREATE2](https://eips.ethereum.org/EIPS/eip-1014), match deployer, salt and the complete creation code including constructor arguments across networks. Pin compiler settings, adapter and implementation addresses. The initial storage and signatures also bind the local chain. A new network must independently apply subsequent changes. Changing an existing Safe owner requires authorization from the Safe. Never point an existing proxy at a different implementation or reuse its storage layout.

## State and invariants

* A row address is a uint128 with the group in its high 64 bits and a local number in its low 64 bits. Row zero starts as manager with self-rotation. Later rows have no intrinsic privileges.
* Each key stores a profile ID, public material or commitment, account scope, start, tree height and rights. Scope zero permits all accounts on this chain. Bits 1, 2, 4, 8 and 16 permit management, self-rotation, issuing payment trees, transactions and messages respectively. Bit 32 (RECOVER) is valid only by itself, on a global reusable credential. It authorizes release of an atomic reset and cannot serve as a manager witness. The implementation excludes empty rights and zero material.
* A manager is a global reusable credential. A self-edit requires rotation rights and preserves scope and rights. A device with transaction and issuance rights can fill an empty sibling with a transaction-only tree scoped to one permitted Safe. Only a manager in a different row may remove a row. A zero key encoding removes it. Reusable grants require an independent possession proof.
* **Retire the group to revoke a lost device and all its trees.** Replacing or removing just the device leaves existing sibling trees usable. A manager outside the group retires the entire epoch, even if other rows were installed after the retirement was signed.
* A row is stored in four words when its profile is built in: material, stamp, the key's small fields with a one-byte profile code, and packed era and epoch. A fifth word holds the profile ID of any other profile. Each installed row also has one dated root. The per-group header has two words. One edit changes one header and at most one row. Counters are checked uint64 values. The two counts of live rows are the exception: they wrap, so that a wrong one could never stop a call. The last write number is committed into the stamp. No global edit counter or stored ancestry list is needed.
* Every management statement (configuration, edit and its possession proof, group retirement, reset release and reset acceptance) signs a deadline: the last block timestamp at which it may land. Each signature travels with its deadline as `Signed(deadline, proof)`. A later block reverts with `Expired`. On Arbitrum a block may carry a time up to 24 hours early, and a transaction forced in through the delayed inbox keeps the time it entered, so a statement can land up to about a day after its deadline. A reset's release and acceptance carry separate deadlines, so a release prepared in advance can outlive the successor's consent. Safe approvals have no deadline; the Safe nonce bounds them.
* Configuration and edits must supply a surviving manager row as an unsigned lookup hint. A manager or a RECOVER credential can release a reset. It requires an era increase of 1 through `2^32` inclusive, the releasing credential's current group head, a different successor key and signatures from both parties. The new era invalidates all prior rows and admissions except the newly installed manager profile. Permanent bans survive. The release includes the releasing registration stamp and the prior plan. Other groups can change while a release is pending and still be wiped out.
* An admission commits to exactly one adapter, zero or one external verifier, their runtime hashes, parameters and a key class. Every use checks the runtime identities (for a built-in profile, only the verifier's, as below). A profile must be reviewed for semantics, dependencies, supported key formats and class. A code hash cannot establish the behavior of an arbitrary adapter or mutable proxy. Code that is an EIP-7702 delegation (it begins with 0xef) is refused as adapter or verifier: a delegated account runs its target's code with its own storage, and either can change while the delegation's hash stays the same. Verification uses a bounded static call with up to 3 million gas, at most 32,768 proof bytes and exactly one return word equal to one. A built-in profile's verifier answers with exactly one word: one (leanSPHINCS-f, leanSPHINCS:160-v1) or the tree root (D6). These limits constrain future schemes. Key material beyond one word must be committed to and opened through a reviewed adapter.
* Three profiles are built in: leanSPHINCS-f, Ethereum's leanSPHINCS:160-v1 (experimental) and WOTS D6, each with its adapter and verifier at their deterministic addresses (`Profiles.LEAN_SPHINCS_F`, `LEAN_SPHINCS_160`, `D6`). The original leanSPHINCS is an ordinary profile: a manager admits it with its adapter. They are served from constants, and the profile table never stores them. Admission and retirement apply to them as to any other profile. The owner does a built-in adapter's checks itself (`Profiles.checkBuiltin`) and calls the pinned verifier directly, with the same 3 million gas bound, so a built-in profile needs only its verifier's pinned runtime. Its adapter is never called and need not exist. A test compares both ways of checking on valid, altered and random inputs. Admission and retirement of a profile share one storage word. The genesis profile and leanSPHINCS:160-v1 are admitted in era 1 without a stored word. After a reset the new manager admits leanSPHINCS:160-v1 again before a key of it can be installed.

## Wire format v1

All H expressions below mean Keccak-256 over standard ABI words, with tuples in declaration order. A quoted label inside H denotes the Keccak-256 of its UTF-8 bytes. All structures are static. The [independent viem implementation](wire.mjs) reconstructs the principal digests with word padding alone.

~~~text
profile = H("Winterlock.profile.v1", adapter, runtime, dependency, dependencyRuntime, parameters, oneTime)
planHash = H(era, managerRow, managerProfile, managerMaterial)
domain = H("Winterlock.flat.v1", chainId, memberAddress, planHash)
statement = H(domain, operation, signerRow, liveSignerStamp, body)
~~~

The initial plan uses era 1 and row 0. Sign the digest directly. The contract supplies read-only digest helpers for the current snapshot. A device must independently check the intended fields and domain before signing.

| Operation number | Body |
|---|---|
| 0 configure | H(profile ID, enable, deadline) |
| 1 edit, 2 possession | H(target row, target group head before writing, next key, deadline) |
| 3 retire group | H(group, current epoch, deadline) |
| 4 release, 5 accept reset | H(releasing group head, next plan, deadline) |
| 6 approve | H(row, account, Safe digest, message flag, nonce, which) |

A head is (digest, epoch, writes). The empty digest and write count start at zero. Increment writes after hashing each edit. Preserve the actual group head independently of the stamp in the row.

~~~text
newDigest = H("Winterlock.write.v1", oldDigest, epoch, oldWrites, row, nextKey)
context = H(domain, row, newDigest, epoch, oldWrites + 1)
fact = H("Winterlock.fact.v1", role, profile)
stamp = H("Winterlock.registration.v1", prior, context, authorityFact, acceptanceFact)
historyRoot = H("Winterlock.history.v3", priorRoot, stamp, block.timestamp)
~~~

Roles in order from zero are bootstrap, grant, possession, release, acceptance, transaction and message. Only bootstrap has a zero predecessor. Use the issuer's pre-edit stamp, including for self-rotation and reset. Bootstrap and one-time tree grants have no second fact. The owner emits Installed with the new and previous stamps indexed. Its four data words are context, authority, acceptance and the execution time (block timestamp). The first three reconstruct the signed registration stamp. The fourth binds that stamp into the [dated history](HISTORY.md) of the issuer, starting from a zero root at bootstrap. Each step uses the issuer's previous root, including on self-rotation and reset. Signing and lost-receipt reconciliation can still predict the stamp before inclusion. A root by itself cannot recover missing evidence.

### Events for a wallet that looks for its accounts

The owner emits `SignerAdded(address indexed account, bytes32 indexed id, address indexed authenticator, bytes12 config)` for each row it writes, and `SignerRemoved` with the same fields for a live row that an edit deletes or overwrites. Names, types and indices are those of the draft [EIP-8571](https://eips.ethereum.org/EIPS/eip-8571). `account` is the member, `id` the key's material, `authenticator` the key type and `config` the rights as a number. For a built-in profile `authenticator` is its adapter. For any other profile it is the last 20 bytes of the profile ID, which is no contract. For leanSPHINCS:160-v1 the material is the Keccak-256 hash of the 40-byte public key, as in that draft's example.

* `config` is never zero here. In the draft zero means a key that may do anything alone, and no key of a member can.
* The events are search hints and prove nothing. A reset and a group retirement end rows without an event for each, one key can sit in several rows, and any contract can emit the same events.
* **First check the address, not only the code.** Code does not show which constructor made it: a stranger can put the exact 77 bytes of a member, with your public key in them, over storage of their own, such as a hidden second manager. Take the last 32 bytes of the code as the genesis key, compute the CREATE2 address of a member with that key ([how](../../contracts/FLAT-DEPLOYMENT.md)) and require that it is this address. This also holds after the manager's key was replaced.
* **Then read the live state.** `rowAt` gives the key, its profile and its rights. `active(profile)` must be true: retiring a key type ends the use of its rows and `rowAt` still shows them. Read every other live row too, and compare their number with `rowCount()` at the same block. If the count is higher, the member has a key that the wallet does not know: warn the user. The count includes one-time trees and rows of retired key types.
* **An equal count says only that there is no further row.** Count only known rows that `rowAt` returns at that block, and compare each one's profile, material, scope and rights with what the wallet expects: whoever holds a manager's key can also replace a known one. Check again after a change of words has landed, because a row in another group that was added just before it stays.
* **Then check the Safe.** A genuine member says nothing about a Safe that names it as an owner. Anyone can create a member with your public key, or add yours to a Safe of their own. Before a wallet shows a Safe as the user's own it checks all owners, the threshold, modules, guard, fallback handler and singleton.
* **Search by `id` and by the adapter of the key type.** In a member that passed the address check, an event with the adapter of leanSPHINCS-f or leanSPHINCS:160-v1 means that the key signed its own installation (operation 2 or 5) for that member and chain, so another person cannot list your key that way. The genesis key is the one exception, and it is then the member's only key. A one-time key (D6) signs nothing at its installation. A type that a manager admitted may accept anything.

### Safe integration

The envelope names the Safe, and both entry points recompute the expected typed digest under that Safe's address and the chain. **When the named Safe asks,** the answer is only for the nonce it is executing. **A caller without code,** which is a read from outside the chain or a contract in its constructor, learns whether a live key approved this transaction or message of this Safe. Safe's Transaction Service asks that way before it stores a confirmation. **Every other contract is refused.** A contract wallet that is an owner of the same Safe and passes the question on to this member would otherwise turn one vote into two.

The bytes overload used by Safe 1.4.1 requires the 66-byte EIP-712 preimage. It asks the named Safe's `VERSION()`, also when the question comes from outside: an answer starting with 0., 1.0., 1.1., 1.2. or 1.3., or no short string at all, is refused. Safe 1.3.0 also uses that entry point, but its message handler passes a message's raw bytes and it never checks that the bytes hash to the digest, so a transaction approval would pass there as a message signature. The check costs 1,418 gas per payment on Safe 1.4.1. Safe 1.5.0 supplies the hash. Validation is read-only as required by [ERC-1271](https://eips.ethereum.org/EIPS/eip-1271).

| Purpose | Signature envelope in order |
|---|---|
| SafeTx | row, kind, Safe, ten SafeTx words with hashed data, proof byte length, raw proof, optional external evidence |
| SafeMessage | row, 2, Safe, Keccak-256 of message bytes, proof byte length, raw proof |

Each header field occupies 32 bytes. Proofs and trailing evidence have no extra padding. The evidence has no influence on the owner verdict. A reusable transaction uses kind 0. A message uses nonce and which equal to zero inside the signed vote. Trees are excluded from messages. For the named Safe the transaction path checks the incremented Safe nonce against the embedded transaction nonce plus one, so that Safe gets no answer before the execution, and none once its next transaction has run. A caller without code gets one for any nonce, also for a transaction that was replaced: whether it can still run is the Safe's state. Use full Safe execution simulation to know that.

The D6 key commitment is H("Winterlock.D6.key.v1", root, seed), with a 24-byte root right-padded to 32 bytes and a uint128 public seed. A proof opens those two words then supplies 1,176 signature bytes and 24 bytes per level. Heights range from 1 through 64. Kinds 0 and 1 choose the leaf at 2 × (nonce − start) + kind. A height h covers 2^(h−1) consecutive nonces. The owner verifies the typed approval digest. The device must reserve a leaf durably before disclosure and use a fresh independent instance per enrollment. See [the signing assumptions](SIGNING.md) and [ERC-8499](https://eips.ethereum.org/EIPS/eip-8499#stateful-keys). The new contract binds the seed supplied by the device. It cannot prove freshness, prevent a signer copy from releasing two signatures or recognize a malicious contract impersonating Safe nonce behavior.

**What a wallet has to respect.** Safe 1.3.0 and older cannot pay through a member: check `VERSION()` before a member becomes an owner, because the swap itself succeeds and then locks the Safe. Safe's ERC-4337 module asks for another hash, which no member approves. Payments go through `execTransaction`. Do not put a management call and a payment that repays a fee into one Safe batch: a stranger can send the management call alone first, and the batch then fails after its nonce is used.

### Optional transaction guard

Pin the hash of the 45-byte member proxy, which includes the fixed implementation address. A counted owner must have 77 bytes of code beginning with that proxy, so members with different keys all qualify. **Verify deployments at enrollment:** the guard sees only code, so check each member's address against its genesis key as described above. Each guard accepts members of one implementation. Both modes require a live row and an allowed role-5 transaction fact.

* With a zero link cap the guard requires empty evidence and skips the history getter.
* With a positive cap up to 256, append at least one link, oldest first, up to the configured cap. Each 128-byte link is the data portion of an `Installed` event, with context, authority fact, acceptance fact and installation time. Recompute the registration stamp and history root from zero. The terminal root must match the owner's `historyRoot(row)` for that same live row. For advisory `preview(profile, root, evidence)`, obtain the profile and root at one chain snapshot.
* Each authority and each nonzero acceptance must be allowed. The Safe can also call `setCutoff(fact, exclusiveTime)`. A nonzero limit requires the link's installation time to be **strictly below** it. Times are block timestamps: on Arbitrum a block may carry a time up to 24 hours early, so set the limit that much before the intended date there. Zero removes the time restriction. The current transaction fact ignores historical cutoffs. The Safe must satisfy its existing policy to change permissions. A restrictive policy can lock out all signers.

The contract counts links, with up to two historical facts per link. The reference policy counts facts. A reference budget of twice the cap covers every valid opening. Refresh evidence after a reorg that changes an installation time. The signature stamp can stay identical while the root changes.

Both [Safe 1.4.1](https://github.com/safe-global/safe-smart-account/blob/v1.4.1/contracts/Safe.sol#L160-L183) and [Safe 1.5.0](https://github.com/safe-global/safe-smart-account/blob/v1.5.0/contracts/Safe.sol#L134-L157) check signatures before entering the guard. The guard accepts exactly the threshold number of contract signatures with contiguous dynamic payloads and canonical addresses. It rejects extra bytes, unsupported signer types and approved-hash votes. It reuses Safe's signature check, the same envelope parser and the live row, avoiding a second cryptographic verification. This relies on the same state and decoding across the validation and guard calls. The [compiled guard proofs](guard/README.md) check the hook parser against the Safe projection for two pinned images. Safe dispatch, signer membership and ordering remain assumptions tested with both releases.

**The guard covers ordinary transactions.** Module execution, message handlers, approved messages and the governance of alternative routes require independent controls. Mixed-owner Safes and other nonce protocols need their own integrations.

## Local measurements

Measured on the previous runtime and not yet repeated: Solidity 0.8.28 with the repository’s Prague settings produced a 14,772-byte direct owner (the proved implementation at `05870c16` has 19,629 bytes) and a 5,343-byte guard. The direct form no longer exists outside tests. The first three rows replay the same signed payment from fresh Forge snapshots. The proxy test uses its own key and payment. Each scenario uses a one-member Safe and a height-two test tree. Strict payments append three 128-byte links. The guard checks the live root on chain. It needs no separate receipt proof.

| Payment path | Safe 1.4.1 | Safe 1.5.0 |
|---|---:|---:|
| Direct, no guard | 214,962 | 213,525 |
| Direct, current profile | 237,183 | 235,740 |
| Direct, three links | 264,391 | 262,947 |
| Shared implementation, three links | 267,930 | 266,473 |

The values are gas used by the Safe execution call. They exclude transaction intrinsic gas. Reproduce from `contracts` with `forge test --offline --match-path test/flat/FlatSafe.t.sol -vv`. See [the guard comparison](guard/README.md#local-gas-comparison) for installation costs and the effect of dated history.

## Verification boundary

* [Leaf containment](CONTAINMENT.md) connects the flat approval rule to an ordinary Safe transaction. For fixed inputs a grant at one exact leaf can change one owner vote at its assigned nonce. The proof assumes independent verifier answers across registrations.
* [Stamp](Flat/External/Stamp.lean) reduces a wrong opening to a concrete collision or an ambiguous zero predecessor and establishes non-replay across fresh installations. [Update](Flat/External/Update.lean) proves that reading the prior stamp and hashing one step agrees with the full opening at every live approval of the modeled execution. The ghost map and event list are proof devices. The argument assumes the group digest assignment and the encoding of context and facts are faithful.
* The abstract model covers this page's code at `05870c16`: signed deadlines ([Deadline](Flat/Agile/Deadline.lean)), dated history by block time ([Dated](Flat/External/Dated.lean)), the computed genesis ([Genesis](Flat/Store/Genesis.lean)), built-in profiles and refusal of delegated code ([Builtin](Flat/Agile/Builtin.lean)) and the version gate ([Version](Flat/Safe/Version.lean)). See the [summary](README.md#the-contract-of-15-december-in-the-abstract-model). The bytecode results below cover the same runtime.
* [Owner tests](../../contracts/test/flat/FlatOwner.t.sol) compare 376 Solidity edit decisions with [Lean output](test/permissions.lean). They also cover stale approvals, scope, deletion, group retirement, verifier changes, reset and two simulated branches. The symbolic test adapter provides no security.
* [Recovery tests](../../contracts/test/flat/FlatRecovery.t.sol) use two real signatures from a three-key fixture to release a reset. The threshold is chosen by the test verifier. It does not constrain other profiles.
* [Safe tests](../../contracts/test/flat/FlatSafe.t.sol) use real verifiers and Safe releases. They include migration between two reusable algorithms, WOTS payment, message validation, proof substitution, exact retry, a policy change and a fixed proxy. [Threshold tests](../../contracts/test/flat/FlatThreshold.t.sol) use the symbolic adapter for two-member parser tests and recovery of one member while preserving the Safe threshold.
* [The wire check](wire.mjs) uses local Anvil nodes, the app's viem dependency, the Rust leanSPHINCS-f public test vector, real creation code and a separate symbolic owner for cross-chain grant and reset checks. It independently reconstructs the chain of stamps through a manager reset, guardian enrollment and recovery with a distinct release profile. No test credential is suitable for real funds.

The [proxy proof](proxy/Forward.lean) checks forwarding to the pinned implementation in the modeled EVM. The [deployment check](check-proxy.py) compares the runtime returned by the member constructor with the proved bytes: the 45-byte proxy followed by the 32-byte key. The [implementation proof](implementation/README.md) connects a clean delegated execution to the checked program for all 19,629 runtime bytes. It checks the dispatch of the 25 selectors and restricts external calls to STATICCALL. For [group retirement](implementation/retire/README.md), Lean derives the exact writes from successful execution. It proves live-row invalidation under local slot separation and preserves the [storage relation](storage/README.md) under explicit premises. The bytecode proof derives the manager checks and the exact positive verifier response. It derives allocator bounds from entry, follows the row memory layout and proves the canonical retirement digest with its signed deadline. Given a represented reusable issuer and agreement on the target epoch, it proves the verifier input: the pinned verifier of a built-in profile, or the configured adapter, receives the exact payload. Lean also derives profile code checks and the manager invariant for reachable model states. The [path proof](implementation/operations/README.md) covers storage preservation for the 21 selectors other than the four mutators and the order of checks and writes for the four mutators. For leanSphincs-f, the [adapter proof](implementation/retire/README.md#what-the-reusable-verifier-proves) connects retirement to reference verification under the exact runtime and dispatch premises. The [edit proof](implementation/edit/README.md) derives permission checks from live storage and proves the stored credential for non-deletion. It binds the grant and optional possession calls to their keys and canonical digests. The [leanSphincs-f result](implementation/edit/README.md#what-the-verifier-checked) applies separately to either role under its key, code and address premises. The [registration proof](implementation/edit/README.md#registration-and-live-lookup) derives the group update, stamp and tags. Under local slot separation the new row is live and unrelated lookups stay unchanged. The [final manager check](implementation/edit/README.md#survivor-and-deletion) covers both installation and deletion. Deletion clears the row and its dated root and excludes the deleted ID as survivor. Ruling out self-deletion requires a second-preimage premise for the blank tuple. The [edit refinement](implementation/edit/README.md#from-a-call-to-a-model-step) derives the model action, post-state representation and reference journal relation under explicit assumptions.

[Creation](implementation/creation/README.md) covers initialization from the member creation message and replay of the member's events. The [constructor proof](implementation/construction/README.md) shows that 57,287 gas at creation frame entry suffices on Prague, Osaka, BPO1 and BPO2. It says nothing about Glamsterdam. [Combined refinement](implementation/refinement/README.md) covers the four mutations and both signature methods, with [reference verifier results](implementation/reference/README.md) for leanSphincs-f and WOTS D6. [Forward proofs](implementation/liveness/README.md) construct successful executions of the four mutations, both signature methods and the 19 [getters](implementation/views/README.md) from input, gas and callee conditions. The [adapter proofs](implementation/adapters/README.md) derive the verifier's answer from reference acceptance for the built-in leanSphincs-f and D6 profiles and the two pinned adapter pairs. A reset to a successor in a configured profile is not proved to succeed. Other adapters, parsing and the guard remain open: the guard is not checked for this runtime.

The Rust and WASM signer implements the new domains and instance derivation. The [D6 exercise](d6.mjs) uses a temporary single-writer log. The [recovery exercise](recover.mjs) uses a separate reusable credential on two chains. Neither establishes durable storage on consumer devices. See the [replacement checklist](FREEZE.md#replacement-checklist).

The [receipt checks](receipts.mjs) independently encode the event topics and data expected from the fixtures. They compare every log, in order, at the member address. The D6 and recovery runs cover bootstrap, profile admission and retirement, reusable and tree grants, clearing and reinstallation, group retirement, manager self-rotation and reset. The final manager check can revert after a write. A mined transaction with an invalid survivor leaves the group head and row unchanged and has no receipt logs.

The fixtures replay selected 128-byte openings from receipts against the live stamp and history root. The D6 path also checks the guard's `preview` on a complete path and on missing, reordered and altered links. The guard is deployed separately for this check. These tests assume a trusted local node. A matching path does not prove that a remote log query is complete, that a block is final or that Safe counted these votes.

Run from the repository root with the repository's Lean, Forge, Anvil and app dependencies installed.

~~~sh
(cd formal/flat-owner && python3 check.py)
(cd contracts && forge build && forge test --isolate --match-path 'test/flat/*.t.sol' -vv)
(cd app && npm run wasm)
node contracts/script/flat-manifest.mjs
node formal/flat-owner/wire.mjs
node formal/flat-owner/d6.mjs
node formal/flat-owner/recover.mjs
~~~
