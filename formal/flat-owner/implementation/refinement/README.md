# What a successful call means

[All.refines](AllMain.lean) starts at PC zero of the pinned implementation, with a fresh frame, a covered fork, calldata shorter than 2^256 bytes and a successful execution. It proves [one of three results](AllResult.lean) under the selected method's conditions.

| Selector | Result |
| --- | --- |
| `configure`, `edit`, `reset`, `retireGroup` | A step of the deadline model (`Flat.Agile.Deadline.step`) at the block's time, with the decoded action, its signed deadline(s) and manager hint. A step only exists when the block time is at most every deadline the call signs. Final storage represents the successor on the requested reads. The manager is active and all live key heights are at most 64. |
| Both `isValidSignature` methods | Every account's storage is unchanged. The method returns its own magic word. The owner model counts the approval for the caller's Safe digest, including the transaction nonce when applicable. Approvals carry no deadline. |
| Other 19 declared views | Every account's storage is unchanged. This branch excludes both signature selectors and all four mutations. It makes no claim about returned view data. |

[All.cases_of_run](AllCases.lean) rules out a successful fallback. `Decodes` ties the step to the selector and arguments. Only an edit or reset can change the interpretation of registration stamps. An edit must also reproduce the exact bytes of the key tuple, including deletion.

[All.member_refines](AllMember.lean) gives the same result for the returned storage and output of the member: the 45-byte proxy followed by its 32-byte first key, for any key. The verifier and nonce observations are in the delegated frame. The theorem requires the exact target code, a clean child execution and the [forwarding premises](../../proxy/README.md). It derives the authority step for each mutation.

## Premises

`All.refines` (and `Reference.refines`) assume:

* `image`: the frame runs the pinned implementation code, from PC zero.
* `fresh`: an empty stack and memory at entry (owner-evm's `Exec.FreshEntry`).
* `fork`: a covered fork.
* `data`: calldata is shorter than 2^256 bytes. Every real frame satisfies this (Blanc's `FreshEntry.lengthBound`); owner-evm's `FreshEntry` does not carry it, and the mutation proofs need it to bound the proof slices they read through calldata offsets.
* `sound`: the selected method's conditions (`Conditions`, below) and the live-key height bound (`Bounded`).
* `run`: a successful execution.

## Carrying the height bound

[All.Bounded](AllHeight.lean) concerns live rows. It holds in the initial book. Configuration keeps the book, group retirement removes rows, reset starts a new book with one reusable manager, and a compiled edit checks the new key's height. For signatures, the permission check identifies a live credential before the proof needs the height bound for the verifier's index. The model invariant then supplies that bound. Stale bytes in an inactive row do not require a separate bound.

[All.initial and All.advance](AllInvariant.lean) connect the creation postcondition to the represented model state and carry the representation, the deadline-model history and the live-key height bound across a successful call. The same owner, chain and read set must be used to pass this result to another call. Each call still needs the applicable local conditions. [Installed.initial](../creation/InitInvariant.lean) gives the invariant at a new member.

[Reach.member](../generations/README.md) strengthens this result with signed credential history, era and epoch bounds, descriptor identity and unused group heads. It requires the corresponding code pins and slot separation conditions for the selected reads.

## Digest binding across roles

[Encoding.digest_collision](AllEncoding.lean) compares the actual compiled digests for configuration, grant, possession, group retirement, reset release, reset acceptance and approval. All seven are `_statementOf`: the domain (with the plan hash `planHash()` returns, computed from the genesis key in era 1), the operation code, the signer row, the stamp `rowAt` returns for it and the hash of the ABI-encoded body, which ends with the signed deadline (approvals have none). If different signed field tuples give the same digest, two different byte strings have equal Keccak hashes at the statement, domain or body. For different roles, `Encoding.cross_role` locates that collision in the outer statement. The proof derives field widths and makes no assumption of collision resistance. It treats the signed profile ID, plan, stamp, head and Safe digest as commitments. Their openings require separate arguments.

## Scope of the storage relation

FlatSafeOwner stores commitments to registration and group histories. The theorem takes a model history, a codec for those commitments and a relation on the rows and schemes being observed. The caller must cover the relevant lookups. The conclusion preserves that set, without promising coverage of an arbitrary new observation.

The [conditions](AllResult.lean) require only the selected branch's premises. These include the storage relation, the genesis key and stamp the member's code carries (`GenesisOf`), local slot separation, commitment and generation assumptions, profile observations, and verifier interpretation as detailed in [configuration](../configure/README.md), [edit](../edit/README.md), [reset](../reset/README.md), [group retirement](../retire/README.md) and [signatures](../signature/README.md). Configuration and reset check a profile on a state after a verifier call, which keeps the entry's storage and every nonempty code; their conditions are required for every such state. Some conditions concern the profile environment where a final manager is checked. None assume a successful abstract step or a counted model approval.

The [creation theorem](../creation/README.md) derives the bootstrap postcondition from a successful creation with the specified code, zero value and a nonzero creation time. A successful signature call does not prove that the caller behaves like a Safe, that a transaction executes or that a restored device never reuses a WOTS key.

## Changes for the contract of 15 December

Same results, same claims; the statements follow the new code:

* Deadlines (D17). The mutation case of `Result` is `Deadline.step e (domain s) s.benvStat.time.toNat m a r = some t` with `e : Deadline.Env` (was `Agile.step`); the manager check is `Agile.manager e.votes t r` (every per-call oracle gives the same manager check). Approvals are counted with `e.votes`, which never accepts a management statement. `Decodes` names `Deadline.Action`s: configure with its `Signed` deadline, edit with the grant's deadline (it covers the possession proof too), reset with its release and acceptance deadlines, retirement with its deadline. `All.Invariant.history` is a `Deadline.Run` (`Deadline.forget` gives the deadline-free run). `All.retire_step` is the deadline step.
* New premise `data : s.data.length < 2^256` on `All.refines`, `All.retire_step` and `All.advance`: calldata fits a word, as in every EVM frame (Blanc's `FreshEntry.lengthBound`; owner-evm's `Exec.FreshEntry` does not carry it). The mutation proofs need it to bound the proof slices. `member_refines` already had it.
* Computed genesis. `Conditions.approval` and `RetireContext` gain `GenesisOf s b c` (the codec names the key in the member's code, its genesis stamp and plan hash), which the configure, edit and reset contexts already carry. `All.Bounded.voter` takes it too. `All.initial` builds the invariant from Layout's new `BootstrapReads` (one creation word, the genesis plan `firstPlan genesisId c.genesis`).
* Reset heads from the history codec. `Conditions.reset` is a `Reset.HistoryContext`: the codec has edit's history heads (`c.head = Edit.historyHead`, as `Edit.Context.head`), and `Reset.genesisHead_of_history`/`Reset.heads_of_history` supply the genesis head and the post-reset heads that `Reset.Context` names (`GenesisHead`, `HeadCodec`), so callers no longer give them.
* Observation states. Configuration checks the target profile and reset the successor's profile on a state after a verifier call; `Conditions.configure` and `Conditions.reset` (and `Conditions.edit` for edit's post-verifier state) hold for every state with the entry's storage that keeps every nonempty code. Unlike signature's `SoundFor`, which is guarded by `Accepts`, these are unguarded: the enabling environment (`TargetEnvironment`) equates the oracle's observation with `observeProfile u …`, so if the submitted profile's code is empty at the entry no oracle satisfies it. A successful enabling run needs that code present, so real runs satisfy the premise.
* Verifier interpretation. The configuration and reset conditions ask for the verifier interpretation only when the actor's key is reusable (`Agile.kind (scheme k.key) = false →`), as before the port. `RetireContext.sound` is retirement's `VerifierSound` (any proof the issuer's profile `Accepts` for the model digest with the deadline is signed in the model), replacing `AdapterSound` over an adapter call: built-in profiles are checked in place by the owner. `All.InspectionContext` keeps the old `Config.InspectionContext` (configure no longer has it).
* `All.Bounded.edit` takes edit's slot separation `sep : Edit.Separated s b` (was `apart : Edit.Apart s`); the edit context supplies it. The height of an installed key comes from `Edit.replacement_height` (`_valid`: a one-time key 1 to 64, a reusable key 0).
* `All.Bounded` is over `Edit.keyHeight`; `All.keyHeight_sign` relates the signature proof's local copy (new result).
* `Encoding`: every digest is `statementWord`; the messages record `planHash()`, the signer's low 128 bits, `rowAt`'s stamp and the body words including the deadline. Same four results.
* The member is 77 bytes (`FlatProxy.runtime key`).
