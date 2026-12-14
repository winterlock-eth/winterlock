# What a successful call means

[All.refines](AllMain.lean) starts at PC zero of the pinned implementation, with a fresh frame, a covered fork and a successful execution. It proves [one of three results](AllResult.lean) under the selected method's conditions.

| Selector | Result |
| --- | --- |
| `configure`, `edit`, `reset`, `retireGroup` | An Agile step with the decoded action and manager hint. Final storage represents the successor on the requested reads. The manager is active and all live key heights are at most 64. |
| Both `isValidSignature` methods | Every account's storage is unchanged. The method returns its own magic word. The owner model counts the approval for the caller's Safe digest, including the transaction nonce when applicable. |
| Other 18 declared views | Every account's storage is unchanged. This branch excludes both signature selectors and all four mutations. It makes no claim about returned view data. |

[All.cases_of_run](AllCases.lean) rules out a successful fallback. `Decodes` ties the step to the selector and arguments. Only an edit or reset can change the interpretation of registration stamps. An edit must also reproduce the exact bytes of the key tuple, including deletion.

[All.member_refines](AllMember.lean) gives the same result for the returned storage and output of the 45-byte proxy. The verifier and nonce observations are in the delegated frame. The theorem requires the exact target code, a clean child execution and the [forwarding premises](../../proxy/README.md). It derives the authority step for each mutation.

## Carrying the height bound

[All.Bounded](AllHeight.lean) concerns live rows. It holds in the initial book. Configuration keeps the book, group retirement removes rows, reset starts a new book with one reusable manager, and a compiled edit checks the new key's height. For signatures, the permission check identifies a live credential before the proof needs the height bound for the adapter input. The model invariant then supplies that bound. Stale bytes in an inactive row do not require a separate bound.

[All.initial and All.advance](AllInvariant.lean) connect the raw bootstrap postcondition to the represented model state and carry the representation, model reachability and live-key height bound across a successful call. The same owner, chain and read set must be used to pass this result to another call. Each call still needs the applicable local conditions.

[Reach.member](../generations/README.md) strengthens this result with signed credential history, era and epoch bounds, descriptor identity and unused group heads. It requires the corresponding code pins and slot separation conditions for the selected reads.

## Digest binding across roles

[Encoding.digest_collision](AllEncoding.lean) compares the actual compiled digests for configuration, grant, possession, group retirement, reset release, reset acceptance and approval. If different signed field tuples give the same digest, two different byte strings have equal Keccak hashes at the statement, domain or body. For different roles, `Encoding.cross_role` locates that collision in the outer statement. The proof derives field widths and makes no assumption of collision resistance. It treats the signed profile ID, plan, stamp, head and Safe digest as commitments. Their openings require separate arguments.

## Scope compared with AdminOwner

The [older theorem](../../../owner-evm/OwnerEvm/Main.lean) reads a small fixed model state directly from storage. FlatSafeOwner also stores commitments to registration and group histories. The new theorem takes a model history, a codec for those commitments and a relation on the rows and schemes being observed. The caller must cover the relevant lookups. The conclusion preserves that set, without promising coverage of an arbitrary new observation.

The [conditions](AllResult.lean) require only the selected branch's premises. These include the storage relation, local slot separation, commitment and generation assumptions, profile observations, and verifier interpretation as detailed in [configuration](../configure/README.md), [edit](../edit/README.md), [reset](../reset/README.md), [group retirement](../retire/README.md) and [signatures](../signature/README.md). Some conditions concern the profile environment where a final manager is checked. None assume a successful abstract step or a counted model approval.

The [creation theorem](../creation/README.md) derives the bootstrap postcondition from a successful creation with the specified code, zero value and separated slots. A successful signature call does not prove that the caller behaves like a Safe, that a transaction executes or that a restored device never reuses a WOTS key.
