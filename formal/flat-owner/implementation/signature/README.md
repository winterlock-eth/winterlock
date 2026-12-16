# What a successful Safe signature proves

[SignProof](SignProof.lean) starts at PC 0 of the pinned implementation with a fresh frame, a covered fork, one of the two signature selectors and a successful execution. Both methods preserve storage at every address. For a live credential within the enrollment height limit, a successful call returns its own selector left-aligned in one 32-byte word.

| Entry point | Selector | Requested hash |
|---|---|---|
| `isValidSignature(bytes32,bytes)` | `0x1626ba7e` | First calldata argument |
| `isValidSignature(bytes,bytes)` | `0x20c13b0b` | Keccak of exactly 66 decoded bytes, and the caller's `VERSION()` passes the version gate |

The legacy overload first asks the caller for `VERSION()` ([SignVersion](SignVersion.lean), `_safeFrom14`). It proceeds only when the static call succeeds with exactly 96 bytes, a string offset of 32, a length of at most 32 and a string that does not start with `0.`, `1.0.`, `1.1.`, `1.2.` or `1.3.`: `From14 s b` is the model's word-level gate `Flat.Safe.Version.from14` on that answer. Safes before 1.4 fall back to this overload for transactions, so they are refused.

[Dispatch](SignFront.lean) checks the dynamic slices at the offsets supplied in calldata. [Envelope decoding](SignSplit.lean) bounds the row to 128 bits and the kind to 0, 1 or 2. A message proof starts at envelope byte 128. A transaction proof starts at byte 416. The previous word gives its length, at most 32,768 bytes. The entire proof must fit. Any trailing consumer evidence is outside the proof passed to the adapter.

## What the owner checks

* [The Safe digest](SignDigest.lean) uses the chain, caller, EIP-712 prefix and either the message hash or all ten transaction words including the nonce. The requested hash must match. This compares hashes and makes no claim of unique preimages.
* [The transaction path](SignNonce.lean) checks addition without overflow. The caller must answer a static `nonce()` call successfully with at least 32 bytes. The first word must equal the signed nonce plus one. The decoder permits trailing bytes. [Its signed length check](SignReturn.lean) also bounds the memory allocation. Messages need no such response.
* [The permission check](SignRights.lean) reads the row once through `rowAt` (shared's `rowLookup`): a stored row, or row 0 of era 1 computed from the member's own code until it is first written. The caller is nonzero and the scope is unrestricted or matches the caller. A transaction requires TX and a message requires MESSAGE. Stale rows have zero rights. Because row 0 comes from the member's code, and the nonce or `VERSION()` call precedes `rowAt`, the row is read on the state the call leaves: same storage, and every account with code keeps it (`CodeKept`). The fields the checks use (ID, scope, start, height, rights) depend on storage alone ([rowView_stored](SignQuery.lean)); the key material and the stamp agree with the entry state whenever the member's genesis key is known (`GenesisOf`, [rowView_keep](SignQuery.lean)).
* [The approval digest](SignApproval.lean) is `_statementOf(Approve, row, r.stamp, keccak(abi.encode(v)))`, with the stamp of the row read once: it binds the owner domain (over the plan word, computed from the genesis key in era 1), operation 6, row and registration stamp to the six vote words. They encode the row, caller, requested hash, message flag, transaction nonce and lane. A message uses zero for nonce and lane.
* [The adapter call](SignVerify.lean) uses the stored profile and material, approval digest, index, height and exact proof slice. The profile is admitted and unretired. The stored code checks succeed at the call site and the adapter returns exactly the true word. [For leanSphincs-f](SignLsf.lean), height zero and the exact code and ordinary-dispatch premises give a 4,660-byte proof and reference verification.

## WOTS indices and reuse

[The compiled index check](SignIndex.lean) rejects messages for every nonzero height. It requires the signed nonce to be at least the stored start and the difference to be strictly below `2^(height - 1)`. The index is `2 * (nonce - start) + kind`. Kinds 0 and 1 choose the two lanes. A reusable key accepts kind 0 or a message and uses index zero.

`signed_path` derives the permission and window checks even for arbitrary storage. Its exact verifier result requires the computed index to fit 64 bits. `signed` derives that bound from height at most 64, the limit enforced on [tree enrollment](../edit/README.md). The [combined proof](../refinement/README.md) carries this limit across all four mutation paths.

[For two successful tree calls](SignLeaf.lean) with the same stored start and heights in 1–64, the indices coincide **if and only if both nonce and lane coincide**. The result compares numbers. The same number under unrelated keys does not imply key reuse. Conversely, different digests or different chains can select the same index on copies of one tree.

The proof concerns validation. It cannot show that the caller advances its nonce honestly or that a device signs only once. Even an unsubmitted signature can expose a leaf. A rollback, backup or second signer with the same tree requires separate custody guarantees. The [device model](../../Flat/Safe) addresses this distinction.

## From bytecode to a counted vote

[The model bridge](SignBridge.lean) constructs the query from the decoded envelope, caller and actual proof bytes. It finds the signer in the model, derives its registration and permission, checks the registration epoch and reconstructs the [digest from the model](SignModel.lean). It proves `Agile.base = true` for the resulting demand and approval. The [member theorem](SignMember.lean) carries this result through the proxy, with the same caller and the member’s domain and storage, under the [delegation premises](../../proxy/README.md).

The bridge assumes a storage representation for the selected row and scheme, the slot and chain codecs, the height limit, an interpretation of the observed profile, and soundness of a positive response for this statement and index. [The reusable verifier result](SignReport.lean) supplies the last implication for leanSphincs-f under exact code and model verifier premises. For D6, [the counted transaction theorem](../d6/README.md) derives the approval and the reference root under exact code and model interpretation premises. These theorems do not establish successful execution of every valid call, enforcement of a consumer guard, or authenticity of trailing evidence.
