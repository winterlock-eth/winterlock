# Successful Safe signature validation

[Vote.succeeds](VoteSuccess.lean) starts at PC zero of the pinned implementation. For either signature selector it constructs a successful execution, proves that every execution has that result, and gives the method's exact 32-byte magic word and unchanged storage at every address.

The sufficient allowance is **4,000,000 gas at implementation entry**. It includes a 3,000,000-gas verifier call and allows up to 500,000 gas for the caller's nonce getter on transactions. The initial gas must fit a 256-bit word. The bound includes cold access, proof copying and memory expansion. Transaction and proxy costs are separate.

## Where the assumptions enter

* [Entry](VoteEntry.lean) requires a fresh zero-value frame on a covered fork. The bytes32 overload uses proof envelope offset 64. The bytes overload uses offsets 64 and 192 and exactly 66 bytes for the first argument. The envelope must fit in calldata shorter than 2^64 bytes. [Decoding](VoteSplit.lean) permits evidence after the proof. Only the indicated proof bytes, at most 32,768, reach the adapter.
* The requested hash must match the [computed Safe digest](VoteDigest.lean) for the envelope, caller and chain. For transactions the signed nonce must increment without overflow. [NonceAnswer](VoteNonceReply.lean) assumes an ordinary, undelegated caller with call depth available. The [static child](VoteNonceRuns.lean) must return the exact 32-byte incremented nonce within its allowance in the current world state. Messages skip this call.
* [Ready](VoteReady.lean) requires a current row, a nonzero caller in scope, the appropriate right and an active profile with matching deployed code. The key height is bounded by 64. [Index](VoteIndex.lean) handles reusable keys and both WOTS transaction lanes. A WOTS message cannot satisfy these preconditions.
* The [approval digest](VoteConfirm.lean) binds all six vote fields and the issuer's current registration stamp. [The shared verifier proof](../progress/LiveApprove.lean) encodes the exact material, digest, index, height and proof bytes. The adapter must answer true under the [static frame conditions](../progress/LiveStaticFrame.lean) with the deployed code still present. The [leanSphincs-f and WOTS D6 specializations](../adapters/README.md) derive that answer from reference acceptance, pinned code at ordinary addresses and two available call levels.

The [inverse proof](../signature/README.md) derives the permission, index and verifier checks from success and also covers noncanonical layouts accepted by the implementation. The forward theorem gives a sufficient input class. Neither theorem proves that an external account advances its nonce honestly or that a device avoids signing twice.
