# Verifier calls from reference signatures

## leanSphincs-f

[Live.lsf_retire_succeeds and Live.lsf_vote_succeeds](LsfOwner.lean) construct unique successful owner executions from a signature that passes `LeanSphincsF.verify` on the selected key and digest. The signature length of 4,660 bytes follows from acceptance. Both Safe selectors return the specified magic word and preserve storage. Transactions still require the account nonce response.

These theorems use the existing owner entry conditions and gas bounds, 3,410,000 for retirement and 4,000,000 for Safe validation. They require a reusable key of height zero, zero profile parameters, both pinned runtime images at ordinary addresses and at least two remaining call levels. The owner still checks admission, permissions and deployed code hashes. Proxy and transaction costs are separate.

[Management and possession](LsfManagement.lean) use the same entry conditions as the generic proofs. The `ApprovalRule` parameter defaults to the generic verifier answer. For these results, `LsfSignature` requires a successful reference check on the exact key, digest and unpadded slice, with a pinned adapter and dependency, zero parameters, height and lane. [Live.lsf_approval](LsfApproval.lean) derives each call result separately. This needs two remaining call levels, including for the second signature.

| Theorem | Reference signatures | Gas at implementation entry |
| --- | --- | ---: |
| `lsf_configure_succeeds` | Manager authorizes profile admission or retirement | 3,700,000 |
| `lsf_edit_succeeds` | Issuer grants the edit. A reusable successor also proves possession. Trees and deletions require no possession signature. | 7,500,000 |
| `lsf_reset_succeeds` | A manager or recovery credential releases the old plan and the new manager accepts. Both use the old domain. The plan advances the 64-bit era by 1 through 2³² inclusive. | 7,500,000 |

The same survivor, layout, authority and storage conditions still apply. [Installation](../actions/README.md#storage-and-memory-conditions) requires a nonzero stamp and a nonzero dated history root. The gas allowances are unchanged. The configured profile or newly installed tree can have a different verifier. Only the credentials providing reusable signatures here must use the pinned pair.

1. [Decode](LsfDecode.lean) the canonical 4,932-byte outer input, including Solidity's width and slice checks.
2. [Pack](LsfCall.lean) the key, digest and unpadded proof into 4,724 bytes, then [execute STATICCALL](AdapterChild.lean) using the actual cold or warm access cost and the EIP-150 allowance.
3. [Run the verifier](LsfRuns.lean) for exactly 96,703 gas. The [error-field proof](../creation/InstallClean.lean) shows that the successful child is clean when it settles.
4. [Check](LsfReply.lean) the success flag, returndata length and copied word, then [lift the adapter run](LsfSuccess.lean) from PC zero. Of the 3,000,000 gas forwarded by the owner, the adapter leaves 2,901,550 less the dependency access charge.

## WOTS D6

[Live.d6_vote_succeeds](WotsOwner.lean) constructs the unique successful execution of either Safe validation method for a transaction signature accepted by [d6Verify](../d6/D6Model.lean). It gives the method's exact magic word and unchanged storage. The owner selects leaf `2 * (nonce - start) + kind` in the active tree. The [index rule](../signature/SignQuery.lean) excludes WOTS messages.

This theorem uses the same [entry and transaction conditions](../votes/README.md) and 4,000,000 gas at implementation entry. The account must answer the nonce query. Both pinned runtime images must be present at ordinary addresses with two remaining call levels. [Live.d6_approval](WotsApproval.lean) proves the adapter response for the requested slice and digest from those runtime conditions and reference acceptance.

1. [Dispatch](WotsDecode.lean) and [check](WotsBounds.lean) the ABI widths, zero parameter word, height in 1 through 64, index below `2^height` and signature length `1240 + 24 * height`.
2. [Decode](WotsKey.lean) the nonzero aligned root and 128-bit seed. [Hash](WotsCommit.lean) the domain, root and seed and compare with the stored key.
3. [Encode](WotsEncode.lean) the proof after the first 64 bytes, accounting for copying, memory growth and padding. [Forward](WotsForward.lean) the resulting input at memory offset 256 to the pinned verifier. The [nested call](WotsChild.lean) covers cold and warm access and the EIP-150 allowance.
4. [Run the verifier](WotsRuns.lean) for exactly `49,843 + 261 × height` gas. [Read](WotsAnswer.lean) the returned word, [compare](WotsReply.lean) it with the committed root and return the 32-byte true word. [The complete adapter execution](WotsSuccess.lean) starts at PC zero with the owner's 3,000,000-gas grant.

The [inverse proof](../d6/README.md) derives the reference root from a successful vote.
