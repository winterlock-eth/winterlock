# Verifier calls from reference signatures

## leanSphincs-f

[Live.lsf_retire_succeeds and Live.lsf_vote_succeeds](LsfOwner.lean) construct unique successful owner executions from a signature that passes `LeanSphincsF.verify` on the selected key and digest. The signature length of 4,660 bytes follows from acceptance. Both Safe selectors return the specified magic word and preserve storage. Transactions still require the account nonce response.

These theorems use the existing owner entry conditions and gas bounds, 3,410,000 for retirement and 4,000,000 for Safe validation. They require a reusable key of height zero, zero profile parameters, both pinned runtime images at ordinary addresses and at least two remaining call levels. The owner still checks admission, permissions and deployed code hashes. Proxy and transaction costs are separate.

[Live.lsf_approval](LsfApproval.lean) also supplies the shared `Approval` premise for other owner paths on their exact slices and digests. It needs no assumption about a positive adapter reply. The proof follows these steps.

1. [Decode](LsfDecode.lean) the canonical 4,932-byte outer input, including Solidity's width and slice checks.
2. [Pack](LsfCall.lean) the key, digest and unpadded proof into 4,724 bytes, then [execute STATICCALL](AdapterChild.lean) using the actual cold or warm access cost and the EIP-150 allowance.
3. [Run the verifier](LsfRuns.lean) for exactly 96,703 gas. The [error-field proof](../creation/InstallClean.lean) shows that the successful child is clean when it settles.
4. [Check](LsfReply.lean) the success flag, returndata length and copied word, then [lift the adapter run](LsfSuccess.lean) from PC zero. Of the 3,000,000 gas forwarded by the owner, the adapter leaves 2,901,550 less the dependency access charge.

## WOTS D6

[verifier_runs](WotsRuns.lean) proves that the pinned verifier returns the computed root on the encoded input and consumes exactly `49,843 + 261 × height` gas. [valid_runs and call](WotsChild.lean) connect `d6Verify` to the root and seed in canonical adapter calldata, execute the pinned adapter block at PC `0x1b0` and reach the success branch at `0x1cb` with that root in memory and returndata.

The D6 block proof starts with the encoded verifier input already in memory at offset 256. It needs 200,000 gas at STATICCALL, a remaining call level and ordinary dispatch to the pinned verifier. The forward proof from adapter entry through the commitment checks and input construction, and the final root comparison and return, remain open. D6 owner liveness still assumes the outer adapter answer. The [inverse proof](../d6/README.md) already covers the full successful path.
