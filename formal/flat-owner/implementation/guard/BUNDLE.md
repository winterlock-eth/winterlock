# Which Safe votes does the guard check?

[Bundle.votes](BundleVotes.lean) connects a successful [transaction hook](../../../../contracts/src/flat/FlatTransactionGuard.sol) to the same threshold contract signatures Safe checked. It derives the ordered owners, offsets, envelopes, transaction nonce, proof bytes and evidence suffix from one signature blob. [Bundle.all_reference](BundlePolicy.lean) adds the [evidence policy](README.md) for each counted approval. Both results are conditional on the Safe, hook and state observations below.

## Reviewed Safe releases

[check-guard.py](../../check-guard.py) compares both repository gitlinks to the revisions below. [setup.sh](../../../../contracts/setup.sh) builds the Safe releases with Solidity 0.7.6 and the optimizer disabled. The analysis covers ordinary `Safe.execTransaction` through a proxy with the reviewed singleton and guard installed. Modules and message handlers are outside it.

| Gitlink | Transaction and signature order |
| --- | --- |
| [1.4.1 at bf943f80](https://github.com/safe-global/safe-smart-account/blob/bf943f80fec5ac647159d26161446ac5d716a294/contracts/Safe.sol#L139-L220) | Encode the 66-byte transaction preimage with the old nonce, increment the nonce, hash the preimage and [check signatures](https://github.com/safe-global/safe-smart-account/blob/bf943f80fec5ac647159d26161446ac5d716a294/contracts/Safe.sol#L257-L333). Contract owners receive `isValidSignature(bytes,bytes)` with selector and required magic `0x20c13b0b`. |
| [1.5.0 at dc437e8f](https://github.com/safe-global/safe-smart-account/blob/dc437e8fba8b4805d76bcbd1c668c9fd3d1e83be/contracts/Safe.sol#L115-L206) | After the base Safe’s empty pre-hook, pass `nonce++` to transaction hashing. This uses the old value and advances storage before [checking signatures](https://github.com/safe-global/safe-smart-account/blob/dc437e8fba8b4805d76bcbd1c668c9fd3d1e83be/contracts/Safe.sol#L245-L341). Contract owners receive `isValidSignature(bytes32,bytes)` with selector and required magic `0x1626ba7e`. |

Both read a positive threshold, validate the first threshold headers in strictly increasing owner order, then call `checkTransaction` with the same signatures. The target execution follows the hook. Refund, success or failure handling and `checkAfterExecution` can still affect the final outcome. A revert rolls back the nonce increment. A hook approval alone says nothing about a commit.

## What the proof derives

1. [Two parsers](BundleRead.lean) read the same raw bytes. The Safe projection follows each 65-byte header’s offset independently, takes the low 160 bits of its owner word and checks dynamic bounds. It has no contract-only result for other modes. Safe itself can accept such modes. The guard requires canonical addresses, mode zero and successive offsets starting at `65 * threshold`. Each length word takes 32 bytes. The cursor must end at the exact bundle length. Induction proves equality of the complete lists and excludes gaps, aliases, extra trailers and omitted votes.
2. [Envelope agreement](BundleEnvelope.lean) uses equality of the actual call’s second argument with that envelope. It derives the same 128-bit row, transaction lane 0 or 1, nonce and proof. Evidence starts immediately after the proof at offset `416 + proofLength`. The two sides need no premise equating those decoded fields.
3. [The owner step](BundleOwner.lean) applies [signed_bridge](../signature/SignBridge.lean) to the implementation execution. This gives the matching magic word, a live credential in the represented state, the base approval and unchanged storage. [row_corresponds](../retire/RowLaw.lean) identifies the profile and registration stamp read by the hook with that same credential. The proof uses the member’s owner domain and storage for a delegated call.
4. [The bundle step](BundleVotes.lean) instantiates [Safe.check](../../Flat/Safe/Model.lean) with the owner’s base approval rule and proves there are exactly threshold distinct owners. [The policy step](BundlePolicy.lean) uses current or history mode for each vote. History additionally needs journal replay, local hash separation, filter agreement and room in the reference fact budget. These conditions are independent of signature validity.

## From Safe’s signature calls to counted observations

[Views.countedCalls](../views/ViewThreshold.lean) starts with the successful guard scan and a `Validated` Safe transaction. It constructs one observation per counted owner and proves the threshold check and each owner’s approval. The input session supplies the codec, state model and verifier environment for each owner. Its placeholder EVM frames and row values are replaced with the frames and row lookups derived from the calls.

* [CheckedCall](../views/ViewCall.lean) records Safe’s successful STATICCALL with the target, input and actual return bytes. It assumes the release-specific selector and first argument, equality of the second argument with the envelope, and Safe’s identity and chain. The digest function remains a parameter.
* [implementationCall](../views/ViewCall.lean) derives a fresh execution of the pinned implementation, using [StaticAnswered.runFrom](../../../owner-evm/OwnerEvm/Callee.lean) and, for members, [FlatProxy.delegated](../views/ViewProxy.lean). It preserves the caller, target, calldata and starting world. The member requires the installed implementation and explicit forwarding gas, depth and size bounds.
* [observed](../views/ViewSigner.lean) uses the hook’s code hash check, local hash binding and the same nonempty code at both calls. It proves the returned magic, owner storage preservation during signature validation and agreement with the hook’s row lookup. It assumes that owner storage at the signature call matches hook entry, and that [Sign.Context](../signature/SignBridge.lean) holds on compatible implementation frames. This includes the model representation and verifier interpretation.
* [accepted](../views/ViewThreshold.lean) uses signer order to collect the observations without overwriting an earlier owner. It proves `Accepted`, `Hook`, `Getters` and `Stable` for the resulting session. [all_reference](BundlePolicy.lean) additionally needs the policy and history premises.

The proof takes Safe’s positive threshold, membership, ordered contract-signature calls on the shared blob, nonce and getter behavior as external semantics. It does not derive these from Safe bytecode. The base theorem below remains available to callers supplying their own observations.

## Explicit external premises

[BundleFacts](BundleFacts.lean) records what a deployment proof must supply.

* `Accepted` supplies Safe’s membership, ordering and successful calls on its contract-only projection. `Called` binds target, Safe caller, chain, selector, hash and exact second argument. The function computing the Safe transaction hash is an input. Given the pinned owner runtime, the call must yield the actual successful implementation frame with [Sign.Context](../signature/SignBridge.lean). A member needs its delegated frame, including the reviewed implementation at the embedded address. [member_bridge](../signature/SignMember.lean) relates such an execution to the proxy. The guard does not independently verify implementation code at that address.
* `Hook` and `Getters` are the inputs to `votes` and `all_reference`. On either [pinned guard image](../../guard/README.md), [Hook.compiled](../../guard/HookComplete.lean) derives the caller, signature parsing, runtime check, envelope split, lane, nonce, actual row request, nonzero stamp, history root request for positive caps and approval of the remaining evidence by the internal preview. It uses Safe’s fixed-header bound, exact getter replies and a [row response condition](BundleRow.lean) on the initial storage snapshot. [Parsed.verified](BundleFinish.lean) specializes the result to the session. Its remaining premises are the cap bound and agreement of each observed code image with the initially nonempty code at that owner. The session must use the corresponding Safe, runtime hash, threshold, nonce, cap, permissions and row lookup.
* `Stable` assumes that code-hash equality identifies the selected direct or member image at the observed owner, no owner storage changes between validation and the row read, and agreement of the session’s row lookup with that storage. [Views.stable](../views/ViewCall.lean) proves the lookup condition from the hook entry snapshot. [Views.memberAnswers and Views.directAnswers](../views/ViewMember.lean) derive the row responses for that lookup. History mode additionally uses `Views.memberHistoryAnswers` for the live root on the same row and initial storage snapshot. They require nonprecompile owners with nonempty code and local hash binding. The member route adds the exact installed implementation, depth and [forwarding bounds](../views/README.md). The [proxy converse](../views/ViewProxy.lean) derives the delegated execution and the returned bytes. The signature calls are view calls and occur before target execution. The standard release order explains the storage premise. No caller-supplied profile, stamp or root is trusted.

## Checks

The [implementation checker](../verify.py) builds the bundle proofs after the signature proofs. [FlatThreshold.t.sol](../../../../contracts/test/flat/FlatThreshold.t.sol) runs both releases with two direct owners and with two member proxies sharing one implementation. The fixture uses a deterministic test profile. It checks the release-specific owner inputs and the hook’s signature blob, a disallowed vote in either seat, an approved-hash vote, ECDSA modes, a noncanonical owner word, a trailing byte, a one-byte gap with valid Safe offsets, a member runtime pin presented with direct owners, a nonce mismatch and a retired row. The isolated hook probe deliberately uses Safe’s already advanced nonce. The new Safe transaction with the retired row fails at owner validation. [FlatSafe.t.sol](../../../../contracts/test/flat/FlatSafe.t.sol) separately exercises a member with the production verifier path.

```sh
contracts/setup.sh
cd contracts
forge test --match-path test/flat/FlatThreshold.t.sol
```


### Dated history

Each successful historical scan checks an opening of the live root and the block cutoffs in the initial guard storage. [Counted.root](BundleOwner.lean) connects the root to the owner’s slot-7 mapping in the storage snapshot used for signature validation. [Mode.history](BundlePolicy.lean) compares that one cell to the [replayed journal](GuardReplay.lean) at the registration name. The proof derives the matching root for every opening of that registration. The observed stamp, root and installation heights still have to correspond to the same canonical history. [history_reference](GuardReference.lean) derives the exact evidence and a strict bound for every fact with a nonzero cutoff. A canonical installation height is the block of the successful edit. A transaction signature or a plan signed before a cutoff cannot establish that fact by itself.

[FlatCutoff.t.sol](../../../../contracts/test/flat/FlatCutoff.t.sol) exercises both Safe releases, including separate role cutoffs, a later approved grant, a boundary block, a plan mined late, a reset, reorg replay, mismatched paths, fabricated heights and legacy evidence.
