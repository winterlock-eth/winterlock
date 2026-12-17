# Calls through the member

Safes call the member, not the implementation. The member's code is the 45-byte proxy followed by its 32-byte key ([proxy/](../../proxy/README.md)). The proxy copies the calldata, DELEGATECALLs the implementation and returns or reverts with the child's bytes. The other folders prove results at the implementation's entry. This folder composes the signature methods and the getters with the proxy, so they hold at the member's entry, PC zero of the 77-byte member code. Its results are in the namespace `Blanc.Lift.FlatSafeOwner.Live.Member`, not the constructor's `Init.Member`.

## The relay

* [delegated](MemberRelay.lean) names the frame the proxy's DELEGATECALL enters (`MemberCall.inner`, `MemberCall.start` from [migration/](../migration/MigrationProxy.lean)). It runs the implementation's code with the member's calldata, caller, value, address, static flag, block and transaction context and world state, so it sees the member's storage. It is one call level lower, gets the forwarded gas (`stipend`), and starts with an empty stack and memory and no error.
* [exit_error](MemberExit.lean): a successful run of the implementation ends with the error field it started with. Every instruction of the checked program is one that migration's `sameStep` covers (register instructions except BALANCE, pushes and STATICCALL), or it is a halt. STOP and RETURN leave the field alone, and REVERT never ends in success. A delegated frame starts with no error, so its successful run settles cleanly. That is the premise `FlatProxy.forward` needs.
* [relay](MemberRelay.lean) is one lemma for every method. Take a successful implementation run in the delegated frame whose output fits in a word, and whose copy back the proxy can pay from the gas it keeps. That run gives the member's unique successful run, with the same output and world state and no error. Unlike `MemberCall.deliver`, it needs no shape of the output (`ReturnsVoid`). It is `Lift.member_run`, with uniqueness and the clean exit added.
* [memberGas](MemberRelay.lean) states the proxy's gas overhead at the member's entry for a method whose implementation run needs `fuel` and returns `n` bytes. It is `beforeCost s + access b + fuel + fuel / 63 + 64 * (30 + copyCost (inputMem s) n)`, made of:
  * the proxy's prefix with the calldata copy and its memory (`beforeCost`);
  * warm or cold access to the implementation (100 or 2,600);
  * the implementation's own budget plus the EIP-150 withholding;
  * 64 times the proxy's suffix (RETURNDATACOPY of the `n` bytes, the result branch and RETURN). The proxy pays the suffix from the 1/64 of the gas it keeps.

  [memberGas_funds](MemberRelay.lean) derives the access payment, the forwarded `fuel` and the suffix budget from it. For a 32-byte answer, with calldata of at least 32 bytes, the suffix is 36 gas.

  `memberGas` is enough gas, not the least gas. The implementation results bound the gas a run needs but do not say how much it hands back. So the proof pays the suffix from the 1/64 the proxy keeps, which needs the factor 64. In the EVM the unspent gas the child returns also pays for it. For example, `flag` (4 bytes of calldata, fuel 510) needs 5,452 gas at the member's entry with a cold implementation: 30 for the prefix, 2,600 for the access, 510 + 8 for the call and 2,304 for the suffix.

## Results at the member's entry

* [succeedsVoting](MemberVote.lean) covers both `isValidSignature` overloads, for every signature method that supplies `Voting` (`Vote.Ready.voting`, `Vote.ReadyD6.voting`, a table profile). It returns the magic value, keeps storage, ends without error, and the result is unique.
  * The calldata premises are stated on the member's call.
  * `Voting` and the caller's `nonce()` and `VERSION()` answers are stated on the delegated frame. Those calls are made from there, one call level below the member, and `Answers`, `RunsAt` and `Accepts` name the caller's depth.
  * Gas: `memberGas` with the implementation's 4,000,000 and a 32-byte answer.
* [The 19 getters](MemberView.lean) are 14 theorems; `flag` covers the six permission constants. Each one is the views/ result of the same name at the member's entry. The premises read only the calldata and the member's storage and code, which the delegated frame shares, so they are stated on the member's call. Each gas premise is `memberGas` with the implementation's bound and the answer's length: 32 bytes, 288 for `rowAt`, 96 for `head` and 192 for `profileOf`. [view_relay](MemberView.lean) is the relay for a getter-shaped result. `GenesisHashes`, `HistoryHashes` and `Edit.Fits` read the member's code, storage and calldata, and `active`'s answer reads its storage and the verifiers' code. They are the same in both frames, so `genesis_inner`, `history_inner`, `fits_inner` and `active_iff` carry them over.

Every result adds `post.error = none` to the implementation-entry conclusion. The gas is measured at the member's entry. The transaction's intrinsic cost and an outer caller's own call are outside it.

## What is not covered

* The mutations through the member: migration's `member_migrate` composes configure, edit and retire for its sequence, with `MemberCall.deliver`. `relay` applies to any successful mutation run, but this folder does not state member-level versions of `Catalog.succeeds`, `Update.succeeds`, `Recover.succeeds` and `retire_succeeds`.
* A revert of the implementation. `relay` covers only successful runs, and `FlatProxy.forward` relays reverts.

## Run

```sh
python3 formal/flat-owner/check-proxy.py --work .work/flat --only progress votes catalog actions views migration member
```

The folder imports votes/ and views/, and migration/ for `MemberCall` and `sameStep`. Those folders, and the ones they import, must be in the same run.
