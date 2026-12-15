# Successful group retirement

[Live.retire_succeeds](LiveRetire.lean) constructs an execution of the pinned implementation from PC zero through STOP. Every execution from that entry gives the same successful result. The [existing retirement theorem](../retire/Retire.lean) then supplies the exact writes and checks for that result.

The group digest and count are cleared, the epoch advances by one, and padding and unrelated storage words are unchanged. The issuer manages a different group. The chosen survivor passes the manager check in the updated state.

## Inputs and storage

* The implementation starts in a fresh writable frame on a covered fork, with zero value, the retirement selector, proof offset 128, a complete proof of at most 32,768 bytes and calldata shorter than 2^64 bytes. Trailing bytes are allowed.
* [ReadyRetirement](LiveRetire.lean) requires a 64-bit target group and room to increment its epoch. The issuer and survivor have [current management rows](LiveEnabled.lean), with matching era, group epoch and management bit, admitted and unretired profiles, and matching adapter and dependency code. The checked code lengths fit EVM words.
* [Untouched](LiveSurvival.lean) separates the two target slots from the survivor's actual reads, including its group epoch. This rules out a survivor in the retired group. The proof derives continued eligibility across the [static call](LivePreserve.lean) and [both writes](LiveEnd.lean). It allows the issuer to be the survivor.
* [ApprovesRetirement](LiveRetire.lean) requires a positive response from the ordinary, undelegated adapter on the exact bytes for this request, with a call frame available. [Answers](LiveCap.lean) specifies a successful child execution returning the 32-byte true word with a 3,000,000-gas stipend. The [static frame](LiveStaticFrame.lean) fixes the caller, target and execution context. The deployed code must remain present, including verifier dependencies. There is no remaining-gas requirement on the child. Proving this answer for a particular verifier and proof is a separate obligation.

## Gas and memory

A sufficient budget at implementation entry is **3,410,000 gas**. It covers cold accesses, memory growth, the entire child stipend, both writes, the second manager check and the event. Proxy and transaction overhead are separate. The bound is conservative.

[LiveFront](LiveFront.lean) constructs the signer check, row lookup and retirement digest. [LiveArgs](LiveArgs.lean) and [LivePrepare](LivePrepare.lean) bind the proof slice and selector to the verifier input, including a zero-length proof. [LiveAnswer](LiveAnswer.lean) checks the call flag, return length and word. The free pointer after encoding is four bytes past a word boundary. [LiveManager](LiveManager.lean) accounts for rounded memory growth independently of pointer alignment. [LiveEntry](LiveEntry.lean) covers dispatch, argument decoding and the final STOP.
