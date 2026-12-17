# Who authorized a live key?

[Sign.tx_valid_d6](TraceD6.lean) connects a successful call to either signature method to the tree's enrollment and the WOTS reference root. It derives the payment credential for this account, the exact Safe transaction hash, the caller's nonce response, the leaf index, and the proof bytes under the registered material. The [enrollment theorem](TraceVote.lean) identifies a reusable issuer whose signature authorized that exact credential and location. The issuer could have been rotated, deleted or retired since the grant.

[Sign.valid_lsf](TraceReusable.lean) gives the corresponding result for a reusable voter. It includes the credential's authorization chain, the counted approval and reference verification of the 4,660-byte signature.

## The history passed between calls

1. [Signed.initial](TraceMember.lean) starts with the installed member. Its first manager is the trust anchor.
2. [Signed.advance](TraceAdvance.lean) carries storage representation, live-key height bounds and signed authorization through a successful implementation call. [Signed.member](TraceMember.lean) does the same for the storage returned by the proxy. The verifier observations belong to the delegated execution.
3. [TraceManage](TraceManage.lean) derives signature evidence from the historical bytecode executions. A grant authorizes the new credential. A reusable successor additionally proves possession. A WOTS tree gives no possession signature. Reset requires both the release and the successor's acceptance.
4. [keys_valid](TraceKeys.lean) recovers a finite chain to the first manager for any live credential. The proof follows the authority used at each registration, including the previous registration in a self-rotation. Removing a credential cannot create a new origin for another key.

[History](TraceOrigin.lean) allows the verifier environment to change across steps. The concrete instance [Receipt](TraceReceipt.lean) records a mathematical witness of the historical execution, binding to the model request and successful leanSphincs-f reference check. This witness has no on-chain storage cost. It makes no claim about emitted receipt logs. Configuration, deletion and retirement do not install credentials. Their authorization remains part of the [operation refinement](../refinement/README.md).

## Boundaries

The concrete history uses leanSphincs-f for management. It requires the code identities and ordinary address conditions in the answering world for each relevant historical signature. It also retains the [combined theorem's premises](../refinement/README.md), including read coverage, local layout conditions, profile interpretation and commitment assumptions. A new management algorithm needs a corresponding interpretation. The general [signed invariant](TraceAll.lean) is parameterized by that evidence.

The history is an input to a query. An arbitrary storage snapshot cannot recover it. The theorem preserves the history for executions under the stated conditions. It does not derive chain finality, account behavior or single use of leaves on a device.

## Port to the D17 runtime (05870c16)

The provenance model ([TraceOrigin](TraceOrigin.lean)), [TraceKeys](TraceKeys.lean) and [TraceVote](TraceVote.lean) are unchanged: they speak about deadline-free model steps. The runtime now refines the deadline model (`Deadline.step`), so the carried history links the two. Changed statements, and why:

- `All.SignedInvariant` carries the deadline run (`run`, which `All.Invariant` needs) next to the provenance history; each step adds the model step the deadline step lands on (`Deadline.lands`), with the signatures read under the deadline environment's signing view (`e.signing a`) for the plain action. `All.signed_invariant` and `All.advance_signed` follow (the latter takes `data`); `All.approval_origin` counts the approval with the environment's votes (`Agile.base e.votes`).
- `Receipt` still records `Verified` (the leanSphincs-f reference check), without a hash-collision alternative: as before (`Pinned`), the code identity of each check is a premise. `Management s b c m` names it per check, `Edit.LsfAt` at the state the check ran on (grant and release at the entry state, possession at every state alike to it, acceptance at every state the reset may have observed). New `Signed.verify` turns `LsfAt` and the checked `Accepts` into `Verified`; new `Edit.grant_accepts` and `Edit.possession_accepts` give the `Accepts` facts with the compiled digests (edit's `grant_lsf` and `possession_lsf` keep a collision alternative in the built-in branch, `KeccakCollision` on the code at the pinned verifier address, so they are not reused).
- `Signed.edit` and `Signed.reset` take the bridges' facts (edit: `Checked`, `Separated`, codec laws, rows, found issuer, byte decoding; reset: `Signer`, codec laws) and the `LsfAt` premises, and conclude the pins for the deadline action's signing view.
- `Signed.advance` takes `data`, the new `All.Conditions` and `Management s b c m`.
- `Signed.initial` starts from the new creation postcondition (`Installed msg post pk`, `started`, `Init.Member.Away`, the genesis name) at the codec `Init.Member.codec (frame msg) pk Edit.historyHead`.
- `Signed.member`: the member's code is `FlatProxy.runtime key`; `pins` is `Management` at `c m`.
- `Sign.valid_lsf` takes `GenesisOf` and the voter's code identity (`LsfPinned` at the stored profile, replacing `Signed.Pinned`), interprets with signature's `Interprets` (with the codec; was `Edit.Interprets`) and uses signature's `model_check`. `Sign.tx_valid_d6` takes `GenesisOf` and reads the D6 parameters from `_profile(id)` (`profileWord`); the height bound is `All.keyHeight_sign` with the live-key bound.
