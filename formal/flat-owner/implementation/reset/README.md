# Resetting the owner

A successful `reset` needs a release by a current manager or recovery credential and acceptance by a different reusable key. It replaces the entire book, including unrelated groups. A recovery credential cannot install a successor on its own without that successor's signature.

## From the runtime to the two signatures

[ResetProof](ResetProof.lean) starts at PC zero of the pinned runtime. It assumes a fresh entry, a covered fork, the reset selector and successful execution. [ResetPath](ResetPath.lean) proves the authority checks, a strictly increasing 64-bit generation, a nonzero successor commitment and distinct key material or profile. Both profiles pass the verifier checks against the old state.

[ResetDigest](ResetDigest.lean) reconstructs the signatures' input from the member domain, current plan hash, signer row and registration stamp, issuing group's current head, epoch and write count, and the four new plan words. The operation numbers are 4 for release and 5 for acceptance. Each adapter receives its own key and signature. [ResetLsf](ResetLsf.lean) specializes the two checks to leanSphincs-f under the corresponding byte identity and dispatch premises and zero release key height. The successor's height is zero by construction.

## Storage and authority

[ResetBegin](ResetBegin.lean) follows the era, plan and admission writes. [ResetInstall](ResetInstall.lean) reuses the edit proofs for the first group update and manager registration. The stamp binds the previous issuer stamp, the new context and both authorization facts. The final manager check runs against the written state.

[ResetEffect](ResetEffect.lean) proves the new head, epoch zero, write count one, nonzero stamp and the storage outside the touched slots. [ResetRepresentation](ResetRepresentation.lean) proves the read set represents a fresh book with exactly one manager. Other rows may still contain bytes. Their older generation makes them inactive. Only the successor profile is admitted in the new generation, and permanent retirements survive.

[ResetBridge](ResetBridge.lean) and [ResetMember](ResetMember.lean) connect the two approvals to an Agile step and the represented successor, including execution through the member. [ResetSigner](ResetSigner.lean) uses model reachability to rule out a WOTS payment key as the releasing credential. The checks for both approvals use the pre-reset catalog.

## Premises

* The old storage represents the requested rows and schemes of a reachable model state. Mapping slots and group heads use the specified encodings. The read set covers the signer and both profiles.
* The touched slots are separate as specified in `Separated`. For the selected observations, `Frame` requires separation from unrelated reads, old row and admission tags no greater than the prior era, blank group heads in the new era and consistent scheme identification. These are local storage and history premises.
* The profile observations agree with the model environment and a successful adapter reply implies model acceptance for the corresponding role and digest. The member theorem also requires the forwarding conditions and a clean delegated execution.

This is a one-call result. It does not show that the new key remains available, that a reset propagates between chains or that a restored device cannot reuse a one-time key.
