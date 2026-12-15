# From verifier bytecode to the owner model

[Reference.refines](ReferenceCall.lean) covers all 24 selectors of the pinned implementation. [Reference.member_refines](ReferenceMember.lean) transfers the same conclusion to the 45-byte proxy under the forwarding conditions. Both use the [same result](../refinement/AllResult.lean) as the general refinement theorem.

The specialization uses leanSphincs-f for management and reusable approvals, and WOTS D6 for one-time approvals. [Management checks](ReferenceManager.lean) bind grant, possession, configuration, retirement, release and acceptance to the applicable key, role and digest. [Signature checks](ReferenceCall.lean) select the reference function for the current credential. The height bound follows from the represented live row. The D6 call uses the checked index and the profile parameter word.

[Reference.sound](ReferenceCall.lean) derives the verifier implications used by the owner from the deployed adapter and verifier proofs. For the selected method the caller supplies the code and address conditions in the answering world and identifies the model verifier on the checked statement with the appropriate reference function. The theorem still requires the relevant storage representation, coverage, non-aliasing, history and environment conditions. Other profiles need their own verifier binding.

This result starts from successful execution. [Forward execution](../liveness/README.md) separately constructs success when the callees answer within budget. Neither direction establishes device custody or rules out signing twice with a restored WOTS leaf.
