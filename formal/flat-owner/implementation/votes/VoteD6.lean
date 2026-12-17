import FlatV.VoteSuccess
import FlatV.LiveD6Answer

/-! `succeedsD6` without the verifier's answer as a premise: `d6_verifies`
(progress/LiveD6Answer) supplies `ReadyD6.key` from the reference D6
verifier's acceptance and the verified runtime at the pinned address. -/
namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm}

/-- Both Safe overloads, for a transaction signed with a built-in D6 key in
its nonce window, from the reference verifier's acceptance. Neither the
verifier's answer nor the execution of the owner is a hypothesis. The premises
are `ReadyD6`'s, with the verified runtime at the pinned address and the
reference acceptance in place of `D6Verifies` (the code hash and the answer).
Transactions still require an honest nonce getter, and the legacy overload the
account's version answer. -/
theorem d6_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (zero : s.value = 0) (layout : Layout s)
    (hi : s.data.length < 2^64) (span : Sign.pos s + Sign.size s ≤ s.data.length)
    (split : Split s) (lane : Sign.kind s ≠ 2)
    (digest : Sign.asked s = Sign.envelopeHash s (Sign.message s))
    (self : (selfCode s b).toList ≠ []) (genesis : GenesisHashes s b)
    (allowed : Sign.Allowed s b) (gate : Gate s b (Sign.voter s b).id)
    (builtin : builtinCode (Sign.voter s b).id = 3)
    (start : (Sign.voter s b).start ≤ Sign.nonce s)
    (window : Sign.nonce s - (Sign.voter s b).start < 2^((Sign.voter s b).height - 1))
    (depth : s.depth ≠ 0) (pinned : b.getCode d6Dependency = WotsVerifierD6.code)
    (ok : d6Verify 0 (Sign.voter s b).material (Sign.signedDigest s b)
      (2 * (Sign.nonce s - (Sign.voter s b).start) + Sign.kind s) (Sign.voter s b).height
      ((Sign.signature s).map UInt8.toNat) = true)
    (tx : Sign.nonce s + 1 < 2^256 ∧ NonceAnswer s b)
    (version : cdw s 0 / 2^224 = 0x20c13b0b → VersionAnswer s b)
    (gas : 4000000 ≤ b.gasLeft) (bound : b.gasLeft < 2^256) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = Sign.magic s ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  have st : Sign.start s ≤ 416 := by
    unfold Sign.start
    split <;> omega
  have ptr : Sign.proofPtr s < 2^128 := by
    unfold Sign.proofPtr
    omega
  exact succeedsD6 image fresh fork zero layout hi span
    ⟨split, lane, digest, self, genesis, allowed, gate, start, window,
      d6_verifies fork depth builtin pinned ptr (show Sign.signedDigest s b < 2^256 from Hk_lt _) ok⟩
    tx version gas bound

end Blanc.Lift.FlatSafeOwner.Live.Vote
