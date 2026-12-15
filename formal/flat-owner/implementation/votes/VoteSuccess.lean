import FlatV.VoteCheck
import FlatV.VoteEntry
import FlatV.VoteValidate

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {idx : Nat}

/-- Canonical dynamic offsets for each method. The proof may be followed
by consumer evidence, which the owner leaves to the caller. -/
def Layout (s : Sevm) : Prop :=
  (cdw s 0 / 2^224 = 0x1626ba7e ∧ cdw s 36 = 64) ∨
  (cdw s 0 / 2^224 = 0x20c13b0b ∧ cdw s 4 = 64 ∧ cdw s 36 = 192 ∧ cdw s 68 = 66)

/-- Both signature selectors return their respective magic value.
The transaction branches include the account nonce read. The message
branch requires a reusable key and makes no assumption on that read. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (zero : s.value = 0) (layout : Layout s)
    (hi : s.data.length < 2^64) (span : Sign.pos s + Sign.size s ≤ s.data.length)
    (fits : Sign.start s + Sign.proofLen s ≤ Sign.size s)
    (digestEq : Sign.asked s = Sign.envelopeHash s (Sign.message s))
    (ok : Ready s b idx) (tx : Sign.kind s ≠ 2 → Sign.nonce s+1 < 2^256 ∧ NonceAnswer s b)
    (gas : 4000000 ≤ b.gasLeft) (bound : b.gasLeft < 2^256) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = Sign.magic s ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  have body := validate fork (by omega) (by omega) ok.row.width ok.kind ok.cap fits
    digestEq tx gas bound fun pr left => check fork (ok.preserved pr) left
  have both : Sign.Selector s ∧ ∃ d, SProg.RunExact prog s b d ∧ d.output = Sign.magic s := by
    rcases layout with ⟨sel,off⟩ | ⟨sel,first,off,plen⟩
    · exact ⟨.inl sel,entry32 fresh fork zero (by omega) hi sel off span body⟩
    · exact ⟨.inr sel,entry66 fresh fork zero (by omega) hi sel first off plen span body⟩
  obtain ⟨selector,d,raw,magic⟩ := both
  obtain ⟨ex⟩ := lift_exact cert_check jumps_ok image fork.shanghaiOnwards raw
  have storage := (Sign.signed_path image fresh fork selector ex).2.1
  exact ⟨d,⟨ex⟩,magic,storage,fun _ e => Exec.result_unique e ex⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
