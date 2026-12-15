import FlatV.SignEncode

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {f free G u asked : Nat} {tag n : B256} {S : List B256}

/-- The compiled approval digest binds the complete six-word vote and
the signing row's current stamp to this chain, member and plan. -/
theorem approval (fork : CoveredFork s.benvStat.fork) (room : Room M free (1536+u)) (outside : f+192 ≤ free)
    (vote : VoteAt s M f asked n) (hr : row s < 2^128) (hk : kind s ≤ 2)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: tag :: S) M G) t_07b4_c83 (.returned d)) :
    d.stack = Nat.toB256 (approvalDigest s (sto b s.currentTarget) asked n) :: S ∧
      Space d.memory u ∧ Keeps M d.memory free ∧ d.getStor = b.getStor := by
  obtain ⟨_,_,_,room',keep,body,sub,mem,stack⟩ := encode fork room outside vote hr hk run
  obtain ⟨word,space,last⟩ := statement fork hr room' sub
  rw [body] at word
  rw [mem]
  have same := Edit.unchanged (k := 83) fork (by decide) rfl run
  exact ⟨stack _ word,space,keep.thenKeep last le_rfl,same⟩

end Blanc.Lift.FlatSafeOwner.Sign
