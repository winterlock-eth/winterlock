import FlatV.SignSlice

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem signedLT {x y : B256}
    (hr : Ninst.Run s (St b (x :: y :: S) M G) (.reg .slt) d) :
    ∃ G', d = St b (B256.sltCheck x y :: S) M G' := by
  rcases of_run_reg hr with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  exact St.of_diff (v := B256.sltCheck) (Devm.diffBurn_of_applyBinary run)

/-- The decoder tests the signed length against 32. This yields an
upper bound as well, so rounding up for the free pointer cannot wrap. -/
theorem decode {n f : Nat} (bound : n < 2^256) (small : f < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: Nat.toB256 (n+f) :: tag :: S) M G)
      t_3551_c147 (.returned d)) :
    ∃ gas, d = St b (mword M f :: S) (M.read f 32).2 gas ∧ 32 ≤ n ∧ n < 2^255 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := signedLT step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  have cmp := B256.sltCheck_eq_zero (eqCheck_ne_zero enough)
  rw [B256.slt_iff (by decide)] at cmp
  simp only [B256.toNat_sub,Nat.lo,toNat_toB256'] at cmp
  onorm at eq
  simp only [Nat.reducePow] at bound small
  cases eq
  refine ⟨_,rfl,?_⟩
  change ¬ (2 ^ 255 ≤ _ ∨ _ < 32) at cmp
  omega

end Blanc.Lift.FlatSafeOwner.Sign
