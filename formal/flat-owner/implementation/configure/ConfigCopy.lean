import FlatV.ConfigProfile

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G u : Nat} {tag : B256} {S : List B256}

private theorem allocate (fp : (M.read 64 32).1.toB256 = Nat.toB256 f)
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_2b9d_c132 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 f :: S)
      ((M.read 64 32).2.write 64 (Nat.toB256 (f+192)).toBytes) gas := by
  have p := run.cut
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  rw [fp]
  onorm
  exact ⟨_,rfl⟩

private theorem canonical (x : Nat) (bound : x ≤ 1) :
    Nat.toB256 x = Nat.toB256 (if decide (x ≠ 0) then 1 else 0) := by
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> rfl

/-- The compiler validates both addresses and the bool before returning
the pointer to the six-word in-memory profile. -/
theorem copy {last : B256} (space : Space M (192+u))
    (run : SFunc.Run prog s (St b (Nat.toB256 36 :: last :: tag :: S) M G) t_3109_c135 (.returned d)) :
    ∃ f m gas, d = St b (Nat.toB256 f :: S) m gas ∧ Room m (f+192) u ∧
      ProfileAt m f (proposed s) ∧ cdw s 196 ≤ 1 := by
  obtain ⟨f,wf,fp,lo,hi⟩ := space
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 132) (by decide) rfl p
  obtain ⟨_,rfl⟩ := allocate fp a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 133) (by decide) rfl p
  obtain ⟨_,rfl,adapter⟩ := arg160 a (cdw_lt ..)
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 133) (by decide) rfl p
  obtain ⟨_,rfl,dependency⟩ := arg160 a (cdw_lt ..)
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 121) (by decide) rfl p
  obtain ⟨_,rfl,flag⟩ := boolArg a (cdw_lt ..)
  ow at p
  onorm at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨f,_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,
    ⟨lo,?_,?_,?_,?_,?_,?_,adapter,dependency⟩,flag⟩
  · mem_simp
  all_goals
    simp only [mword,proposed]
    mem_simp
  exact canonical _ flag

end Blanc.Lift.FlatSafeOwner.Config
