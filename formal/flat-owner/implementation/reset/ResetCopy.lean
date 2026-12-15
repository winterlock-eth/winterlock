import FlatV.ResetFront

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G u : Nat} {tag : B256} {S : List B256}

structure PlanAt (s : Sevm) (M : Mem) (f : Nat) : Prop where
  lo : 128 ≤ f
  era : mword M f = Nat.toB256 (cdw s 36)
  row : mword M (f+32) = Nat.toB256 (cdw s 68)
  profile : mword M (f+64) = Nat.toB256 (cdw s 100)
  material : mword M (f+96) = Nat.toB256 (cdw s 132)

/-- The four-word reset plan is copied into fresh memory. The ABI
decoder checks the widths of both the era and the successor row. -/
theorem copy {last : B256} (room : Room M f (128+u))
    (run : SFunc.Run prog s (St b (Nat.toB256 36 :: last :: tag :: S) M G)
      t_3110_c92 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 f :: S) m gas ∧ Room m (f+128) u ∧ PlanAt s m f ∧
      Keeps M m f ∧ cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with free
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 115) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,era⟩ := arg64 a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 114) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,row⟩ := arg128 a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  rw [fp] at eq
  onorm at eq
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,⟨lo,?_,?_,?_,?_⟩,?_,era,row⟩
  · mem_simp
  all_goals try intro j l h
  all_goals unfold mword; mem_simp

end Blanc.Lift.FlatSafeOwner.Reset
