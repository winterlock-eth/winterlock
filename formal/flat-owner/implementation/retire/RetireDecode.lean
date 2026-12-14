import FlatV.RetireSlice
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem and128 (n : Nat) : n &&& 340282366920938463463374607431768211455 = n % 2^128 :=
  and_low_mask n 128

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem arg128 {off : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: tag :: S) M G) t_286f_c114 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^128 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  have bound := cdw_lt s (off % 2^256)
  simp only [Nat.reducePow] at bound
  onorm at h eq
  simp only [and128, Nat.reducePow] at h
  cases eq
  exact ⟨g,rfl,by simp only [Nat.reducePow]; omega⟩

private theorem arg64 {off : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: tag :: S) M G) t_2c6e_c115 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^64 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  have bound := cdw_lt s (off % 2^256)
  simp only [Nat.reducePow] at bound
  onorm at h eq
  cases eq
  exact ⟨g,rfl,by simp only [Nat.reducePow]; omega⟩

theorem decode
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_2ed5_c56 (.returned d)) :
    ∃ g,
      d = St b (Nat.toB256 (cdw s 100) :: proofLen s :: proofPtr s :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: S) M g ∧
      cdw s 4 < 2^128 ∧ cdw s 36 < 2^64 ∧ cdw s 100 < 2^128 := by
  have p := run.cut
  ow at p
  obtain ⟨_, step, p⟩ := ric_next p
  obtain ⟨_, _, rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 114) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h1⟩ := arg128 a
  ow at p
  obtain ⟨_,_,a2,p⟩ := enter (k := 115) (by decide) rfl p
  onorm at a2
  obtain ⟨_,rfl,h2⟩ := arg64 a2
  ow at p
  obr p with size
  ow at p
  obtain ⟨_,_,slice,p⟩ := enter (k := 116) (by decide) rfl p
  onorm at slice
  obtain ⟨_,rfl⟩ := readSlice slice
  ow at p
  obtain ⟨_,_,a3,p⟩ := enter (k := 114) (by decide) rfl p
  onorm at a3
  obtain ⟨_,rfl,h3⟩ := arg128 a3
  ow at p
  obtain ⟨_,hd⟩ := ric_ret p
  cases hd
  exact ⟨_,rfl,h1,h2,h3⟩

end Blanc.Lift.FlatSafeOwner
