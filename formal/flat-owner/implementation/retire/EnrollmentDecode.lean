import FlatV.RetireGate

/-! Calldata width checks used by the compiled enrollment helper. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem arg8 {off : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: tag :: S) M G) t_2a9f_c133 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^8 := by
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

private theorem arg160 {x : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 x :: tag :: S) M G) t_2a7e_c132 (.returned d))
    (bound : x < 2^256) : ∃ g, d = St b S M g ∧ x < 2^160 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  simp only [Nat.reducePow] at bound
  onorm at h eq
  cases eq
  exact ⟨g,rfl,by simp only [Nat.reducePow]; omega⟩

variable {off : Nat} {last : B256}

theorem enrollmentArg8
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_3393_c106 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^8 := by
  have p := run.cut
  ow at p
  obtain ⟨_, step, p⟩ := ric_next p
  obtain ⟨_, _, rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_, ⟨_,a,p⟩ | ⟨_,_,h⟩⟩ := ric_call (k := 133) rfl p
  · onorm at a p
    obtain ⟨_,rfl,size⟩ := arg8 a
    ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    exact ⟨_,rfl,size⟩
  cases h

theorem enrollmentArg64
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_2cb6_c71 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^64 := by
  have p := run.cut
  ow at p
  obtain ⟨_, step, p⟩ := ric_next p
  obtain ⟨_, _, rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_, ⟨_,a,p⟩ | ⟨_,_,h⟩⟩ := ric_call (k := 115) rfl p
  · onorm at a p
    obtain ⟨_,rfl,size⟩ := arg64 a
    ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    exact ⟨_,rfl,size⟩
  cases h

theorem enrollmentArg160
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_3602_c105 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^160 := by
  have p := run.cut
  ow at p
  obtain ⟨_, step, p⟩ := ric_next p
  obtain ⟨_, _, rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_, ⟨_,a,p⟩ | ⟨_,_,h⟩⟩ := ric_call (k := 132) rfl p
  · onorm at a p
    obtain ⟨_,rfl,size⟩ := arg160 a (cdw_lt ..)
    ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    exact ⟨_,rfl,size⟩
  cases h

/-- A caller that returns must continue with the decoded word on its stack.
A halt inside the decoder would halt its caller as well. -/
theorem enrollmentRead {k bits : Nat} {f g : SFunc} {dd : B256}
    (lookup : prog[k]? = some g)
    (decode : ∀ {gas : Nat} {after : Devm},
      SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M gas) g (.returned after) →
      ∃ gas', after = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M gas' ∧ cdw s (off % 2^256) < 2^bits)
    (p : SFunc.RunCut prog s [] (St b (dd :: Nat.toB256 off :: last :: tag :: S) M G)
      (.callNext k f) (.done (.returned d))) :
    ∃ gas', SFunc.RunCut prog s [] (St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M gas') f
      (.done (.returned d)) ∧ cdw s (off % 2^256) < 2^bits := by
  obtain ⟨_,⟨_,a,p⟩ | ⟨_,_,h⟩⟩ := ric_call lookup p
  · obtain ⟨_,rfl,size⟩ := decode a
    exact ⟨_,p,size⟩
  cases h

end Blanc.Lift.FlatSafeOwner
