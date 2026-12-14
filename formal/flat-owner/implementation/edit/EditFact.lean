import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

private theorem role {r : B256} (run : SFunc.Run prog s (St b (r :: tag :: S) M G) t_3568_c151 (.returned d)) :
    ∃ gas, d = St b S M gas := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩

private theorem fact {r x y : B256} (room : Room M f (128+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: r :: x :: y :: tag :: S) M G) t_35e1_c142 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (128+f) :: S) m gas ∧
      Room m f (128+n) ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 151) (by decide) rfl p
  obtain ⟨_,rfl⟩ := role a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  rw [show 32+f+96 = 128+f by omega]
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_⟩
  · mem_simp
    exact fp
  intro i l u'
  unfold mword
  mem_simp

theorem stamp {x y : B256} (room : Room M f (192+n))
    (run : SFunc.Run prog s (St b (x :: y :: tag :: S) M G) t_2819_c153 (.returned d)) :
    Room d.memory (f+192) n ∧ Keeps M d.memory f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  rw [fp] at p
  onorm at p
  ow at p
  okec at p
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  onorm at p
  mem_simp at p
  rw [fp] at p
  onorm at p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [St.memory]
  refine ⟨⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
  · mem_simp
    rw [Nat.add_comm]
  intro i l u
  unfold mword
  mem_simp

theorem grant {x y : B256} (room : Room M f (128+n))
    (run : SFunc.Run prog s (St b (x :: y :: tag :: S) M G) t_17d9_c99 (.returned d)) :
    Room d.memory (f+128) n ∧ Keeps M d.memory f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 142) (by decide) rfl p
  obtain ⟨m,_,rfl,⟨wf',fp',_,_⟩,keep⟩ := fact (M := (M.read 64 32).2) (n := n) (f := f) ⟨by mem_disch,fp,lo,hi⟩ a
  ow at p
  okec at p
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  onorm at p
  rw [fp'] at p
  onorm at p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [St.memory]
  refine ⟨⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
  · mem_simp
    rw [Nat.add_comm]
  intro i l u
  specialize keep i l u
  unfold mword at keep ⊢
  mem_simp
  exact keep

end Blanc.Lift.FlatSafeOwner.Edit
