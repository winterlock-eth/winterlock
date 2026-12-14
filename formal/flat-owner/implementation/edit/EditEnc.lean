import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

theorem headEncoding {x y z u v w : B256} (room : Room M f (384+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: x :: y :: z :: u :: v :: w :: tag :: S) M G)
      t_361d_c140 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (384+f) :: S) m gas ∧ Room m f (384+n) ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  rw [show 32+f+352 = 384+f by omega]
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_⟩
  · mem_simp
    exact fp
  intro i l u'
  unfold mword
  mem_simp

theorem linkEncoding {x y z : B256} (room : Room M f (192+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: x :: y :: z :: tag :: S) M G)
      t_36c4_c152 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (192+f) :: S) m gas ∧ Room m f (192+n) ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  rw [show 32+f+160 = 192+f by omega]
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_⟩
  · mem_simp
    exact fp
  intro i l u'
  unfold mword
  mem_simp


end Blanc.Lift.FlatSafeOwner.Edit
