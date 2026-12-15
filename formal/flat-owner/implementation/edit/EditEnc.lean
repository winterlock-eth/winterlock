import FlatV.EditUpdate

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

/-- The context binds the domain and target to all three words of the updated head. -/
theorem linkEncoding {hp domain target digest epoch count : Nat}
    (room : Room M f (192+n)) (size : target < 2^128) (outside : hp+96 ≤ f)
    (head : HeadAt M hp digest epoch count) (he : epoch < 2^64) (hc : count < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 hp :: Nat.toB256 target ::
      Nat.toB256 domain :: tag :: S) M G) t_36c4_c152 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (192+f) :: S) m gas ∧ Room m f (192+n) ∧ Keeps M m f ∧
      kec (m.read (f+32) 160).1 = contextHash domain target digest epoch count := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  obtain ⟨h,e,c⟩ := head
  unfold mword at h e c
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,Nat.add_comm 32 f,
    and128,Nat.mod_eq_of_lt size,h,e,c] at eq
  onorm at eq
  cases eq
  rw [show f+32+160 = 192+f by omega]
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_,?_⟩
  · mem_simp
    exact fp
  · intro i l u
    unfold mword
    mem_simp
  simp (disch := mem_disch) only [read160,read_extend,read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,contextHash]

end Blanc.Lift.FlatSafeOwner.Edit
