import FlatV.EditCalls
import FlatV.EnrollmentDecode
import FlatV.RetireDecode

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {off ptr G : Nat} {S : List B256} {tag : B256}

/-- The memory allocation of a six-word struct (entry 180). -/
private theorem allocate (fp : (M.read 64 32).1.toB256 = Nat.toB256 ptr)
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_3ecb_c180 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 ptr :: S)
      ((M.read 64 32).2.write 64 (Nat.toB256 (ptr+192)).toBytes) gas := by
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

/-- `Key calldata` copied to memory (entry 132): the six words, with the width
checks of the four packed fields. -/
theorem copy {n : Nat} {last : B256} (fp : (M.read 64 32).1.toB256 = Nat.toB256 ptr)
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M G)
      t_476b_c132 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 ptr :: S) m gas ∧ Fits s off ∧
      (Room M ptr (192+n) → KeyAt s m ptr off ∧ Room m (ptr+192) n ∧ Keeps M m ptr) := by
  have p := run.cut
  ow at p
  obtain ⟨_, step, p⟩ := ric_next p
  obtain ⟨_, _, rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 180) (by decide) rfl p
  obtain ⟨_,rfl⟩ := allocate fp a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 181) (by decide) rfl p
  obtain ⟨_,rfl,scope⟩ := arg160 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 163) (by decide) rfl p
  obtain ⟨_,rfl,first⟩ := arg64 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 182) (by decide) rfl p
  obtain ⟨_,rfl,depth⟩ := arg8 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 182) (by decide) rfl p
  obtain ⟨_,rfl,mask⟩ := arg8 a
  ow at p
  onorm at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,_,rfl,⟨scope,first,depth,mask⟩,?_⟩
  rintro ⟨wf,_,lo,hi⟩
  onorm
  refine ⟨?_,⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
  · constructor <;> unfold mword keyWord <;> mem_simp <;> rfl
  · mem_simp
  · intro i l u
    unfold mword
    mem_simp

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.copy
