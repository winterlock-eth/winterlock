import FlatV.SignDefs

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def asked (s : Sevm) : Nat :=
  if cdw s 0 / 2^224 = 0x1626ba7e then cdw s 4
  else kec (s.data.sliceD (slicePtr s 4).toNat 66 0)

structure InBounds (s : Sevm) (field : Nat) : Prop where
  offset : cdw s field < 2^64
  length : (sliceLen s field).toNat < 2^64
  span : (slicePtr s field).toNat + (sliceLen s field).toNat ≤ s.data.length

private theorem read {field : Nat} (offset : cdw s field < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 (sliceWord s field) :: Nat.toB256 s.data.length :: tag :: S)
        M G) t_3c6f_c167 (.returned d)) :
    ∃ g, d = St b (sliceLen s field :: slicePtr s field :: S) M g ∧ InBounds s field := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with bound
  ow at p
  obrto p with fits
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq bound fits
  cases eq
  have small : sliceWord s field < 2^64+4 := by unfold sliceWord; omega
  refine ⟨_,rfl,offset,?_,?_⟩ <;>
    simp only [sliceLen,slicePtr,toNat_toB256',Nat.reducePow] <;> omega

theorem digest_args
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_3cb4_c114 (.returned d)) :
    ∃ g, d = St b (sliceLen s 36 :: slicePtr s 36 :: Nat.toB256 (cdw s 4) :: S) M g ∧ InBounds s 36 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with size
  ow at p
  obtain ⟨_,_,slice,p⟩ := call (k := 167) (by decide) rfl p
  onorm at slice size
  obtain ⟨_,rfl,bound⟩ := read (field := 36) (by omega) slice
  ow at p
  obtain ⟨_,hd⟩ := ric_ret p
  cases hd
  exact ⟨_,rfl,bound⟩

theorem legacy_args
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_3e5f_c110 (.returned d)) :
    ∃ g, d = St b (sliceLen s 36 :: slicePtr s 36 :: sliceLen s 4 :: slicePtr s 4 :: S) M g ∧
      InBounds s 36 ∧ InBounds s 4 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with size
  ow at p
  obtain ⟨_,_,slice,p⟩ := call (k := 167) (by decide) rfl p
  onorm at slice size
  obtain ⟨_,rfl,first⟩ := read (field := 4) (by omega) slice
  ow at p
  obr p with size2
  ow at p
  obtain ⟨_,_,slice,p⟩ := call (k := 167) (by decide) rfl p
  onorm at slice size2
  obtain ⟨_,rfl,second⟩ := read (field := 36) (by omega) slice
  ow at p
  obtain ⟨_,hd⟩ := ric_ret p
  cases hd
  exact ⟨_,rfl,second,first⟩

end Blanc.Lift.FlatSafeOwner.Sign
