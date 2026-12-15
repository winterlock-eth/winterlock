import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

def resetBody (s : Sevm) (hash epoch writes : Nat) :=
  Hk (be 32 hash ++ be 32 epoch ++ be 32 writes ++ be 32 (cdw s 36) ++
    be 32 (cdw s 68) ++ be 32 (cdw s 100) ++ be 32 (cdw s 132))

/-- The reset ABI encoder validates both narrow plan fields and commits
to the three current head words followed by the four calldata words. -/
theorem digestEncoding {j epoch writes hash : Nat}
    (mem : mword M j = Nat.toB256 hash) (ep : mword M (j+32) = Nat.toB256 epoch)
    (wr : mword M (j+64) = Nat.toB256 writes) (lt1 : epoch < 2^64) (lt2 : writes < 2^64)
    (outside : j+96 ≤ f) (room : Room M f (256+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 36 :: Nat.toB256 j ::
      tag :: S) M G) t_31a6_c94 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+256) :: S) m gas ∧ Room m f (256+n) ∧ Keeps M m f ∧
      kec (m.read (f+32) 224).1 = resetBody s hash epoch writes ∧
      cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  onorm at p
  unfold mword at mem ep wr
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,Nat.add_comm 32 f,
    mem,ep,wr] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 115) (by decide) rfl p
  obtain ⟨_,rfl,era⟩ := arg64 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 114) (by decide) rfl p
  obtain ⟨_,rfl,who⟩ := arg128 a
  ow at p
  onorm at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_,?_,era,who⟩
  · mem_simp
    exact fp
  · intro i l u
    unfold mword
    mem_simp
  rw [show (224:Nat) = 96 + 128 from rfl, read_split,read_96,read128]
  simp (disch := mem_disch) only [read_extend,read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,resetBody]
  rw [and128,Nat.mod_eq_of_lt (show cdw s 68 < 2^128 from who)]

end Blanc.Lift.FlatSafeOwner.Reset
