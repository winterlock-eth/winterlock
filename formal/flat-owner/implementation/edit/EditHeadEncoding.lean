import FlatV.EditUpdate

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- The group update hashes the previous head, target and all six words of
the key in memory (entry 195). The key must lie below the encoder's output. -/
theorem headEncoding {dest ptr : Nat} {fields : Nat → Nat} {h : HeadWords}
    (ht : dest < 2^128) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields)
    (he : h.epoch < 2^64) (hw : h.writes < 2^64) (room : Room M f (384+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 ptr :: Nat.toB256 dest ::
      Nat.toB256 h.writes :: Nat.toB256 h.epoch :: Nat.toB256 h.digest ::
      Nat.toB256 writeTag :: tag :: S) M G)
      t_4945_c195 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (32+f+352) :: S) m gas ∧ Room m f (384+n) ∧ Keeps M m f ∧
      kec (m.read (f+32) 352).1 = installHash dest fields h := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  obtain ⟨id,mat,scope,start,depth,mask⟩ := key
  obtain ⟨addr,first,height,rights⟩ := fits
  unfold mword at id mat scope start depth mask
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_,?_⟩
  · mem_simp
    exact fp
  · intro i l u
    unfold mword
    mem_simp
  rw [show (352:Nat) = 160 + 192 from rfl, read_split,read160,
    show (192:Nat) = 32 + 160 from rfl, read_split _ _ 32 160,read160]
  simp only [Nat.add_comm 32 f]
  simp (disch := mem_disch) only [read_extend,read_write_disj,read_write_word,read_snd,
    Nat.add_assoc,Nat.reduceAdd,id,mat,scope,start,depth,mask]
  onorm
  mem_simp
  simp only [mask64, and128, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt ht]
  simp only [← toU8_append, kec_toU8, ← List.append_assoc, installHash, fieldBytes]

end Blanc.Lift.FlatSafeOwner.Edit
