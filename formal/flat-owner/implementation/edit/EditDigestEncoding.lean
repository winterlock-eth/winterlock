import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

def editKeyBytes (s : Sevm) :=
  be 32 (keyWord s 68 0) ++ be 32 (keyWord s 68 32) ++ be 32 (keyWord s 68 64) ++
  be 32 (keyWord s 68 96) ++ be 32 (keyWord s 68 128) ++ be 32 (keyWord s 68 160)

def editBody (s : Sevm) (hash epoch writes : Nat) :=
  Hk (be 32 (cdw s 36) ++ be 32 hash ++ be 32 epoch ++ be 32 writes ++ editKeyBytes s)

/-- The deletion event starts at the free pointer. The two hash encodings
reserve a length word and may also have an earlier head to preserve. -/
theorem encode_key {lenWord pad : Nat}
    (room : Room M f (lenWord+pad+192+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 68 :: Nat.toB256 (f+lenWord+pad) :: tag :: S) M G)
      t_340b_c141 (.returned d)) :
    ∃ m gas, d = St b S m gas ∧ Room m f (lenWord+pad+192+n) ∧ Keeps M m f ∧
      (m.read (f+lenWord) pad).1 = (M.read (f+lenWord) pad).1 ∧
      (m.read (f+lenWord+pad) 192).1 = toU8 (editKeyBytes s) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 133) (by decide) rfl p
  obtain ⟨_,rfl,address⟩ := arg160 a (cdw_lt ..)
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 117) (by decide) rfl p
  obtain ⟨_,rfl,start⟩ := arg64 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 134) (by decide) rfl p
  obtain ⟨_,rfl,height⟩ := arg8 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 134) (by decide) rfl p
  obtain ⟨_,rfl,rights⟩ := arg8 a
  ow at p
  onorm at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_,?_,?_⟩
  · mem_simp
    exact fp
  · intro i l u
    unfold mword
    mem_simp
  · simp (disch := mem_disch) only [read_write_disj]
  rw [show (192:Nat) = 32 + 160 from rfl, read_split, read160]
  simp (disch := mem_disch) only [read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,← List.append_assoc,editKeyBytes,keyWord,Nat.reducePow,Nat.reduceMod]
  rw [Nat.and_comm, and_160, Nat.mod_eq_of_lt address]

/-- The compiled ABI encoder writes target, head and all six calldata fields in order. -/
theorem digestEncoding {j epoch writes hash : Nat} (ht : cdw s 36 < 2^128)
    (mem : mword M j = Nat.toB256 hash) (ep : mword M (j+32) = Nat.toB256 epoch)
    (wr : mword M (j+64) = Nat.toB256 writes) (lt1 : epoch < 2^64) (lt2 : writes < 2^64)
    (outside : j+96 ≤ f) (room : Room M f (352+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 68 :: Nat.toB256 j ::
      Nat.toB256 (cdw s 36) :: tag :: S) M G) t_3572_c144 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+352) :: S) m gas ∧ Room m f (352+n) ∧ Keeps M m f ∧
      kec (m.read (f+32) 320).1 = editBody s hash epoch writes := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 141) (by decide) rfl p
  rw [show 32+f+128 = f+160 by omega] at a
  unfold mword at mem ep wr
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,Nat.add_comm 32 f,
    and128,Nat.mod_eq_of_lt ht,mem,ep,wr] at a
  onorm at a
  obtain ⟨_,_,rfl,r,k,first,last⟩ := encode_key (lenWord := 32) (pad := 128) (f := f) (n := n) (run := a)
    ⟨by mem_disch,by mem_simp; exact fp,lo,hi⟩
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [show f+32+320 = f+352 by omega]
  refine ⟨_,_,rfl,r,Keeps.thenKeep ?_ k le_rfl, ?_⟩
  · intro i l u
    unfold mword
    mem_simp
  rw [show (320:Nat) = 128 + 192 from rfl, read_split,show f+32+128 = f+160 by omega,first,last]
  simp (disch := mem_disch) only [read128,read_extend,read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,editBody]

end Blanc.Lift.FlatSafeOwner.Edit
