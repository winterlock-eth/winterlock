import FlatV.EditDigestHead
import FlatV.EnrollmentDecode
import FlatV.RetireDecode

/-! The body of `editDigest`: `abi.encode(target, head(target >> 64), next, deadline)`
(entry 129, with the calldata key encoder 197). -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

def editKeyBytes (s : Sevm) :=
  be 32 (keyWord s 68 0) ++ be 32 (keyWord s 68 32) ++ be 32 (keyWord s 68 64) ++
  be 32 (keyWord s 68 96) ++ be 32 (keyWord s 68 128) ++ be 32 (keyWord s 68 160)

/-- `keccak256(abi.encode(target, h, next, deadline))`. -/
def editBody (s : Sevm) (h : HeadWords) (deadline : Nat) :=
  Hk (be 32 (cdw s 36) ++ be 32 h.digest ++ be 32 h.epoch ++ be 32 h.writes ++ editKeyBytes s ++
    be 32 (deadline % 2^64))

/-- The calldata key encoder (entry 197) writes the six words of `next` at `pos`. -/
theorem encode_key {lenWord pad : Nat}
    (room : Room M f (lenWord+pad+192+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 68 :: Nat.toB256 (f+lenWord+pad) :: tag :: S) M G)
      t_45ff_c197 (.returned d)) :
    ∃ m gas, d = St b S m gas ∧ Room m f (lenWord+pad+192+n) ∧ Keeps M m f ∧
      (m.read (f+lenWord) pad).1 = (M.read (f+lenWord) pad).1 ∧
      (m.read (f+lenWord+pad) 192).1 = toU8 (editKeyBytes s) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 181) (by decide) rfl p
  obtain ⟨_,rfl,address⟩ := arg160 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 163) (by decide) rfl p
  obtain ⟨_,rfl,start⟩ := arg64 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 182) (by decide) rfl p
  obtain ⟨_,rfl,height⟩ := arg8 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 182) (by decide) rfl p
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

/-- The compiled ABI encoder writes target, head, the six calldata fields and the
deadline in order. -/
theorem digestEncoding {j deadline : Nat} {h : HeadWords} (ht : cdw s 36 < 2^128)
    (mem : mword M j = Nat.toB256 h.digest) (ep : mword M (j+32) = Nat.toB256 h.epoch)
    (wr : mword M (j+64) = Nat.toB256 h.writes) (lt1 : h.epoch < 2^64) (lt2 : h.writes < 2^64)
    (outside : j+96 ≤ f) (room : Room M f (384+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 deadline :: Nat.toB256 68 ::
      Nat.toB256 j :: Nat.toB256 (cdw s 36) :: tag :: S) M G) t_467b_c129 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+384) :: S) m gas ∧ Room m f (384+n) ∧ Keeps M m f ∧
      kec (m.read (f+32) 352).1 = editBody s h deadline := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 197) (by decide) rfl p
  rw [show 32+f+128 = f+(32+128) by omega] at a
  obtain ⟨m1,_,rfl,r,k,first,last⟩ := encode_key (lenWord := 32) (pad := 128) (f := f) (n := 32+n) (run := a)
    ⟨by mem_disch,by mem_simp; exact fp,lo,by omega⟩
  ow at p
  onorm at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have wf1 := r.wf
  have fp1 := r.free
  unfold mword at mem ep wr
  refine ⟨_,_,St.congrStack ?_,⟨by mem_disch,?_,lo,hi⟩,?_,?_⟩
  · simp only [List.set, show 32+f+352 = f+384 by omega]
  · mem_simp
    exact fp1
  · refine Keeps.thenKeep ?_ k le_rfl |>.thenKeep ?_ le_rfl
    · intro i l u
      unfold mword
      mem_simp
    · intro i l u
      unfold mword
      mem_simp
  rw [show (352:Nat) = 128 + (192 + 32) from rfl, read_split, read_split]
  rw [show f+32+128 = f+(32+128) by omega]
  simp (disch := mem_disch) only [read_write_disj, first, last]
  simp only [Nat.add_comm 32 f, Nat.add_assoc, Nat.reduceAdd, read128]
  mem_simp
  have e1 : h.epoch % 2^256 = h.epoch := Nat.mod_eq_of_lt (by omega)
  have e2 : h.writes % 2^256 = h.writes := Nat.mod_eq_of_lt (by omega)
  have e3 := Nat.mod_mod_of_dvd deadline (show 2^64 ∣ 2^256 by decide)
  simp only [Nat.reducePow] at e1 e2 e3
  simp only [mem, ep, wr, Nat.sub_self, and_eq, e3, and128, Nat.mod_eq_of_lt ht,
    word_tail _ (show 0 + 32 = 32 from rfl)]
  have l1 : h.epoch % 18446744073709551616 = h.epoch := Nat.mod_eq_of_lt lt1
  have l2 : h.writes % 18446744073709551616 = h.writes := Nat.mod_eq_of_lt lt2
  simp only [Nat.reducePow, Nat.reduceMod, e1, e2, and_64, l1, l2]
  simp only [← toU8_append, kec_toU8, ← List.append_assoc, editBody, Nat.reducePow]

end Blanc.Lift.FlatSafeOwner.Edit
