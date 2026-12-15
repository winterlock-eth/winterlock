import FlatV.InitCalls
import FlatV.EditUpdate

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner _root_.Blanc.Lift.FlatSafeOwner.Edit
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- The group update hashes the previous head, target and all six words of
the key in memory. The key must lie below the encoder's output. -/
theorem headEncoding {dest : Nat} {fields : Nat → Nat} {ptr : Nat} (w : Nat → Nat)
    (ht : dest < 2^128) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (room : Room M f (384+n))
    (run : SFunc.Run cert.prog s (St b (Nat.toB256 (f+32) :: Nat.toB256 ptr :: Nat.toB256 (dest) ::
      Nat.toB256 (w (installHead dest w+1) / 2^64 % 2^64) :: Nat.toB256 (w (installHead dest w+1) % 2^64) ::
      Nat.toB256 (w (installHead dest w)) ::
      Nat.toB256 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff :: tag :: S) M G)
      t_0ba3_c20 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (384+f) :: S) m gas ∧ Room m f (384+n) ∧ Keeps M m f ∧
      kec (m.read (f+32) 352).1 = installHash dest fields w := by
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
  rw [show f+32+352 = 384+f by omega]
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_,?_⟩
  · mem_simp
    exact fp
  · intro i l u
    unfold mword
    mem_simp
  rw [show (352:Nat) = 160 + 192 from rfl, read_split,read160,
    show (192:Nat) = 32 + 160 from rfl, read_split _ _ 32 160,read160]
  simp (disch := mem_disch) only [read_extend,read_write_disj,read_write_word,read_snd,
    Nat.add_comm 160 ptr,Nat.add_assoc,Nat.reduceAdd,id,mat,scope,start,depth,mask]
  onorm
  have addrMask (n : Nat) : 1461501637330902918203684832716283019655932542975 &&& n = n % 2^160 := by
    rw [Nat.and_comm,and_160]
  simp only [Nat.reducePow] at ht addr first height rights addrMask
  simp (disch := mem_disch) only [read_write_word,mask64,mask8,addrMask,Nat.mod_eq_of_lt addr,Nat.mod_eq_of_lt first,Nat.mod_eq_of_lt height,and128,Nat.mod_eq_of_lt ht,Nat.mod_mod,Nat.reducePow,← toU8_append,kec_toU8,← List.append_assoc,installHash,fieldBytes]

end Blanc.Lift.Init.Member
