import FlatV.EditDigestHead
import FlatV.RetireDecode

/-! The body of `resetDigest`: `abi.encode(head(signer >> 64), next, deadline)` (entry 127
writes the three head words, entry 191 the four plan fields and the deadline). -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- `keccak256(abi.encode(h, next, deadline))`: the signer group's head, the plan's era,
manager row, profile and material, and the statement's deadline. -/
def resetBody (s : Sevm) (h : HeadWords) (deadline : Nat) :=
  Hk (be 32 h.digest ++ be 32 h.epoch ++ be 32 h.writes ++ be 32 (cdw s 36) ++
    be 32 (cdw s 68) ++ be 32 (cdw s 100) ++ be 32 (cdw s 132) ++ be 32 deadline)

/-- The compiled ABI encoder writes the head, checks the two narrow plan fields and
writes the plan and the deadline in order. -/
theorem digestEncoding {j deadline : Nat} {h : HeadWords}
    (mem : mword M j = Nat.toB256 h.digest) (ep : mword M (j+32) = Nat.toB256 h.epoch)
    (wr : mword M (j+64) = Nat.toB256 h.writes) (lt1 : h.epoch < 2^64) (lt2 : h.writes < 2^64)
    (hd : deadline < 2^64) (outside : j+96 ≤ f) (room : Room M f (288+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 deadline :: Nat.toB256 36 ::
      Nat.toB256 j :: tag :: S) M G) t_4510_c127 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+288) :: S) m gas ∧ Room m f (288+n) ∧ Keeps M m f ∧
      kec (m.read (f+32) 256).1 = resetBody s h deadline ∧
      cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  unfold mword at mem ep wr
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := Edit.call (k := 163) (by decide) rfl p
  obtain ⟨_,rfl,era⟩ := arg64 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := Edit.call (k := 160) (by decide) rfl p
  obtain ⟨_,rfl,who⟩ := arg128 a
  ow at p
  onorm at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have era' : cdw s 36 < 2^64 := by simpa using era
  have who' : cdw s 68 < 2^128 := by simpa using who
  refine ⟨_,_,St.congrStack ?_,⟨by mem_disch,?_,lo,hi⟩,?_,?_,era',who'⟩
  · simp only [List.set, show 32+f+256 = f+288 by omega]
  · mem_simp
    exact fp
  · intro i l u
    unfold mword
    mem_simp
  rw [show (256:Nat) = 96 + 160 from rfl, read_split, read_96, read160]
  simp (disch := mem_disch) only [read_write_disj,Nat.add_assoc,Nat.reduceAdd,← List.append_assoc]
  mem_simp
  rw [show f + 32 - (32 + f) = 0 by omega, show f + 64 - (32 + (f + 32)) = 0 by omega,
    show f + 96 - (32 + (f + 64)) = 0 by omega]
  have e1 : h.epoch % 2^256 = h.epoch := Nat.mod_eq_of_lt (by omega)
  have e2 : h.writes % 2^256 = h.writes := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.reducePow] at e1 e2
  simp only [mem, ep, wr, and_eq, e1, e2, Nat.reduceMod, and_64, Nat.mod_eq_of_lt lt1, Nat.mod_eq_of_lt lt2, and128,
    Nat.mod_eq_of_lt who', mask64, Nat.mod_eq_of_lt hd, word_tail _ (show 0 + 32 = 32 from rfl)]
  have l1 : h.epoch % 18446744073709551616 = h.epoch := Nat.mod_eq_of_lt lt1
  have l2 : h.writes % 18446744073709551616 = h.writes := Nat.mod_eq_of_lt lt2
  simp only [Nat.reducePow, Nat.reduceMod, e1, e2, and_64, l1, l2]
  simp only [← toU8_append, kec_toU8, ← List.append_assoc, resetBody, Nat.reducePow]

end Blanc.Lift.FlatSafeOwner.Reset
