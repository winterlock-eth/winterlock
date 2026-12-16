import FlatV.EditCalls
import FlatV.EditPack
import FlatV.Registration

/-! `Registration.date(priorRoot, stamp, block.timestamp)` (entry 175). -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G : Nat} {tag : B256} {S : List B256}

/-- The fourth word is the executing block's TIMESTAMP, pushed by the caller's TIMESTAMP
instruction, never decoded from calldata. A zero hash reverts. -/
theorem datedHash {prior stamp : Nat} (room : Room M f (160+n))
    (run : SFunc.Run prog s (St b (s.benvStat.time ::
      Nat.toB256 stamp :: Nat.toB256 prior :: tag :: S) M G) t_22a4_c175 (.returned d)) :
    let hash := dateHash prior stamp s.benvStat.time.toNat
    hash ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 hash :: S) m gas ∧
      Room m (f+160) n ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  rw [← toB256_toNat s.benvStat.time] at p
  ow at p
  okec at p
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  mem_simp at p
  simp only [fp] at p
  onorm at p
  have length : Nat.toB256 (2^256 + (2^256 + (160+f) - f) % 2^256 - 32) = Nat.toB256 128 := by
    rw [show 2^256 + (2^256 + (160+f) - f) % 2^256 - 32 = 2^256 + 128 by omega, ← toB256_mod]
    simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,toB256_mod]
  simp only [Nat.reducePow] at length
  simp (disch := mem_disch) only [length, Nat.add_comm 32 f, read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reducePow, Nat.reduceMod,read128,Nat.add_assoc,Nat.reduceAdd,
    ← toU8_append,kec_toU8,← List.append_assoc] at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at h
  simp only [List.set] at eq
  cases eq
  refine ⟨?_,_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
  · unfold dateHash
    omega
  · mem_simp
    rw [Nat.add_comm 160 f]
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.datedHash
