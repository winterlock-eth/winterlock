import FlatV.PreviewHash

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

/-- The second hash uses the prior history root, new registration stamp,
and the installation height in the fourth word of the evidence. -/
theorem date {root stamp height : Nat} (room : Room M f (160+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 height :: Nat.toB256 stamp :: Nat.toB256 root :: tag :: S) M G)
      t_09be_c38 (.returned d)) :
    let hash := Guard.dateHash root stamp height
    hash ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 hash :: S) m gas ∧ Room m (f+160) n := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  mem_simp at p
  okec at p
  ow at p
  onorm at p
  mem_simp at p
  rw [fp] at p
  onorm at p
  have length : Nat.toB256 (2^256 + (2^256 + (160+f) - f) % 2^256 - 32) = Nat.toB256 128 := by
    rw [show 2^256 + (2^256 + (160+f) - f) % 2^256 - 32 = 2^256 + 128 by omega, ← toB256_mod]
    simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,toB256_mod]
  simp only [Nat.reducePow] at length
  simp only [length,Nat.add_comm 32 f] at p
  mem_simp at p
  onorm at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at h eq
  simp (disch := mem_disch) only [read128,read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at h eq
  cases eq
  refine ⟨?_,_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩⟩
  · unfold Guard.dateHash Edit.dateHash
    omega
  · mem_simp
    rw [Nat.add_comm 160]

end Blanc.Lift.FlatTransactionGuard
