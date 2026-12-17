import FlatV.RowEra
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `SGT`, inverted, value forgotten (as Blanc's `ri_slt`). -/
theorem ri_sgt' {x y : B256}
    (h : Ninst.Run s (St b (x :: y :: S) M G) (.reg .sgt) d) :
    ∃ z G', d = St b (z :: S) M G' := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  exact ⟨_, St.of_diff (Devm.diffBurn_of_applyBinary run)⟩

/-- `SGT`, inverted, value kept. -/
theorem ri_sgtv {x y : B256}
    (h : Ninst.Run s (St b (x :: y :: S) M G) (.reg .sgt) d) :
    ∃ G', d = St b (B256.sgtCheck x y :: S) M G' := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  exact St.of_diff (v := B256.sgtCheck) (Devm.diffBurn_of_applyBinary run)

/-- One signed comparison, its value forgotten. -/
macro "oslt" " at " h:ident : tactic =>
  `(tactic| (replace $h:ident := ric_next $h
             obtain ⟨_, hd, $h:ident⟩ := $h
             obtain ⟨_, _, $(Lean.mkIdent `rfl):ident⟩ := ri_slt hd
             clear hd))

macro "osgt" " at " h:ident : tactic =>
  `(tactic| (replace $h:ident := ric_next $h
             obtain ⟨_, hd, $h:ident⟩ := $h
             obtain ⟨_, _, $(Lean.mkIdent `rfl):ident⟩ := ri_sgt' hd
             clear hd))

/-- The `Signed{uint64 deadline; bytes proof}` argument of `retireGroup` starts at
`4 + cdw 68`: the deadline word, then the proof's offset relative to that start. -/
def signedPos (s : Sevm) := 4 + cdw s 68
/-- The proof's length word: the struct start plus the relative offset in its second word. -/
def slicePos (s : Sevm) := signedPos s + cdw s ((signedPos s + 32) % 2^256)
def proofLen (s : Sevm) := Nat.toB256 (cdw s (slicePos s % 2^256))
def proofPtr (s : Sevm) := Nat.toB256 (slicePos s + 32)
def proofBytes (s : Sevm) := s.data.sliceD (proofPtr s).toNat (proofLen s).toNat 0

/-- The compiler's calldata accessor for a `bytes` member of a calldata struct
(entry 121): from the struct start and the address of its offset word, the
slice's data pointer and length. The bound checks only revert. -/
theorem readSlice {a : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 a :: Nat.toB256 (a + 32) :: tag :: S) M G)
      t_440a_c121 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s ((a + cdw s ((a + 32) % 2^256)) % 2^256)) ::
      Nat.toB256 (a + cdw s ((a + 32) % 2^256) + 32) :: S) M g := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obr p with enough
  ow at p
  obr p with bound
  ow at p
  osgt at p
  ow at p
  obrto p with fits
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  refine ⟨g,St.congrStack ?_⟩
  simp only [Nat.reducePow, List.set]
  rw [Nat.add_comm 32]

/-- `signed.proof` in `retireGroup`. -/
theorem proofSlice
    (run : SFunc.Run prog s (St b (Nat.toB256 (signedPos s) :: Nat.toB256 (signedPos s + 32) :: tag :: S) M G)
      t_440a_c121 (.returned d)) :
    ∃ g, d = St b (proofLen s :: proofPtr s :: S) M g := by
  obtain ⟨g,rfl⟩ := readSlice run
  exact ⟨g,rfl⟩

/-- Signed less-than as unsigned less-than after adding `2^255` modulo `2^256`. -/
theorem slt_offset (x y : B256) :
    B256.Slt x y ↔ (x.toNat + 2^255) % 2^256 < (y.toNat + 2^255) % 2^256 := by
  have hx := B256.toNat_lt x
  have hy := B256.toNat_lt y
  have hb (z : B256) (h : ¬ 2^255 ≤ z.toNat) : z.highBit = false :=
    Bool.eq_false_iff.mpr (fun t => h ((B256.highBit_iff z).mp t))
  unfold B256.Slt
  simp only [B256.lt_iff_toNat_lt_toNat, B256.and_low_toNat]
  by_cases ax : 2^255 ≤ x.toNat <;> by_cases ay : 2^255 ≤ y.toNat
  · rw [(B256.highBit_iff x).mpr ax, (B256.highBit_iff y).mpr ay]
    simp only [lt_self_iff_false, true_and, false_or]
    omega
  · rw [(B256.highBit_iff x).mpr ax, hb y ay]
    exact iff_of_true (Or.inl (by decide)) (by omega)
  · rw [hb x ax, (B256.highBit_iff y).mpr ay]
    exact iff_of_false (fun h => h.elim (fun h => absurd h (by decide)) (fun h => absurd h.1 (by decide)))
      (by omega)
  · rw [hb x ax, hb y ay]
    simp only [lt_self_iff_false, true_and, false_or]
    omega

/-- A calldata word read at or past the end is zero. -/
theorem cdw_beyond {k : Nat} (h : s.data.length ≤ k) : cdw s k = 0 := by
  unfold cdw List.sliceD
  rw [List.drop_eq_nil_of_le h, List.takeD_nil, toNat_replicate_zero]

/-- Entry 121's bound checks: when the length word is nonzero it was read inside the
calldata, the length is below `2^64` and the slice ends at or before `CALLDATASIZE`
(signed comparison). Together the end of the slice does not wrap. -/
theorem readSlice_span {a : Nat} (data : s.data.length < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 a :: Nat.toB256 (a + 32) :: tag :: S) M G)
      t_440a_c121 (.returned d)) :
    (Nat.toB256 (a + cdw s ((a + 32) % 2^256) + 32)).toNat +
      (Nat.toB256 (cdw s ((a + cdw s ((a + 32) % 2^256)) % 2^256))).toNat < 2^256 := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obr p with enough
  ow at p
  obr p with bound
  ow at p
  replace p := ric_next p
  obtain ⟨_, hd, p⟩ := p
  obtain ⟨_, rfl⟩ := ri_sgtv hd
  clear hd
  ow at p
  obrto p with fits
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  onorm at bound fits
  clear p enough run
  generalize cdw s ((a + 32) % 2^256) = off at bound fits ⊢
  have beyond : cdw s ((a + off) % 2^256) = 0 ∨ (a + off) % 2^256 < s.data.length := by
    by_cases h : s.data.length ≤ (a + off) % 2^256
    · exact Or.inl (cdw_beyond h)
    · exact Or.inr (by omega)
  have lt := cdw_lt s ((a + off) % 2^256)
  generalize cdw s ((a + off) % 2^256) = len at bound fits beyond lt ⊢
  have z := eqCheck_ne_zero fits
  unfold B256.sgtCheck at z
  split_ifs at z with sg
  · exact absurd z (by decide)
  unfold B256.Sgt at sg
  rw [slt_offset,toNat_toB256',toNat_toB256'] at sg
  rw [toNat_toB256',toNat_toB256']
  omega

/-- The proof slice of `signed.proof` does not wrap around the word size. -/
theorem proofSlice_span (data : s.data.length < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 (signedPos s) :: Nat.toB256 (signedPos s + 32) :: tag :: S) M G)
      t_440a_c121 (.returned d)) :
    (proofPtr s).toNat + (proofLen s).toNat < 2^256 :=
  readSlice_span data run

end Blanc.Lift.FlatSafeOwner
