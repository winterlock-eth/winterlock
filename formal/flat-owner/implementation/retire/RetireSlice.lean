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

end Blanc.Lift.FlatSafeOwner
